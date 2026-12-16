using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

var builder = WebApplication.CreateBuilder(args);
var app = builder.Build();
using var pageStream = typeof(Program).Assembly.GetManifestResourceStream("UnitGenerater.Page")!;
using var pageReader = new StreamReader(pageStream);
var page = pageReader.ReadToEnd().Replace("<script>\nconst $=", "<script>\nwindow.unitGeneraterCSharp = true;\nconst $=");
app.MapGet("/", () => Results.Content(page, "text/html; charset=utf-8"));
app.MapGet("/xunit_generator.html", () => Results.Content(page, "text/html; charset=utf-8"));
app.MapPost("/api/analyze", (GenerationRequest request) => new Generator(request).Analyze());
app.MapPost("/api/generate", (GenerationRequest request) => new Generator(request).Generate());
app.Run();

sealed record GenerationRequest(
    string Source, string[] Dependencies, string[] PropertyClasses, int[] Selected, GenerationOptions Options);
sealed record GenerationOptions(
    bool ReturnValue, bool CallCount, bool Json, bool MemberData, bool RecordData,
    bool Required, bool Direct, bool Multiline, bool RecordList, bool Track, bool InputComments);
sealed record Argument(string Type, string Name, string? Default = null, string[]? UsedProperties = null, bool MockReturn = false, string? Usage = null, string? EntityType = null);
sealed record Dependency(Argument Argument, HashSet<string> Receivers);
sealed record Signature(string Type, string Name, Argument[] Args);
sealed record Call(Dependency Dependency, Signature Signature, string[]? UsedProperties, string[] Traces);
sealed record Property(string Type, string Name, bool Writable, bool Required, string? Initializer);
sealed record DataType(Property[] Properties, bool CanCreate, string? EnumMember = null);
sealed record DbSet(string Type, string Name);
sealed record Database(Dependency Dependency, DbSet[] Sets, string? Field);
sealed record TestParts(string Data, string Method, string Combined);
sealed record Output(string Code, string Methods, string MethodOnly, string Parameters);

sealed class Generator
{
    private static readonly JsonSerializerOptions Literals = new() { Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping };
    private static readonly MetadataReference[] References = ((string?)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES") ?? "")
        .Split(Path.PathSeparator, StringSplitOptions.RemoveEmptyEntries)
        .Where(path => Path.GetFileName(path) is "System.Private.CoreLib.dll" or "System.Runtime.dll" or "System.Collections.dll" or "System.Linq.dll" or "System.Threading.Tasks.dll")
        .Select(path => (MetadataReference)MetadataReference.CreateFromFile(path)).ToArray();

    private readonly GenerationRequest request;
    private readonly ClassDeclarationSyntax? target;
    private readonly ConstructorDeclarationSyntax? constructor;
    private readonly MethodDeclarationSyntax[] methods;
    private readonly Dependency[] dependencies;
    private readonly TypeDeclarationSyntax[] dependencyTypes;
    private readonly Dictionary<string, DataType> dataTypes = new(StringComparer.Ordinal);
    private readonly SemanticModel model;
    private readonly Dictionary<Dependency, Database> databases = new();
    private string ClassName => target?.Identifier.Text ?? "";
    private GenerationOptions Options => request.Options;

    public Generator(GenerationRequest request)
    {
        this.request = request;
        var targetTree = CSharpSyntaxTree.ParseText(request.Source);
        var dependencyTrees = request.Dependencies.Select(text => CSharpSyntaxTree.ParseText(text)).ToArray();
        var propertyTrees = request.PropertyClasses.Select(text => CSharpSyntaxTree.ParseText(text)).ToArray();
        var commonUsings = CSharpSyntaxTree.ParseText("global using System; global using System.Collections.Generic; global using System.Threading.Tasks;");
        model = CSharpCompilation.Create("UnitGeneraterInput",
            new[] { targetTree, commonUsings }.Concat(dependencyTrees).Concat(propertyTrees),
            References, new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary)).GetSemanticModel(targetTree);
        target = targetTree.GetRoot().DescendantNodes().OfType<ClassDeclarationSyntax>().FirstOrDefault();
        constructor = target?.Members.OfType<ConstructorDeclarationSyntax>()
            .FirstOrDefault(member => !member.Modifiers.Any(SyntaxKind.StaticKeyword));
        methods = target?.Members.OfType<MethodDeclarationSyntax>()
            .Where(member => member.Modifiers.Any(SyntaxKind.PublicKeyword) && (member.Body is not null || member.ExpressionBody is not null))
            .ToArray() ?? [];
        dependencies = ReadDependencies();
        dependencyTypes = dependencyTrees.Append(targetTree).SelectMany(tree =>
            tree.GetRoot().DescendantNodes().OfType<TypeDeclarationSyntax>()).ToArray();

        foreach (var declaration in propertyTrees.SelectMany(tree => tree.GetRoot().DescendantNodes().OfType<BaseTypeDeclarationSyntax>()))
        {
            if (declaration is EnumDeclarationSyntax enumeration)
            {
                dataTypes[enumeration.Identifier.ValueText] = new([], false, enumeration.Members.FirstOrDefault()?.Identifier.Text);
            }
            else if (declaration is TypeDeclarationSyntax type && type is not InterfaceDeclarationSyntax)
            {
                var properties = type.Members.OfType<PropertyDeclarationSyntax>()
                    .Where(property => property.Modifiers.Any(SyntaxKind.PublicKeyword) && !property.Modifiers.Any(SyntaxKind.StaticKeyword))
                    .Select(property => new Property(property.Type.ToString(), property.Identifier.Text,
                        property.AccessorList?.Accessors.Any(accessor =>
                            (accessor.IsKind(SyntaxKind.SetAccessorDeclaration) || accessor.IsKind(SyntaxKind.InitAccessorDeclaration)) &&
                            accessor.Modifiers.Count == 0) == true,
                        property.Modifiers.Any(SyntaxKind.RequiredKeyword), property.Initializer?.Value.ToString())).ToArray();
                var constructors = type.Members.OfType<ConstructorDeclarationSyntax>()
                    .Where(member => !member.Modifiers.Any(SyntaxKind.StaticKeyword)).ToArray();
                var canCreate = !type.Modifiers.Any(SyntaxKind.AbstractKeyword) && !type.Modifiers.Any(SyntaxKind.StaticKeyword)
                    && type.ParameterList is null && (constructors.Length == 0 || constructors.Any(member =>
                        member.Modifiers.Any(SyntaxKind.PublicKeyword) && member.ParameterList.Parameters.Count == 0));
                dataTypes[type.Identifier.ValueText] = new(properties, canCreate);
            }
        }

        var implementsRepository = target?.BaseList?.Types.Any(parent =>
        {
            var name = ShortName(parent.Type.ToString());
            if (!name.EndsWith("Repository", StringComparison.Ordinal)) return false;
            var symbol = model.GetTypeInfo(parent.Type).Type;
            return symbol?.TypeKind == TypeKind.Interface ||
                (symbol?.TypeKind is null or TypeKind.Error && name.Length > 1 && name[0] == 'I' && char.IsUpper(name[1]));
        }) == true;
        if (!ClassName.EndsWith("Repository", StringComparison.Ordinal) && !implementsRepository) return;
        var contextTypes = dependencyTypes.Concat(propertyTrees.SelectMany(tree =>
            tree.GetRoot().DescendantNodes().OfType<TypeDeclarationSyntax>())).ToArray();
        for (var index = 0; index < dependencies.Length; index++)
        {
            var dependency = dependencies[index];
            var name = ShortName(dependency.Argument.Type);
            var visited = new HashSet<string>();
            var chain = new List<TypeDeclarationSyntax>();
            while (name != "DbContext" && visited.Add(name))
            {
                var context = contextTypes.LastOrDefault(type => type is ClassDeclarationSyntax &&
                    type.Identifier.ValueText == name);
                if (context?.BaseList?.Types.FirstOrDefault() is not { } parent) break;
                chain.Add(context);
                name = ShortName(parent.Type.ToString());
            }
            if (name != "DbContext" || chain.Count == 0) continue;
            var sets = chain.SelectMany(context => context.Members.OfType<PropertyDeclarationSyntax>())
                .Select(property => (Property: property, Generic: RightmostName(property.Type) as GenericNameSyntax))
                .Where(pair => pair.Generic?.Identifier.ValueText == "DbSet" && pair.Generic.TypeArgumentList.Arguments.Count == 1)
                .Select(pair => new DbSet(pair.Generic!.TypeArgumentList.Arguments[0].ToString(), pair.Property.Identifier.Text))
                .DistinctBy(set => set.Name).ToArray();
            var fields = target?.Members.OfType<FieldDeclarationSyntax>()
                .Where(field => !field.Modifiers.Any(SyntaxKind.StaticKeyword) &&
                    ShortName(field.Declaration.Type.ToString()) == ShortName(dependency.Argument.Type))
                .SelectMany(field => field.Declaration.Variables)
                .Select(field => field.Identifier.Text).ToArray() ?? [];
            var fieldName = fields.FirstOrDefault(dependency.Receivers.Contains) ?? (fields.Length == 1 ? fields[0] : null);
            databases[dependency] = new(dependency, sets, fieldName);
        }
    }

    public object Analyze()
    {
        var constructorSpan = constructor?.Span ?? target?.ParameterList?.Span;
        return new
        {
            ClassName,
            Namespace = string.Join(".", target?.Ancestors().OfType<BaseNamespaceDeclarationSyntax>()
                .Reverse().Select(item => item.Name.ToString()) ?? []),
            Constructor = constructorSpan is { } span ? new { span.Start, End = span.End - 1 } : null,
            ConstructorCount = dependencies.Length,
            DatabaseContexts = databases.Keys.Select(dependency => new
            {
                dependency.Argument.Type,
                dependency.Argument.Name,
                dependency.Receivers
            }),
            Methods = methods.Select(ReadSignature),
            Tracking = Tracking()
        };
    }

    private Dependency[] ReadDependencies()
    {
        var parameters = constructor?.ParameterList.Parameters ?? target?.ParameterList?.Parameters ?? default;
        return ReadArgs(parameters).Select(argument =>
        {
            var receivers = new HashSet<string>(StringComparer.Ordinal) { argument.Name };
            IEnumerable<AssignmentExpressionSyntax> assignments = constructor?.DescendantNodes().OfType<AssignmentExpressionSyntax>() ?? [];
            foreach (var assignment in assignments.Where(item => item.IsKind(SyntaxKind.SimpleAssignmentExpression)))
            {
                var value = assignment.Right is BinaryExpressionSyntax binary && binary.IsKind(SyntaxKind.CoalesceExpression)
                    ? binary.Left : assignment.Right;
                if (value is IdentifierNameSyntax id && id.Identifier.Text == argument.Name && Receiver(assignment.Left) is { } receiver)
                    receivers.Add(receiver);
            }
            foreach (var field in target?.Members.OfType<FieldDeclarationSyntax>() ?? [])
                foreach (var variable in field.Declaration.Variables)
                    if (variable.Initializer?.Value is IdentifierNameSyntax id && id.Identifier.Text == argument.Name)
                        receivers.Add(variable.Identifier.Text);
            return new Dependency(argument, receivers);
        }).ToArray();
    }

    private static string? Receiver(ExpressionSyntax expression) => expression switch
    {
        IdentifierNameSyntax identifier => identifier.Identifier.Text,
        MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax, Name: IdentifierNameSyntax identifier } => identifier.Identifier.Text,
        PostfixUnaryExpressionSyntax suppressed when suppressed.IsKind(SyntaxKind.SuppressNullableWarningExpression) => Receiver(suppressed.Operand),
        _ => null,
    };

    private static SimpleNameSyntax? RightmostName(TypeSyntax type) => type switch
    {
        SimpleNameSyntax name => name,
        QualifiedNameSyntax qualified => qualified.Right,
        AliasQualifiedNameSyntax alias => alias.Name,
        NullableTypeSyntax nullable => RightmostName(nullable.ElementType),
        _ => null,
    };

    private static string ShortName(string type) =>
        RightmostName(SyntaxFactory.ParseTypeName(type))?.Identifier.ValueText ?? type;
    private static Argument[] ReadArgs(SeparatedSyntaxList<ParameterSyntax> parameters) =>
        parameters.Select(parameter => new Argument(parameter.Type?.ToString() ?? "undefined", parameter.Identifier.Text)).ToArray();
    private static Signature ReadSignature(MethodDeclarationSyntax method) =>
        new(method.ReturnType.ToString(), method.Identifier.Text, ReadArgs(method.ParameterList.Parameters));
    private static string Quote(string text) => JsonSerializer.Serialize(text, Literals);

    private Call[] FindCalls(MethodDeclarationSyntax method)
    {
        if (method.Modifiers.Any(SyntaxKind.StaticKeyword)) return [];
        var calls = new Dictionary<(Dependency Dependency, string Name, string Types), Call>();
        foreach (var invocation in method.DescendantNodes().OfType<InvocationExpressionSyntax>())
        {
            var (expression, member) = invocation.Expression switch
            {
                MemberAccessExpressionSyntax access => (access.Expression, access.Name),
                MemberBindingExpressionSyntax binding => (invocation.FirstAncestorOrSelf<ConditionalAccessExpressionSyntax>()?.Expression, binding.Name),
                _ => (null, null)
            };
            if (expression is null || member is null) continue;
            var receiver = Receiver(expression);
            var dependency = dependencies.FirstOrDefault(item => receiver is not null && item.Receivers.Contains(receiver));
            if (dependency is null || databases.ContainsKey(dependency)) continue;
            var name = member.Identifier.Text;
            var inferred = invocation.ArgumentList.Arguments.Select((argument, index) => new Argument(
                model.GetTypeInfo(argument.Expression).Type is { TypeKind: not TypeKind.Error } type
                    ? type.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat) : "undefined", (index + 1).ToString())).ToArray();
            var candidates = dependencyTypes.Where(type => type.Identifier.ValueText == ShortName(dependency.Argument.Type))
                .SelectMany(type => type.Members.OfType<MethodDeclarationSyntax>())
                .Where(candidate => candidate.Identifier.Text == name && candidate.ParameterList.Parameters.Count == inferred.Length)
                .Select(ReadSignature).ToArray();
            var signature = candidates.Length == 1 ? candidates[0] : null;
            if (signature is null && candidates.Length > 1)
            {
                var matching = candidates.Where(candidate => candidate.Args.Zip(inferred).All(pair =>
                    pair.Second.Type == "undefined" || Normalize(pair.First.Type) == Normalize(pair.Second.Type))).ToArray();
                if (matching.Length == 1) signature = matching[0];
            }
            signature ??= new Signature("undefined", name, inferred);
            var (properties, trace) = Trace(method, invocation, signature);
            var key = (dependency, name, string.Join(",", signature.Args.Select(arg => Normalize(arg.Type))));
            if (calls.TryGetValue(key, out var previous))
                calls[key] = previous with
                {
                    UsedProperties = previous.UsedProperties is not null && properties is not null
                        ? previous.UsedProperties.Concat(properties).Distinct().ToArray() : null,
                    Traces = previous.Traces.Concat(trace is null ? [] : [trace]).ToArray()
                };
            else
                calls[key] = new(dependency, signature, properties, trace is null ? [] : [trace]);
        }
        return calls.Values.ToArray();
    }

    private (string[]? Properties, string? Trace) Trace(MethodDeclarationSyntax method,
        InvocationExpressionSyntax invocation, Signature signature)
    {
        if (!Options.Track || Unwrap(signature.Type) is not { } result || !dataTypes.TryGetValue(ShortName(result), out var type)
            || type.Properties.Length == 0) return (null, null);
        SyntaxNode node = invocation;
        if (node.Parent is MemberAccessExpressionSyntax member && member.Name.Identifier.ValueText == "ConfigureAwait"
            && member.Parent is InvocationExpressionSyntax configured) node = configured;
        while (node.Parent is ParenthesizedExpressionSyntax) node = node.Parent;
        if (TaskInfo(signature.Type).IsTask && node.Parent is not AwaitExpressionSyntax) return (null, null);
        if (node.Parent is AwaitExpressionSyntax) node = node.Parent;
        while (node.Parent is ParenthesizedExpressionSyntax) node = node.Parent;
        if (node.Parent is BinaryExpressionSyntax coalesce && coalesce.IsKind(SyntaxKind.CoalesceExpression) && coalesce.Left == node)
            node = coalesce;
        var variable = node.Parent switch
        {
            EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax declaration } => declaration.Identifier.Text,
            AssignmentExpressionSyntax assignment when assignment.Right == node => Receiver(assignment.Left),
            _ => null
        };
        if (variable is null) return (null, null);
        var properties = method.DescendantNodes().Where(item => item.SpanStart > node.Span.End)
            .Select(item => item switch
            {
                MemberAccessExpressionSyntax access when Receiver(access.Expression) == variable => access.Name.Identifier.Text,
                ConditionalAccessExpressionSyntax conditional when Receiver(conditional.Expression) == variable =>
                    conditional.WhenNotNull.DescendantNodesAndSelf().OfType<MemberBindingExpressionSyntax>().FirstOrDefault()?.Name.Identifier.Text,
                _ => null
            })
            .Where(name => name is not null && type.Properties.Any(property => property.Name == name))
            .Select(name => name!).Distinct().ToArray();
        return properties.Length > 0
            ? (properties, variable + ": " + string.Join(", ", properties))
            : (null, variable + ": 直接参照したプロパティなし");
    }

    private string Tracking()
    {
        if (!Options.Track) return "";
        return string.Join("\n\n", methods.Select(method =>
        {
            var lines = FindCalls(method).Where(call => call.Traces.Length > 0).SelectMany(call =>
                new[] { $"  {call.Dependency.Argument.Name}.{call.Signature.Name}({string.Join(", ", call.Signature.Args.Select(arg => arg.Type))}) → {Unwrap(call.Signature.Type)}" }
                    .Concat(call.Traces.Select(trace => "    " + trace))
                    .Concat(call.UsedProperties is null ? ["    テストデータ: 型全体を使用"] : [])).ToArray();
            return lines.Length == 0 ? "" : method.Identifier.Text + "(" +
                string.Join(", ", ReadArgs(method.ParameterList.Parameters).Select(arg => $"{arg.Type} {arg.Name}")) + ")\n" + string.Join("\n", lines);
        }).Where(group => group.Length > 0));
    }

    private static string Normalize(string type) => string.Concat(type.Where(character => !char.IsWhiteSpace(character)))
        .Replace("global::System.Threading.Tasks.", "").Replace("System.Threading.Tasks.", "");

    private static (bool IsTask, string Name, string? Result) TaskInfo(string type)
    {
        var syntax = SyntaxFactory.ParseTypeName(type);
        // An array or nullable wrapper around a Task is not itself awaitable.
        if (syntax is NullableTypeSyntax || RightmostName(syntax) is not { } name ||
            name.Identifier.ValueText is not ("Task" or "ValueTask")) return (false, "", null);
        return (true, name.Identifier.ValueText,
            name is GenericNameSyntax generic && generic.TypeArgumentList.Arguments.Count == 1
                ? generic.TypeArgumentList.Arguments[0].ToString() : null);
    }

    private static string? Unwrap(string type)
    {
        var task = TaskInfo(type);
        return task.IsTask ? task.Result : type == "void" ? null : type;
    }

    private static string SimpleValue(string type)
    {
        var task = TaskInfo(type);
        if (task.IsTask)
            return task.Result is { } result ? $"{task.Name}.FromResult<{result}>({SimpleValue(result)})" : task.Name + ".CompletedTask";
        return type switch
        {
            "string" => "string.Empty", "bool" => "false", "int" => "0", "long" => "0L", "short" => "(short)0",
            "byte" => "(byte)0", "double" => "0d", "float" => "0f", "decimal" => "0m", _ => $"default({type})!"
        };
    }

    private static string Indent(int spaces) => new(' ', spaces);

    private string DataValue(Argument argument, int indent, bool record, HashSet<string>? ancestors = null)
    {
        if (argument.Default is not null) return argument.Default;
        if (argument.EntityType is { } entityType)
            return dataTypes.TryGetValue(ShortName(entityType), out var entity) && entity.CanCreate
                ? $"new {entityType}[] {{ {DataValue(new(entityType, argument.Name), indent, false)} }}"
                : $"Array.Empty<{entityType}>()";
        var type = argument.Type;
        var name = ShortName(type);
        if (!dataTypes.TryGetValue(name, out var info) || ancestors?.Contains(name) == true) return SimpleValue(type);
        var declaredType = type.TrimEnd('?').TrimEnd();
        if (info.EnumMember is not null) return declaredType + "." + info.EnumMember;
        if (!info.CanCreate) return SimpleValue(type);
        if ((record || argument.MockReturn) && argument.UsedProperties is null && !info.Properties.Any(property => property.Required))
            return record ? "new()" : $"new {declaredType}()";
        var properties = info.Properties.Where(property => property.Writable &&
            (argument.UsedProperties is null || property.Required || argument.UsedProperties.Contains(property.Name))).ToArray();
        if (properties.Length == 0) return $"new {declaredType}()";
        var visited = new HashSet<string>(ancestors ?? [], StringComparer.Ordinal) { name };
        return $"new {declaredType}\n{Indent(indent)}{{\n" + string.Concat(properties.Select(property =>
            $"{Indent(indent + 4)}{property.Name} = {property.Initializer ?? DataValue(new(property.Type, property.Name), indent + 4, false, visited)},\n"))
            + Indent(indent) + "}";
    }

    private Database[] GetDatabaseContexts(MethodDeclarationSyntax method)
    {
        if (method.Modifiers.Any(SyntaxKind.StaticKeyword)) return [];
        var accesses = method.DescendantNodes().OfType<MemberAccessExpressionSyntax>().ToArray();
        return databases.Values.Select(database => database with { Sets = database.Sets.Where(set => accesses.Any(access =>
            access.Name.Identifier.Text == set.Name && Receiver(access.Expression) is { } receiver && (database.Dependency.Receivers.Contains(receiver) || receiver == database.Field))).ToArray() })
            .ToArray();
    }

    public Output Generate()
    {
        if (target is null) return new("", "", "", "");
        var tests = new List<TestParts>();
        var usesDatabase = false;
        foreach (var index in request.Selected.Distinct())
        {
            if (index < 0 || index >= methods.Length) continue;
            var method = methods[index];
            var signature = ReadSignature(method);
            var calls = FindCalls(method);
            var contexts = GetDatabaseContexts(method);
            var kinds = new List<string>();
            if (Options.ReturnValue && Unwrap(signature.Type) is not null) kinds.Add("ReturnValue");
            if (Options.CallCount && calls.Length > 0) kinds.Add("CallCount");
            if (kinds.Count == 0 && contexts.Length > 0 && Unwrap(signature.Type) is null && (Options.ReturnValue || Options.CallCount))
                kinds.Add("Execution");
            foreach (var kind in kinds)
            {
                usesDatabase |= contexts.Length > 0;
                tests.Add(GenerateTest(signature, method.Modifiers.Any(SyntaxKind.StaticKeyword), kind,
                    kind == "Execution" ? [] : calls, contexts, InputUsage(method)));
            }
        }

        var code = new StringBuilder("using System;\nusing System.Collections.Generic;\nusing System.Threading.Tasks;\nusing System.Text.Json;\nusing Xunit;\nusing Xunit.Abstractions;\nusing Moq;\n");
        if (usesDatabase) code.Append("using Microsoft.EntityFrameworkCore;\nusing Microsoft.EntityFrameworkCore.Storage;\n");
        var testClass = ClassName.TrimStart('@') + "Tests";
        code.Append($"\n// TODO: 対象クラスの名前空間を using に追加\npublic class {testClass}\n{{\n")
            .Append($"    private readonly ITestOutputHelper _output;\n\n    public {testClass}(ITestOutputHelper output)\n    {{\n        _output = output;\n    }}\n\n");
        var combined = string.Concat(tests.Select(test => test.Combined));
        return new(code.Append(combined).Append("}\n").ToString(), FinalizeCode(combined),
            FinalizeCode(string.Concat(tests.Select(test => test.Method))), FinalizeCode(string.Concat(tests.Select(test => test.Data))));
    }

    private static string FinalizeCode(string code) => code.Length == 0 ? "" : code.TrimEnd() + "\n";

    private string[] InputUsage(MethodDeclarationSyntax method)
    {
        var references = method.DescendantNodes().OfType<IdentifierNameSyntax>()
            .Select(node => (Node: node, Symbol: model.GetSymbolInfo(node).Symbol)).ToArray();
        return method.ParameterList.Parameters.Select(parameter =>
        {
            var symbol = model.GetDeclaredSymbol(parameter);
            var usage = new HashSet<string>();
            foreach (var (node, _) in references.Where(reference => symbol is not null &&
                SymbolEqualityComparer.Default.Equals(reference.Symbol, symbol)))
            {
                var conditional = node.Ancestors().Any(parent => parent switch
                {
                    IfStatementSyntax branch => branch.Condition.Span.Contains(node.Span),
                    ConditionalExpressionSyntax branch => branch.Condition.Span.Contains(node.Span),
                    WhileStatementSyntax branch => branch.Condition.Span.Contains(node.Span),
                    DoStatementSyntax branch => branch.Condition.Span.Contains(node.Span),
                    SwitchStatementSyntax branch => branch.Expression.Span.Contains(node.Span),
                    SwitchExpressionSyntax branch => branch.GoverningExpression.Span.Contains(node.Span),
                    _ => false
                });
                var call = node.Ancestors().Any(parent => parent switch
                {
                    ArgumentSyntax argument => argument.Parent?.Parent is InvocationExpressionSyntax or ObjectCreationExpressionSyntax,
                    InvocationExpressionSyntax invocation => invocation.Expression == node ||
                        invocation.Expression is MemberAccessExpressionSyntax access && access.Expression == node && access.Name.Identifier.ValueText == "Invoke",
                    _ => false
                });
                if (conditional) usage.Add("条件分岐として使う");
                if (call) usage.Add("関数に渡す・呼び出す");
                if (!conditional && !call) usage.Add("値を渡す");
            }
            return string.Join(" / ", usage);
        }).ToArray();
    }

    private TestParts GenerateTest(Signature method, bool isStatic, string kind, Call[] calls, Database[] contexts, string[] inputUsage)
    {
        var isReturn = kind == "ReturnValue";
        var label = isReturn ? "戻り値テスト" : kind == "CallCount" ? "呼び出し回数テスト" : "実行テスト";
        var display = method.Name + "の" + label;
        var name = method.Name.TrimStart('@') + "_" + kind + "Test";
        var names = new HashSet<string>(dependencies.Select(dep => dep.Argument.Name.TrimStart('@') + "Mock"))
            { "testCase", "expected", "actual", "target", "testData" };
        string Reserve(string root)
        {
            var result = root;
            for (var suffix = 2; !names.Add(result); suffix++) result = root + "_" + suffix;
            return result;
        }

        var inputs = method.Args.Select((arg, index) => arg with { Name = Reserve("input_" + arg.Name.TrimStart('@')), Usage = Options.InputComments ? inputUsage[index] : null }).ToArray();
        var args = new List<Argument> { new("string", "testCase") };
        args.AddRange(inputs);
        var databasePlans = contexts.Select(context =>
        {
            var entities = context.Sets.Select(set =>
            {
                var parameter = Reserve("insert_" + ShortName(set.Type));
                args.Add(new(set.Type + "[]", parameter, EntityType: set.Type));
                return (Set: set, Parameter: parameter);
            }).ToArray();
            return (Context: context, Variable: context.Field ?? "dbContext", Transaction: Reserve("tran"), Entities: entities);
        }).ToArray();
        var setups = calls.Select(call =>
        {
            var returnType = Unwrap(call.Signature.Type);
            var methodName = call.Signature.Name.TrimStart('@');
            var returnName = returnType is null ? null : Reserve("returnData_" + methodName);
            if (returnName is not null) args.Add(new(returnType!, returnName, UsedProperties: call.UsedProperties, MockReturn: true));
            var count = isReturn ? null : Reserve("expectedCallCount_" + methodName);
            var expected = count is null ? [] : call.Signature.Args.Select(arg => arg with
                { Name = Reserve("expectedArg_" + methodName + "_" + arg.Name.TrimStart('@')) }).ToArray();
            if (count is not null)
            {
                args.Add(new("int", count));
                args.AddRange(expected);
            }
            return (Call: call, ReturnName: returnName, Count: count, Expected: expected);
        }).ToArray();
        if (isReturn) args.Add(new(Unwrap(method.Type)!, "expected"));

        var memberData = Options.RecordData || Options.MemberData || args.Skip(1).Any(arg =>
            arg.Type is not ("string" or "bool" or "int" or "long" or "short" or "byte" or "double" or "float"));
        var recordName = name + "_DataRecord";
        var data = BuildData(args, name, recordName, display, memberData);
        var theory = $"    [Theory(DisplayName = {Quote(display)})]\n";
        var attribute = memberData ? $"    [MemberData(nameof({name}Data))]\n" :
            "    [InlineData(" + string.Join(", ", args.Select((arg, index) =>
                index == 0 ? Quote(display) : UsageBlock(arg) + (arg.Type == "string" ? "\"\"" : SimpleValue(arg.Type)))) + ")]\n";
        string Value(string value) => Options.RecordData && Options.Direct ? "testData." + value : value;
        var isAsync = TaskInfo(method.Type).IsTask;
        var methodParameters = Options.RecordData ? recordName + " testData" : string.Join(", ", args.Select(arg => $"{arg.Type} {arg.Name}"));
        var output = new StringBuilder($"    public {(isAsync ? "async Task" : "void")} {name}({methodParameters})\n    {{\n")
            .Append($"        _output.WriteLine({(Options.RecordData ? "testData.testCase" : "testCase")});\n");
        var indent = 8;
        void Line(string line = "") => output.Append(line.Length > 0 ? Indent(indent) + line : "").Append('\n');

        foreach (var (context, variable, transaction, entities) in databasePlans)
        {
            Line($"using IDbContextTransaction {transaction} = {variable}.Database.BeginTransaction();");
            Line("try");
            Line("{");
            indent += 4;
            foreach (var (set, _) in entities) Line($"{variable}.{set.Name}.ExecuteDelete();");
            if (entities.Length > 0) Line($"{variable}.ChangeTracker.Clear();");
            foreach (var (set, parameter) in entities)
            {
                if (Options.RecordData && !Options.Direct) Line($"var {parameter} = testData.{parameter};");
                Line($"{variable}.{set.Name}.AddRange({Value(parameter)});");
            }
            if (entities.Length > 0) Line($"{variable}.SaveChanges();");
        }
        if (Options.RecordData && !Options.Direct)
            foreach (var arg in args.Skip(1).Where(arg => arg.EntityType is null)) Line($"var {arg.Name} = testData.{arg.Name};");
        Line();
        Line("// モック準備");
        var used = calls.Select(call => call.Dependency).ToHashSet();
        string Mock(Dependency dependency) => dependency.Argument.Name.TrimStart('@') + "Mock";
        foreach (var dependency in dependencies.Where(used.Contains))
            Line($"var {Mock(dependency)} = new Mock<{dependency.Argument.Type}>();");
        string Any(Call call) => string.Join(", ", call.Signature.Args.Select(arg => $"It.IsAny<{arg.Type}>()"));
        foreach (var (call, returnName, _, _) in setups)
        {
            var task = TaskInfo(call.Signature.Type);
            var setup = $"{Mock(call.Dependency)}.Setup(x => x.{call.Signature.Name}({Any(call)}))";
            if (returnName is not null) setup += $".{(task.IsTask ? "ReturnsAsync" : "Returns")}({Value(returnName)})";
            else if (task.IsTask) setup += $".Returns({task.Name}.CompletedTask)";
            Line(setup + ";");
        }
        if (!isStatic)
        {
            var dbVariables = databasePlans.ToDictionary(plan => plan.Context.Dependency, plan => plan.Variable);
            Line($"var target = new {ClassName}({string.Join(", ", dependencies.Select(dependency =>
                dbVariables.GetValueOrDefault(dependency) ?? (used.Contains(dependency) ? Mock(dependency) + ".Object" : "null")))});");
        }
        Line();
        Line($"{(isReturn ? "var actual = " : "")}{(isAsync ? "await " : "")}{(isStatic ? ClassName : "target")}.{method.Name}({string.Join(", ", inputs.Select(arg => Value(arg.Name)))});");
        Line();
        if (isReturn)
            Line(Options.Json ? $"Assert.Equal(JsonSerializer.Serialize({Value("expected")}), JsonSerializer.Serialize(actual));"
                : $"Assert.Equal({Value("expected")}, actual);");
        else
            foreach (var (call, _, count, expected) in setups)
            {
                if (count is null) continue;
                var start = $"{Mock(call.Dependency)}.Verify(x => x.{call.Signature.Name}(";
                var end = $"), Times.Exactly({Value(count)}));";
                Line(start + Any(call) + end);
                if (expected.Length > 0) Line(start + string.Join(", ", expected.Select(arg => Value(arg.Name))) + end);
            }
        foreach (var (_, _, transaction, _) in databasePlans.Reverse())
        {
            indent -= 4;
            Line("}");
            Line("finally");
            Line("{");
            Line("    " + transaction + ".Rollback();");
            Line("}");
        }
        var methodBody = output.Append("    }\n\n").ToString();
        return new(memberData ? data : $"    // {name}\n{attribute}\n",
            theory + (memberData ? attribute : "") + methodBody, data + theory + attribute + methodBody);
    }

    private static string UsageBlock(Argument arg) => string.IsNullOrEmpty(arg.Usage) ? "" : $"/* {arg.Name}: {arg.Usage} */ ";
    private static string UsageLine(Argument arg) => string.IsNullOrEmpty(arg.Usage) ? "" : " // " + arg.Usage;

    private string BuildData(List<Argument> args, string name, string recordName, string display, bool memberData)
    {
        if (!memberData) return "";
        if (!Options.RecordData)
        {
            var values = new[] { Quote(display) }.Concat(args.Skip(1).Select(arg => UsageBlock(arg) + DataValue(arg, 12, false)));
            return $"    public static IEnumerable<object[]> {name}Data =>\n        new List<object[]>\n        {{\n"
                + "            new object[] { " + string.Join(", ", values) + " } // TODO: テストデータ設定\n        };\n\n";
        }

        var required = Options.Required ? "required " : "";
        var accessors = Options.Multiline ? "\n        {\n            get;\n            init;\n        }" : " { get; init; }";
        string InitialValue(Argument arg, int indent) => arg.Name == "testCase" ? "string.Empty" : DataValue(arg, indent, true);
        var output = new StringBuilder($"    public record {recordName}\n    {{\n");
        foreach (var arg in args)
        {
            output.Append($"        public {required}{arg.Type} {arg.Name}");
            output.Append(accessors);
            if (!Options.Required) output.Append($" = {InitialValue(arg, 8)};");
            output.Append('\n');
        }
        output.Append("    }\n\n");

        if (Options.RecordList)
        {
            output.Append($"    public static IEnumerable<object[]> {name}Data =>\n        new List<object[]>\n        {{\n")
                .Append($"            new object[]\n            {{\n                new {recordName}\n                {{\n")
                .Append($"                    testCase = {Quote(display)},\n");
            foreach (var arg in args.Skip(1).Where(arg => Options.Required || !string.IsNullOrEmpty(arg.Usage)))
                output.Append($"                    {arg.Name} = {InitialValue(arg, 20)},{UsageLine(arg)}\n");
            return output.Append("                },\n            },\n        };\n\n").ToString();
        }

        output.Append($"    public static IEnumerable<object[]> {name}Data()\n    {{\n        var baseline = new {recordName}");
        if (Options.Required)
        {
            output.Append("\n        {\n");
            foreach (var arg in args) output.Append($"            {arg.Name} = {InitialValue(arg, 12)},{UsageLine(arg)}\n");
            output.Append("        };\n\n");
        }
        else output.Append("();\n\n");
        output.Append("        var cases = new List<object[]>();\n")
            .Append($"        var firstCase = baseline with\n        {{\n            testCase = {Quote(display)},\n");
        if (!Options.Required)
            foreach (var arg in args.Where(arg => !string.IsNullOrEmpty(arg.Usage)))
                output.Append($"            {arg.Name} = baseline.{arg.Name},{UsageLine(arg)}\n");
        return output.Append("        };\n")
            .Append("        cases.Add(new object[] { firstCase });\n\n")
            .Append("        // var additionalCase = baseline with { testCase = \"追加ケース\" };\n")
            .Append("        // cases.Add(new object[] { additionalCase });\n\n        return cases;\n    }\n\n").ToString();
    }
}
