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
    bool Required, bool Direct, bool Multiline, bool RecordList, bool Track, bool Branches);
sealed record Argument(string Type, string Name, string? Default = null, string[]? UsedProperties = null, bool MockReturn = false);
sealed record Dependency(Argument Argument, HashSet<string> Receivers);
sealed record Signature(string Type, string Name, Argument[] Args);
sealed record Call(Dependency Dependency, Signature Signature, string[]? UsedProperties, string[] Traces, int[] Sites);
sealed record Property(string Type, string Name, bool Writable, bool Required, string? Initializer);
sealed record DataType(Property[] Properties, bool CanCreate, string? EnumMember = null);
sealed record DbSet(string Type, string Name);
sealed record Database(Dependency Dependency, string Factory, DbSet[] Sets);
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

        if (!ClassName.EndsWith("Repository", StringComparison.Ordinal)) return;
        var contextTypes = dependencyTypes.Concat(propertyTrees.SelectMany(tree =>
            tree.GetRoot().DescendantNodes().OfType<TypeDeclarationSyntax>())).ToArray();
        for (var index = 0; index < dependencies.Length; index++)
        {
            var dependency = dependencies[index];
            var context = contextTypes.LastOrDefault(type => type.Identifier.ValueText == ShortName(dependency.Argument.Type)
                && type.BaseList?.Types.Any(parent => ShortName(parent.Type.ToString()) == "DbContext") == true);
            if (context is null) continue;
            var sets = context.Members.OfType<PropertyDeclarationSyntax>()
                .Select(property => (Property: property, Generic: RightmostName(property.Type) as GenericNameSyntax))
                .Where(pair => pair.Generic?.Identifier.ValueText == "DbSet" && pair.Generic.TypeArgumentList.Arguments.Count == 1)
                .Select(pair => new DbSet(pair.Generic!.TypeArgumentList.Arguments[0].ToString(), pair.Property.Identifier.Text)).ToArray();
            databases[dependency] = new(dependency, "CreateTestDbContext" + (index == 0 ? "" : (index + 1).ToString()), sets);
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
                    Traces = previous.Traces.Concat(trace is null ? [] : [trace]).ToArray(),
                    Sites = [.. previous.Sites, invocation.SpanStart]
                };
            else
                calls[key] = new(dependency, signature, properties, trace is null ? [] : [trace], [invocation.SpanStart]);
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

    private Database[] FindDatabaseAccess(MethodDeclarationSyntax method)
    {
        if (method.Modifiers.Any(SyntaxKind.StaticKeyword)) return [];
        var accesses = method.DescendantNodes().OfType<MemberAccessExpressionSyntax>().ToArray();
        return databases.Values.Select(database => database with { Sets = database.Sets.Where(set => accesses.Any(access =>
            access.Name.Identifier.Text == set.Name && Receiver(access.Expression) is { } receiver && database.Dependency.Receivers.Contains(receiver))).ToArray() })
            .Where(database => database.Sets.Length > 0).ToArray();
    }

    public Output Generate()
    {
        if (target is null) return new("", "", "", "");
        var tests = new List<TestParts>();
        var factories = new Dictionary<string, string>();
        foreach (var index in request.Selected.Distinct())
        {
            if (index < 0 || index >= methods.Length) continue;
            var method = methods[index];
            var signature = ReadSignature(method);
            var calls = FindCalls(method);
            var contexts = FindDatabaseAccess(method);
            var kinds = new List<string>();
            if (Options.ReturnValue && Unwrap(signature.Type) is not null) kinds.Add("ReturnValue");
            if (Options.CallCount && calls.Length > 0) kinds.Add("CallCount");
            if (kinds.Count == 0 && contexts.Length > 0 && Unwrap(signature.Type) is null && (Options.ReturnValue || Options.CallCount))
                kinds.Add("Execution");
            if (kinds.Count == 0 && Options.Branches && method.DescendantNodes().Any(node => node is IfStatementSyntax or ConditionalExpressionSyntax) &&
                Unwrap(signature.Type) is null && (Options.ReturnValue || Options.CallCount)) kinds.Add("Execution");
            foreach (var kind in kinds)
            {
                foreach (var context in contexts) factories[context.Factory] = context.Dependency.Argument.Type;
                tests.Add(GenerateTest(signature, method.Modifiers.Any(SyntaxKind.StaticKeyword), kind,
                    kind == "Execution" ? [] : calls, contexts, PlanBranches(method, kind, calls)));
            }
        }

        var code = new StringBuilder("using System;\nusing System.Collections.Generic;\nusing System.Threading.Tasks;\nusing System.Text.Json;\nusing Xunit;\nusing Xunit.Abstractions;\nusing Moq;\n");
        if (factories.Count > 0) code.Append("using Microsoft.EntityFrameworkCore;\nusing Microsoft.EntityFrameworkCore.Storage;\n");
        var testClass = ClassName.TrimStart('@') + "Tests";
        code.Append($"\n// TODO: 対象クラスの名前空間を using に追加\npublic class {testClass}\n{{\n")
            .Append($"    private readonly ITestOutputHelper _output;\n\n    public {testClass}(ITestOutputHelper output)\n    {{\n        _output = output;\n    }}\n\n");
        var factoryCode = string.Concat(factories.Select(pair =>
            $"    private {pair.Value} {pair.Key}()\n    {{\n        // TODO: テスト専用のリレーショナル DB を設定する。\n        throw new NotImplementedException();\n    }}\n\n"));
        var combined = factoryCode + string.Concat(tests.Select(test => test.Combined));
        return new(code.Append(combined).Append("}\n").ToString(), FinalizeCode(combined),
            FinalizeCode(string.Concat(tests.Select(test => test.Method))), FinalizeCode(string.Concat(tests.Select(test => test.Data))));
    }

    private static string FinalizeCode(string code) => code.Length == 0 ? "" : code.TrimEnd() + "\n";

    private TestParts GenerateTest(Signature method, bool isStatic, string kind, Call[] calls, Database[] contexts, BranchPlan branches)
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

        var inputs = method.Args.Select(arg => arg with { Name = Reserve("input_" + arg.Name.TrimStart('@')) }).ToArray();
        var args = new List<Argument> { new("string", "testCase") };
        args.AddRange(inputs);
        var databasePlans = contexts.Select(context =>
        {
            var entities = context.Sets.Select(set =>
            {
                var parameter = Reserve("insert_" + ShortName(set.Type));
                args.Add(new(set.Type + "[]", parameter, $"Array.Empty<{set.Type}>()"));
                return (Set: set, Parameter: parameter);
            }).ToArray();
            return (Context: context, Variable: Reserve("dbContext"), Transaction: Reserve("tran"), Entities: entities);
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

        var memberData = branches.Cases.Length > 0 || branches.Uncovered.Length > 0 || Options.RecordData || Options.MemberData || args.Skip(1).Any(arg =>
            arg.Type is not ("string" or "bool" or "int" or "long" or "short" or "byte" or "double" or "float"));
        var recordName = name + "_DataRecord";
        var data = BuildData(args, name, recordName, display, memberData, branches, kind, inputs,
            setups.Select(setup => (setup.Count, setup.Expected)).ToArray());
        var theory = $"    [Theory(DisplayName = {Quote(display)})]\n";
        var attribute = memberData ? $"    [MemberData(nameof({name}Data))]\n" :
            "    [InlineData(" + string.Join(", ", args.Select((arg, index) =>
                index == 0 ? Quote(display) : arg.Type == "string" ? "\"\"" : SimpleValue(arg.Type))) + ")]\n";
        string Value(string value) => Options.RecordData && Options.Direct ? "testData." + value : value;
        var isAsync = TaskInfo(method.Type).IsTask;
        var methodParameters = Options.RecordData ? recordName + " testData" : string.Join(", ", args.Select(arg => $"{arg.Type} {arg.Name}"));
        var output = new StringBuilder($"    public {(isAsync ? "async Task" : "void")} {name}({methodParameters})\n    {{\n")
            .Append($"        _output.WriteLine({(Options.RecordData ? "testData.testCase" : "testCase")});\n");
        var indent = 8;
        void Line(string line = "") => output.Append(line.Length > 0 ? Indent(indent) + line : "").Append('\n');

        foreach (var (context, variable, transaction, entities) in databasePlans)
        {
            Line($"using var {variable} = {context.Factory}();");
            Line($"using IDbContextTransaction {transaction} = {variable}.Database.BeginTransaction();");
            Line("try");
            Line("{");
            indent += 4;
            foreach (var (set, _) in entities) Line($"{variable}.{set.Name}.ExecuteDelete();");
            Line($"{variable}.ChangeTracker.Clear();");
            foreach (var (set, parameter) in entities)
            {
                if (Options.RecordData && !Options.Direct) Line($"var {parameter} = testData.{parameter};");
                Line($"{variable}.{set.Name}.AddRange({Value(parameter)});");
            }
            Line($"{variable}.SaveChanges();");
        }
        if (Options.RecordData && !Options.Direct)
            foreach (var arg in args.Skip(1).Where(arg => arg.Default is null)) Line($"var {arg.Name} = testData.{arg.Name};");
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

    private sealed record CallExpectation(int Count, string[]? Arguments);
    private sealed record BranchCase(string Label, Dictionary<int, string> Inputs, string? Expected,
        bool Throws, CallExpectation[]? Calls = null);
    private sealed record BranchPlan(BranchCase[] Cases, string[] Uncovered)
    {
        public static readonly BranchPlan Empty = new([], []);
    }
    private readonly record struct Evaluated(bool Known, object? Value);
    private readonly record struct Flow(bool Stops, Evaluated Return, bool Throws = false, int? ReturnSite = null);
    private sealed record Candidate(object? Value, string Code);

    private sealed class Probe
    {
        public Dictionary<ISymbol, Evaluated> Values { get; } = new(SymbolEqualityComparer.Default);
        public List<(int Position, bool Taken)> Decisions { get; } = [];
        public Dictionary<int, Evaluated[]> Calls { get; } = new();
        public Dictionary<int, (int Position, bool Taken)[]> CallDecisions { get; } = new();
        public bool CallsKnown { get; set; } = true;
    }

    private BranchPlan PlanBranches(MethodDeclarationSyntax method, string kind, Call[] calls)
    {
        if (!Options.Branches) return BranchPlan.Empty;
        SyntaxNode? body = method.Body ?? (SyntaxNode?)method.ExpressionBody?.Expression;
        if (body is null) return BranchPlan.Empty;
        var nodes = body.DescendantNodesAndSelf(node => node is not (LocalFunctionStatementSyntax or AnonymousFunctionExpressionSyntax)).ToArray();
        var conditions = nodes.Select(node => node switch
        {
            IfStatementSyntax branch => branch.Condition,
            ConditionalExpressionSyntax conditional => conditional.Condition,
            _ => null
        }).OfType<ExpressionSyntax>().ToArray();
        if (conditions.Length == 0) return BranchPlan.Empty;

        int Line(SyntaxNode node) => node.GetLocation().GetLineSpan().StartLinePosition.Line + 1;
        var conditionNames = nodes.Where(node => node is IfStatementSyntax or ConditionalExpressionSyntax)
            .ToDictionary(node => node.SpanStart, node => $"{(node is IfStatementSyntax ? "if" : "?:")} L{Line(node)}");
        var targetNames = new Dictionary<int, string>();
        if (kind == "ReturnValue")
        {
            foreach (var returned in nodes.OfType<ReturnStatementSyntax>()) targetNames[returned.SpanStart] = $"return L{Line(returned)}";
            if (body is ExpressionSyntax) targetNames[body.SpanStart] = $"return L{Line(body)}";
        }
        else if (kind == "CallCount")
        {
            var lines = nodes.OfType<InvocationExpressionSyntax>().ToDictionary(node => node.SpanStart, Line);
            foreach (var call in calls)
                foreach (var site in call.Sites)
                    if (lines.TryGetValue(site, out var line)) targetNames[site] = $"{call.Signature.Name}() L{line}";
        }

        var parameters = method.ParameterList.Parameters
            .Select(parameter => (Parameter: parameter, Symbol: model.GetDeclaredSymbol(parameter) as IParameterSymbol)).ToArray();
        var used = conditions.SelectMany(condition => condition.DescendantNodesAndSelf().OfType<IdentifierNameSyntax>())
            .Select(identifier => model.GetSymbolInfo(identifier).Symbol).Where(symbol => symbol is not null)
            .ToHashSet(SymbolEqualityComparer.Default);
        foreach (var local in nodes.OfType<VariableDeclaratorSyntax>())
            if (local.Initializer is { } initializer)
                foreach (var identifier in initializer.Value.DescendantNodesAndSelf().OfType<IdentifierNameSyntax>())
                    if (model.GetSymbolInfo(identifier).Symbol is IParameterSymbol parameter) used.Add(parameter);

        var constants = conditions.SelectMany(condition => condition.DescendantNodesAndSelf().OfType<ExpressionSyntax>())
            .Select(expression => model.GetConstantValue(expression)).Where(value => value.HasValue)
            .Select(value => value.Value).Distinct().ToArray();
        var domains = parameters.Select(parameter => parameter.Symbol is { } symbol && used.Contains(symbol)
            ? Candidates(parameter.Parameter.Type?.ToString() ?? "", constants) : []).ToArray();
        var coveredSites = new HashSet<int>();
        var coveredDecisions = new HashSet<(int Position, bool Taken)>();
        var coveredPaths = new HashSet<(int Site, int Position, bool Taken)>();
        var cases = new List<BranchCase>();
        var combination = new Candidate?[parameters.Length];
        var remaining = 2048;
        var expectedType = Unwrap(method.ReturnType.ToString());

        void Explore(int index)
        {
            if (remaining == 0) return;
            if (index < combination.Length)
            {
                if (domains[index].Length == 0) Explore(index + 1);
                else foreach (var candidate in domains[index])
                {
                    combination[index] = candidate;
                    Explore(index + 1);
                    if (remaining == 0) break;
                }
                return;
            }

            remaining--;
            var probe = new Probe();
            var inputs = new Dictionary<int, string>();
            for (var parameterIndex = 0; parameterIndex < combination.Length; parameterIndex++)
                if (combination[parameterIndex] is { } candidate && parameters[parameterIndex].Symbol is { } symbol)
                {
                    probe.Values[symbol] = new(true, candidate.Value);
                    inputs[parameterIndex] = candidate.Code;
                }

            var flow = body is StatementSyntax statement ? FollowBranch(statement, probe) :
                new Flow(true, Evaluate((ExpressionSyntax)body, probe), ReturnSite: body.SpanStart);
            var complete = !flow.Stops || flow.ReturnSite is not null || flow.Throws;
            var sites = kind switch
            {
                "ReturnValue" when flow.ReturnSite is { } site => new[] { site },
                "CallCount" => probe.Calls.Keys.Where(targetNames.ContainsKey).ToArray(),
                _ => []
            };
            if (kind == "ReturnValue" && sites.Length == 0) return;
            // A completed path with no call is useful as a zero-call case.
            if (kind == "CallCount" && sites.Length == 0 && (!complete || !probe.CallsKnown || flow.Throws || probe.Decisions.Count == 0)) return;
            if (kind == "Execution" && (!complete || probe.Decisions.Count == 0)) return;

            var targets = sites.Length == 0 ? new[] { -1 } : sites;
            var newSites = sites.Where(coveredSites.Add).ToArray();
            var pathDecisions = new List<(int Position, bool Taken)>();
            var newDecision = false;
            foreach (var site in targets)
            {
                IEnumerable<(int Position, bool Taken)> decisions = kind == "CallCount" && site >= 0
                    ? probe.CallDecisions[site] : probe.Decisions;
                foreach (var decision in decisions)
                {
                    pathDecisions.Add(decision);
                    coveredDecisions.Add(decision);
                    newDecision |= coveredPaths.Add((site, decision.Position, decision.Taken));
                }
            }
            if (newSites.Length == 0 && !newDecision) return;
            var targetLabel = sites.Length != 0 ? string.Join(", ", sites.Select(site => targetNames[site])) :
                kind == "CallCount" ? "呼び出しなし" : "実行";
            var path = string.Join(" / ", pathDecisions.Distinct().Select(side =>
                $"{conditionNames[side.Position]}: {(side.Taken ? "true" : "false")}"));
            var expected = flow.Return.Known && expectedType is not null ? Literal(flow.Return.Value, expectedType) : null;
            cases.Add(new(path.Length == 0 ? targetLabel : $"{targetLabel} ← {path}", inputs, expected, flow.Throws,
                kind == "CallCount" && complete && probe.CallsKnown && !flow.Throws ? ExpectedCalls(calls, probe) : null));
        }

        Explore(0);
        var uncovered = targetNames.Where(pair => !coveredSites.Contains(pair.Key)).Select(pair => pair.Value)
            .Concat(conditionNames.SelectMany(pair => new[] { true, false }
                .Where(taken => !coveredDecisions.Contains((pair.Key, taken)))
                .Select(taken => $"{pair.Value} {(taken ? "true" : "false")}"))).ToArray();
        return new(cases.ToArray(), uncovered);
    }

    private static CallExpectation[] ExpectedCalls(Call[] calls, Probe probe) => calls.Select(call =>
    {
        var invocations = call.Sites.Where(probe.Calls.ContainsKey).Select(site => probe.Calls[site]).ToArray();
        if (invocations.Length == 0) return new CallExpectation(0, []);
        var first = invocations[0];
        if (first.Length != call.Signature.Args.Length || first.Any(argument => !argument.Known)
            || invocations.Any(invocation => !invocation.SequenceEqual(first))) return new CallExpectation(invocations.Length, null);
        var literals = first.Select((argument, index) => Literal(argument.Value, call.Signature.Args[index].Type)).ToArray();
        return new CallExpectation(invocations.Length, literals.All(literal => literal is not null)
            ? literals.Select(literal => literal!).ToArray() : null);
    }).ToArray();

    private static Candidate[] Candidates(string type, object?[] constants)
    {
        var plain = type.TrimEnd('?');
        var values = new List<object?>();
        if (type.EndsWith('?') || plain == "string") values.Add(null);
        if (plain == "bool") values.AddRange([false, true]);
        else if (plain == "string")
        {
            values.Add("");
            values.AddRange(constants.OfType<string>());
            var other = "sample";
            while (values.Contains(other)) other += "_";
            values.Add(other);
        }
        else if (IntegerBounds(plain) is { } bounds)
        {
            values.AddRange(new decimal[] { 0, 1, -1 }.Where(number => number >= bounds.Min && number <= bounds.Max).Cast<object>());
            foreach (var constant in constants)
                if (Number(constant) is { } number)
                    foreach (var offset in new[] { 0m, -1m, 1m })
                        if (number + offset >= bounds.Min && number + offset <= bounds.Max)
                            values.Add(number + offset);
        }

        return values.Distinct().Select(value => (Value: value, Code: Literal(value, type)))
            .Where(candidate => candidate.Code is not null).Select(candidate => new Candidate(candidate.Value, candidate.Code!)).ToArray();
    }

    private static (decimal Min, decimal Max)? IntegerBounds(string type) => type switch
    {
        "byte" => (byte.MinValue, byte.MaxValue), "sbyte" => (sbyte.MinValue, sbyte.MaxValue),
        "short" => (short.MinValue, short.MaxValue), "ushort" => (ushort.MinValue, ushort.MaxValue),
        "int" => (int.MinValue, int.MaxValue), "uint" => (uint.MinValue, uint.MaxValue),
        "long" => (long.MinValue, long.MaxValue), "ulong" => (ulong.MinValue, ulong.MaxValue), _ => null
    };

    private static decimal? Number(object? value) => value is byte or sbyte or short or ushort or int or uint or long or ulong or decimal
        ? Convert.ToDecimal(value, System.Globalization.CultureInfo.InvariantCulture) : null;

    private static string? Literal(object? value, string type)
    {
        if (value is null) return type.EndsWith('?') || type is "string" or "object" ? "null" : null;
        var plain = type.TrimEnd('?');
        if (value is bool boolean && plain == "bool") return boolean ? "true" : "false";
        if (value is string text && plain == "string") return Quote(text);
        if (Number(value) is not { } number || IntegerBounds(plain) is not { } bounds ||
            number < bounds.Min || number > bounds.Max || decimal.Truncate(number) != number) return null;
        var digits = number.ToString(System.Globalization.CultureInfo.InvariantCulture);
        return plain switch
        {
            "int" => digits, "uint" => digits + "U", "long" => digits + "L", "ulong" => digits + "UL",
            _ => "(" + plain + ")(" + digits + ")"
        };
    }

    private Flow FollowBranch(StatementSyntax statement, Probe probe)
    {
        switch (statement)
        {
            case BlockSyntax block:
                foreach (var child in block.Statements)
                {
                    var flow = FollowBranch(child, probe);
                    if (flow.Stops) return flow;
                }
                return default;
            case IfStatementSyntax branch:
                if (Evaluate(branch.Condition, probe).Value is not bool taken) return new(true, default);
                probe.Decisions.Add((branch.SpanStart, taken));
                var selected = taken ? branch.Statement : branch.Else?.Statement;
                return selected is null ? default : FollowBranch(selected, probe);
            case ReturnStatementSyntax returned:
                return new(true, returned.Expression is { } expression ? Evaluate(expression, probe) : default,
                    ReturnSite: returned.SpanStart);
            case ThrowStatementSyntax:
                return new(true, default, true);
            case LocalDeclarationStatementSyntax declaration:
                foreach (var local in declaration.Declaration.Variables)
                {
                    if (local.Initializer is { } initializer && CanChangeInput(initializer.Value)) return new(true, default);
                    if (model.GetDeclaredSymbol(local) is { } symbol)
                        probe.Values[symbol] = local.Initializer is { } value ? Evaluate(value.Value, probe) : default;
                }
                return default;
            case ExpressionStatementSyntax { Expression: AssignmentExpressionSyntax assignment }
                when assignment.IsKind(SyntaxKind.SimpleAssignmentExpression) && assignment.Left is IdentifierNameSyntax
                    && model.GetSymbolInfo(assignment.Left).Symbol is ILocalSymbol or IParameterSymbol
                    && !CanChangeInput(assignment.Right):
                probe.Values[model.GetSymbolInfo(assignment.Left).Symbol!] = Evaluate(assignment.Right, probe);
                return default;
            case ExpressionStatementSyntax expressionStatement when !CanChangeInput(expressionStatement.Expression):
                Evaluate(expressionStatement.Expression, probe);
                return default;
            case LocalFunctionStatementSyntax:
            case EmptyStatementSyntax:
                return default;
            default:
                return new(true, default);
        }
    }

    private static bool CanChangeInput(ExpressionSyntax expression) => expression.DescendantNodesAndSelf().Any(node =>
        node is AssignmentExpressionSyntax or RefExpressionSyntax ||
        node is ArgumentSyntax { RefKindKeyword.RawKind: not 0 } ||
        node.IsKind(SyntaxKind.PreIncrementExpression) || node.IsKind(SyntaxKind.PostIncrementExpression) ||
        node.IsKind(SyntaxKind.PreDecrementExpression) || node.IsKind(SyntaxKind.PostDecrementExpression));

    private Evaluated Evaluate(ExpressionSyntax expression, Probe probe)
    {
        if (expression is ConditionalExpressionSyntax conditional)
        {
            if (Evaluate(conditional.Condition, probe).Value is not bool taken)
            {
                MarkUncertainCalls(conditional.WhenTrue, probe);
                MarkUncertainCalls(conditional.WhenFalse, probe);
                return default;
            }
            probe.Decisions.Add((conditional.SpanStart, taken));
            return Evaluate(taken ? conditional.WhenTrue : conditional.WhenFalse, probe);
        }
        if (expression is AwaitExpressionSyntax awaited) return Evaluate(awaited.Expression, probe);
        if (expression is InvocationExpressionSyntax invocation)
        {
            if (invocation.Expression is MemberAccessExpressionSyntax access) Evaluate(access.Expression, probe);
            probe.Calls[invocation.SpanStart] = invocation.ArgumentList.Arguments
                .Select(argument => Evaluate(argument.Expression, probe)).ToArray();
            probe.CallDecisions[invocation.SpanStart] = [.. probe.Decisions];
            return default;
        }
        if (expression is ConditionalAccessExpressionSyntax conditionalAccess)
        {
            var receiver = Evaluate(conditionalAccess.Expression, probe);
            if (receiver.Known && receiver.Value is null) return new(true, null);
            MarkUncertainCalls(conditionalAccess.WhenNotNull, probe);
            return default;
        }
        var constant = model.GetConstantValue(expression);
        if (constant.HasValue) return new(true, constant.Value);
        if (expression is ParenthesizedExpressionSyntax parentheses) return Evaluate(parentheses.Expression, probe);
        if (expression is IdentifierNameSyntax && model.GetSymbolInfo(expression).Symbol is { } symbol)
            return probe.Values.GetValueOrDefault(symbol);
        if (expression is PrefixUnaryExpressionSyntax prefix && prefix.IsKind(SyntaxKind.LogicalNotExpression))
            return Evaluate(prefix.Operand, probe).Value is bool negated ? new(true, !negated) : default;
        if (expression is IsPatternExpressionSyntax pattern)
        {
            var input = Evaluate(pattern.Expression, probe);
            if (!input.Known) return default;
            return pattern.Pattern switch
            {
                ConstantPatternSyntax { Expression.RawKind: (int)SyntaxKind.NullLiteralExpression } => new(true, input.Value is null),
                UnaryPatternSyntax { Pattern: ConstantPatternSyntax { Expression.RawKind: (int)SyntaxKind.NullLiteralExpression } } => new(true, input.Value is not null),
                _ => default
            };
        }
        if (expression is not BinaryExpressionSyntax binary)
        {
            MarkUncertainCalls(expression, probe);
            return default;
        }
        var left = Evaluate(binary.Left, probe);
        if (!left.Known && binary.Kind() is SyntaxKind.LogicalAndExpression or SyntaxKind.LogicalOrExpression or SyntaxKind.CoalesceExpression)
        {
            MarkUncertainCalls(binary.Right, probe);
            return default;
        }
        if (binary.IsKind(SyntaxKind.LogicalAndExpression) && left.Value is false) return new(true, false);
        if (binary.IsKind(SyntaxKind.LogicalOrExpression) && left.Value is true) return new(true, true);
        if (binary.IsKind(SyntaxKind.CoalesceExpression) && left.Value is not null) return left;
        var right = Evaluate(binary.Right, probe);
        if (binary.IsKind(SyntaxKind.CoalesceExpression)) return right;
        if (!left.Known || !right.Known) return default;
        if (left.Value is bool a && right.Value is bool b)
        {
            if (binary.IsKind(SyntaxKind.LogicalAndExpression)) return new(true, a && b);
            if (binary.IsKind(SyntaxKind.LogicalOrExpression)) return new(true, a || b);
        }
        var leftNumber = Number(left.Value);
        var rightNumber = Number(right.Value);
        var equal = leftNumber.HasValue && rightNumber.HasValue ? leftNumber == rightNumber : Equals(left.Value, right.Value);
        return binary.Kind() switch
        {
            SyntaxKind.EqualsExpression => new(true, equal), SyntaxKind.NotEqualsExpression => new(true, !equal),
            SyntaxKind.LessThanExpression => new(true, leftNumber < rightNumber),
            SyntaxKind.LessThanOrEqualExpression => new(true, leftNumber <= rightNumber),
            SyntaxKind.GreaterThanExpression => new(true, leftNumber > rightNumber),
            SyntaxKind.GreaterThanOrEqualExpression => new(true, leftNumber >= rightNumber),
            _ => default,
        };
    }

    private static void MarkUncertainCalls(ExpressionSyntax expression, Probe probe)
    {
        if (expression.DescendantNodesAndSelf().OfType<InvocationExpressionSyntax>().Any()) probe.CallsKnown = false;
    }

    private string BuildData(List<Argument> args, string name, string recordName, string display, bool memberData,
        BranchPlan branches, string kind, Argument[] inputs, (string? Count, Argument[] Expected)[] setups)
    {
        if (!memberData) return "";
        var patterns = branches.Cases.Length == 0
            ? new[] { new BranchCase("", new(), null, false) } : branches.Cases;
        var output = new StringBuilder();
        if (branches.Uncovered.Length > 0)
            output.Append("    // TODO: 到達する入力を自動作成できなかった箇所: ")
                .Append(string.Join(", ", branches.Uncovered)).Append('\n');

        string CaseName(BranchCase pattern) => Quote(pattern.Label.Length == 0 ? display : display + " / " + pattern.Label);
        Dictionary<string, string> Overrides(BranchCase pattern)
        {
            var values = pattern.Inputs.ToDictionary(pair => inputs[pair.Key].Name, pair => pair.Value);
            values["testCase"] = CaseName(pattern);
            if (kind == "ReturnValue" && pattern.Expected is not null) values["expected"] = pattern.Expected;
            if (pattern.Calls is { } calls)
                for (var index = 0; index < setups.Length; index++)
                {
                    var (count, expected) = setups[index];
                    if (count is null) continue;
                    values[count] = calls[index].Count.ToString(System.Globalization.CultureInfo.InvariantCulture);
                    if (calls[index].Arguments is { Length: > 0 } arguments)
                        for (var argument = 0; argument < expected.Length; argument++)
                            values[expected[argument].Name] = arguments[argument];
                }
            return values;
        }

        void AddReviewNote(BranchCase pattern, int indent)
        {
            if (pattern.Label.Length == 0) return;
            var notes = new List<string>();
            if (pattern.Throws) notes.Add("例外経路。テストの例外検証を追加");
            else if (kind == "ReturnValue" && pattern.Expected is null) notes.Add("戻り値の期待値を設定");
            if (kind == "CallCount" && pattern.Calls is null) notes.Add("モックの期待回数と引数を設定");
            else if (kind == "CallCount" && pattern.Calls?.Any(call => call.Arguments is null) == true)
                notes.Add("モックに渡す期待引数を確認");
            if (args.Any(arg => arg.MockReturn)) notes.Add("モックの戻り値を確認");
            if (notes.Count > 0) output.Append(Indent(indent)).Append("// TODO: ").AppendJoin("。", notes).Append('\n');
        }

        if (!Options.RecordData)
        {
            output.Append($"    public static IEnumerable<object[]> {name}Data =>\n        new List<object[]>\n        {{\n");
            foreach (var pattern in patterns)
            {
                AddReviewNote(pattern, 12);
                var overrides = Overrides(pattern);
                var values = args.Select(arg => overrides.GetValueOrDefault(arg.Name) ?? DataValue(arg, 12, false));
                output.Append("            new object[] { ").AppendJoin(", ", values).Append(" },\n");
            }
            return output.Append("        };\n\n").ToString();
        }

        var required = Options.Required ? "required " : "";
        var accessors = Options.Multiline ? "\n        {\n            get;\n            init;\n        }" : " { get; init; }";
        string InitialValue(Argument arg, int indent) => arg.Name == "testCase" ? "string.Empty" : DataValue(arg, indent, true);
        output.Append($"    public record {recordName}\n    {{\n");
        foreach (var arg in args)
        {
            output.Append($"        public {required}{arg.Type} {arg.Name}{accessors}");
            if (!Options.Required) output.Append($" = {InitialValue(arg, 8)};");
            output.Append('\n');
        }
        output.Append("    }\n\n");

        if (Options.RecordList)
        {
            output.Append($"    public static IEnumerable<object[]> {name}Data =>\n        new List<object[]>\n        {{\n");
            foreach (var pattern in patterns)
            {
                AddReviewNote(pattern, 12);
                var overrides = Overrides(pattern);
                output.Append($"            new object[]\n            {{\n                new {recordName}\n                {{\n");
                foreach (var arg in args)
                {
                    if (overrides.TryGetValue(arg.Name, out var value))
                        output.Append($"                    {arg.Name} = {value},\n");
                    else if (Options.Required)
                        output.Append($"                    {arg.Name} = {InitialValue(arg, 20)},\n");
                }
                output.Append("                },\n            },\n");
            }
            return output.Append("        };\n\n").ToString();
        }

        output.Append($"    public static IEnumerable<object[]> {name}Data()\n    {{\n        var baseline = new {recordName}");
        if (Options.Required)
        {
            output.Append("\n        {\n");
            foreach (var arg in args) output.Append($"            {arg.Name} = {InitialValue(arg, 12)},\n");
            output.Append("        };\n\n");
        }
        else output.Append("();\n\n");
        output.Append("        var cases = new List<object[]>();\n");
        for (var index = 0; index < patterns.Length; index++)
        {
            var pattern = patterns[index];
            AddReviewNote(pattern, 8);
            var caseVariable = patterns.Length == 1 ? "firstCase" : $"case{index + 1}";
            output.Append($"        var {caseVariable} = baseline with\n        {{\n");
            foreach (var (property, value) in Overrides(pattern))
                output.Append($"            {property} = {value},\n");
            output.Append($"        }};\n        cases.Add(new object[] {{ {caseVariable} }});\n\n");
        }
        return output.Append("        // var additionalCase = baseline with { testCase = \"追加ケース\" };\n")
            .Append("        // cases.Add(new object[] { additionalCase });\n\n        return cases;\n    }\n\n").ToString();
    }
}
