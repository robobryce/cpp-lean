# Coverage

Self-reported by each unit's author; see `coverage/*.json`.

- Units integrated: 146/146
- Subclauses: 3092 full, 26 partial, 0 none, 385 headings with no paragraphs or declarations of their own (of 3503)
- Numbered paragraphs captured: 17164/17214
- Units not integrated: none

| Subclause | Unit | Paragraphs | Status | Gaps |
|---|---|---|---|---|
| intro.scope | intro-01 | 1/1 | full |  |
| intro.refs | intro-01 | 1/1 | full | The editions are recorded as dated/undated bibliographic entries with #guards on the list of ten references; the content of the referenced standards is outside this unit. |
| intro.defs | intro-01 | 2/2 | full | All 68 definitions are modelled as inductive/structural encodings with at least one theorem each; signatures, template heads and the nine signature contexts are modelled over an abstract expression and declaration model rather than the full grammar. |
| intro | intro-01 | 0/0 | full | Clause heading only ([intro.compliance] and [intro.abstract] carry the content). |
| intro.compliance | intro-01 | 0/0 | full | Clause heading with index entries only; conformance of programs and implementations is captured in [intro.compliance.general]. |
| intro.compliance.general | intro-01 | 12/12 | full | Correct execution, limitations and the (1.8) documentation of limits are stated as predicates over the program-facts and reaction model; the library Clauses' partial definitions are modelled per entity, not per Clause. |
| intro.abstract | intro-01 | 8/8 | full | Happens-before is modelled as the order of operations within one execution; the data-race note (undefined behavior on all participating threads) is not formalised. |
| intro.structure | intro-01 | 5/5 | full |  |
| syntax | intro-01 | 2/2 | full |  |
| lex | lex-01 | 0/0 | heading | Subclause [lex] has no numbered paragraphs of its own; its introductory table of contents and the notes on lexical conventions (physical source file/new-line/translation character set terminology) are formalized in CppStd.Lex.Charset/Phases and restated in the helper modules below. |
| lex.separate | lex-01 | 1/1 | full |  |
| lex.phases | lex-01 | 1/1 | full | Phases 1-2 are the existing CppStd.Lex.Phases (phase1, phase2). Phase 3: comment and UCN replacement are computed, tokenization is the [lex.pptoken] scanner. Phase 4: directive execution, macro expansion and recursive #include processing are a parameter (DirectiveExecution.execute); the directive-deletion property is a trivially-true field. Phases 7-8: parsing, instantiation and constant evaluation are parameters (Phase7, Phase8); the token-replacement note and the linkage note are not modelled beyond the structures. |
| lex.char | lex-01 | 0/0 | heading | Subclause heading only: [lex.char] (Characters) has no numbered paragraphs of its own; its content is the nested subclause [lex.charset] (translation character set, basic character set, basic execution character set), which is formalized in CppStd.Lex.Part01.Charset (basicCharsetTable, literalControlTable, EncodingPrefix, ExecutionCharsets, CharsetImpl). |
| lex.charset | lex-01 | 5/5 | full | The execution character set's extended characters and the mapping from the basic character set are parameters of ExecutionCharsets; the Unicode encoding forms are proved to be literal encodings (single unit, distinct, null, consecutive digits). |
| lex.universal.char | lex-01 | 3/3 | full |  |
| lex.comment | lex-01 | 1/1 | full |  |
| lex.pptoken | lex-01 | 8/8 | full | /3 (if the first character is not basic the program is ill-formed) is captured only through PpToken.conformance over conversion failure; the three examples are checks on the tokenizer (R"y", 0xe+foo, x+++++y). Phase-6 conversion of a user-defined literal recognises the suffix but the literal-operator call itself is [lex.ext]. |
| lex.header | lex-01 | 2/2 | full |  |
| lex.ppnumber | lex-01 | 2/2 | full | /1 (every integer and floating literal is lexically a pp-number) is checked on the draft's examples rather than proved for all literals. |
| lex.operators | lex-01 | 1/1 | full |  |
| lex.digraph | lex-01 | 2/2 | full | The note on stringization is not modelled (owned by [cpp.stringize]). |
| lex.token | lex-01 | 1/1 | full |  |
| lex.name | lex-01 | 4/4 | full | /2 (the special meanings depend on context) is a context parameter; the /1 example and the /3 example are checks on the ASCII instance; /4's exemption for identifiers specified by the document is a list parameter. |
| lex.key | lex-01 | 3/3 | full |  |
| lex.literal | lex-01 | 0/0 | heading | [lex.literal] has no numbered paragraphs; its grammar (literal) is covered by LiteralKind in the helper module for [lex.literal.kinds]. |
| lex.literal.kinds | lex-01 | 1/1 | full |  |
| lex.icon | lex-01 | 5/5 | full | The integer-literal grammar and parser are the existing CppStd.Lex.Integer (parseIntegerLiteral, candidateTypes, typeOfIntegerLiteral, lp64); this unit restates the paragraph facts and proves the ill-formedness criterion for size-suffixed literals. |
| lex.ccon | lex-01 | 4/4 | full | /2: the value of a multi-character literal and of a character not encodable in one unit is implementation-defined (CharValueResult.implementationDefined / hasSingleUnitValue); the numeric-escape range rule uses Implementation.representable on the prefix's character type. |
| lex.fcon | lex-01 | 3/3 | full | /1: the choice between adjacent representable values and the formats' representable sets are parameters (FpFormat); the equality of 49.625 and 0xC.68p+2 is proved by decide on the scaled fractions. |
| lex.string | lex-01 | 10/10 | full |  |
| lex.string.uneval | lex-01 | 3/3 | full |  |
| lex.bool | lex-01 | 1/1 | full |  |
| lex.nullptr | lex-01 | 1/1 | full |  |
| lex.ext | lex-01 | 9/9 | full | The declarations found by unqualified lookup for operator ""X ([basic.lookup.unqual]) are a list parameter S, as are their parameter types; overloading and template argument deduction for the (str, len) and class-type template forms are owned by [over.literal]/[temp.arg.nontype] (ConstTemplateParam.class_ accepts every literal). |
| basic | basic-01 | 0/0 | full | Clause heading only; its content is the subclauses below. |
| basic.pre | basic-01 | 10/10 | full | The grammar nonterminals of [basic.pre]/5 are named by `DeclarationForm`; the interpretation of a for-range-declaration and the note that a declaration is not the grammar nonterminal `declaration` are captured as data. The lookup of names denoting types or templates ([basic.pre]/4 note) is a parameter owned by [basic.lookup]. |
| basic.def | basic-01 | 5/5 | full | Reachability of declarations ([module.reach]) is a parameter of `TranslationUnit` with a decidability witness. [basic.def]/3 and /4 are notes/examples captured as data. [basic.def]/5's object type requirement is parameterized by `TypeFacts` (incomplete/abstract/array-of-bound types, const-qualified types), not derived from a declaration model. |
| basic.def.odr | basic-01 | 20/20 | full | Expressions are modelled by a minimal `Expr` grammar sufficient for the set of potential results. Whether a variable is usable in constant expressions, whether an expression is discarded or converted, linkage, language linkage, token sequences of definitions, and the identity of corresponding entities are parameters (Bool facts or Prop oracles) rather than computed. Odr-usability is decided by `odrUsableB` on the scope graph of `Scope.lean`; the lambda's block/contract scopes are recorded as scope fields. Diagnostic requirements of /14, /15 and /19 are stated as functions of the attachment/reachability facts. |
| basic.scope | basic-01 | 0/0 | full | Section heading only. |
| basic.scope.scope | basic-01 | 8/8 | full | Correspondence of declarations (/3, /4) is parameterized by type equivalence, template-parameter equivalence and the denotes function; overload resolution and the matching of partial template specializations are not modelled. The example checks of /4, /6 and /7 are data-level (#guard) checks, not parsed C++. |
| basic.scope.pdecl | basic-01 | 17/17 | full | The locus of each declaration form is an enumerated position relative to the declaring construct (`Locus`); the examples are checked on a positional lookup model (`lookupAt`) rather than on parsed C++. /14 and /16 are notes captured as data. |
| basic.scope.block | basic-01 | 2/2 | full | Potentially conflicting declarations and name independence are the parameters of `BlockParentConflictFree` (from [basic.scope.scope]/5-6). |
| basic.scope.param | basic-01 | 1/1 | full | The extent of a parameter scope is enumerated per owner (`ParamScopeExtent`); the inclusion of the locus of the associated declarator is not computed. |
| basic.scope.lambda | basic-01 | 0/0 | full | The paragraph has no \pnum; its single rule is formalized by `LambdaScope`. |
| basic.scope.namespace | basic-01 | 1/1 | full | The inline namespace set and friend-ness of redeclarations are parameters. |
| basic.scope.class | basic-01 | 1/1 | full | The note's example is a data-level check (`exampleC`). |
| basic.scope.enum | basic-01 | 1/1 | full |  |
| basic.scope.temp | basic-01 | 2/2 | full | The parent rule is stated as `nonTemplateParameterScopeParent` and related to the skipping search `parentSkippingTemplateParameterScopes` only through the theorem `templateParameterScope_onlyParent`. |
| basic.scope.contract | basic-01 | 2/2 | full | Association of a postcondition with a function and the nearest enclosing lambda scope are parameters. |
| basic.lookup | basic-02 | 0/0 | full | Section heading only. The shared program model (declarations, scopes, translation units, class graphs, lookup points) that all lookup subclauses use lives in Model.lean; declarations are an abstract record of facts (kind, linkage attributes, naming information) rather than a parsed syntax tree. |
| basic.lookup.general | basic-02 | 4/4 | full | /1: declarations denoting functions or function templates and the hidden-type rule of /4 are facts of declarations (`Decl.isFunction`, kind) rather than results of overload resolution; name-independent declarations and declarations of (partial specializations of) class templates are modelled by kind. /2: the ordering of declarations (token order, import order, class-scope completions, the module/unit ordering of [module.reach]) is computed by `Program.precedes` over the scope graph; reachability within a translation unit is a parameter of `Program`. /3: the restriction to type-only declarations is computed by `discardHiddenTypes`/`discardAliasWithUnderlying` with type identity as a parameter (no structural CppType equality). The examples are checked as data-level programs. |
| class.member.lookup | basic-02 | 11/11 | full | Lookup sets are merged along the base-class subobject graph (virtual bases shared, dominance, hiding, ambiguity, invalid lookup sets); the examples of /4-/5, /6-/7 and /9 (D/E/F, V/W/B/C/D, A/V, B1/B2 using-declarations) are checked. Ambiguity of a lookup set is decided by subobject identity (`isBaseOf` designating functions), not by a full expression-value identity; the conversion-function-id replacement of /7 (dependent conversion to non-dependent) is modelled on `Name`; /10 and /11 (defaulted/inherited constructors and the note) are captured by the kind of the declarations in the lookup set. |
| basic.lookup.unqual | basic-02 | 6/6 | full | The scope-by-scope search (/1), class-member search with using-declarators (/2), the block-scope hiding rule (/3), the friend-declaration rule (/4) and the conversion-type-id rule (/5) are computed on the scope graph; /6 is a note whose example is a data-level check. The `nominated` namespaces of active using-directives are a fixed point computed with fuel. Declarations are not parsed, so 'name hiding' is by name identity. |
| basic.lookup.argdep | basic-02 | 6/6 | full | /2 (parsing note) is captured in `ArgDepParse.lean`: whether `n(args)` is a function call or a functional-notation type conversion is decided by ordinary lookup (a typedef-name makes `f(a)` a type conversion, so ADL never applies; friend declarations without a matching declaration are invisible to ordinary lookup), and whether `<` after a name begins a template-argument-list follows [temp.names]/4 (`lessIsTemplateArgumentDelimiter`), with a token-level reading function and the note's two examples as checks. Whether a found declaration is the injected-class-name of a class template is a parameter of that predicate (a fact of [class.pre] not in the model). Otherwise: the application condition (/1), associated entities (/3), associated namespaces (/4), the three-translation-unit module example (/5) and the note (/6) are captured; type template arguments and template template arguments of the arguments are parameters of `AdlContext`. |
| basic.lookup.qual | basic-02 | 0/0 | full | Section heading only. |
| basic.lookup.qual.general | basic-02 | 4/4 | full | Qualified lookup (/1), ignored non-type/non-template hidden declarations (/2), the `::` restriction (/3) and the type-only name rule before `~` (/4) are computed; dependence on a template parameter is a parameter of the lookup context. |
| class.qual | basic-02 | 1/1 | full | Lookup in a class context (members, nested names, basing on the injected-class-name or a `class-key` elaborated specifier), the destructor-name rules and the restriction of a name to denote a constructor are functions over the lookup context; whether a name is a typedef-name is a declaration fact. |
| namespace.qual | basic-02 | 4/4 | full | The search of a namespace, its inline namespace set (/1), the nomination by using-directives (/2, proved not to hide across namespaces), the `::` and nested-name-specifier rules (/3) and the alias rule (/4) are computed; the examples are data-level checks. |
| basic.lookup.elab | basic-02 | 3/3 | full | The three outcomes of an elaborated-type-specifier lookup (nothing found, a type introduced, a non-type found) are an enumerated result; 'the name is declared to be a class' in the enclosing scope is a consequence on the program model. |
| basic.lookup.udir | basic-02 | 1/1 | full | Nomination of namespaces by using-directives appearing before the point of lookup (and, during unqualified lookup, those in the enclosing scopes searched) is computed by `usingDirectivesPreceding`/`activeUsingDirectives`; the equivalence of a using-directive with many using-declarations is only stated in the docstring. |
| basic.splice | basic-02 | 3/3 | full | The grammar is checked against `CppStd.Grammar.rules`; the validity conditions (/1: constant-expression designates an entity, no `.` or `->` in a member designation, value-dependent splice-specializations), the `<` disambiguation (/2) and the identity of the designated construct (/3) are predicates with the example's constructs as checks. |
| basic.link | basic-02 | 19/19 | full | Linkage of names (/1-/7) is computed from declaration attributes (`LinkAttrs`: static, const, inline, exported, friend-of, module attachment, prior declarations) with reachability as a parameter; language linkage and the entity-identity of /1 are not modelled beyond `nameLinkage`. /8-/11: correspondence of declarations, type equality after adjustments and template-head equivalence are parameters of `LinkRules`; consistency of declarations is decided on an enumerated `EntityDescription`. /13-/19: naming an entity, exposures and TU-local entities/values are computed with fuel over `EntityFacts` (an oracle of entity facts: kinds, closure types, specializations, subobjects, reflections); whether a declaration's parts are ignored follows /14 exactly, and the /19 example is checked. The 'names an entity' relation for expressions is a record of named entities per declaration part, not a syntactic analysis. |
| basic.memobj | basic-03 | 0/0 | full | Section heading only; the unit index (subclauses, moduleOf) and the [intro.object] examples live in the top-level module. |
| intro.memory | basic-03 | 5/5 | full |  |
| intro.object | basic-03 | 16/16 | full | Executable 'provides storage'/'nested within' are fuel-bounded approximations with one-directional soundness (ProvidesStorageFueled); candidate aliveness is taken at the created object's construction start. |
| basic.align | basic-03 | 9/9 | full |  |
| basic.life | basic-03 | 12/12 | full |  |
| basic.indet | basic-03 | 2/2 | full |  |
| basic.stc | basic-03 | 0/0 | full | Heading only (StorageDuration.names). |
| basic.stc.general | basic-03 | 4/4 | full |  |
| basic.stc.static | basic-03 | 3/3 | full | /2 and /3 are notes; captured as NotEliminatedIfSideEffects and the block-static/static-data-member theorems. |
| basic.stc.thread | basic-03 | 2/2 | full |  |
| basic.stc.auto | basic-03 | 2/2 | full |  |
| basic.stc.dynamic | basic-03 | 0/0 | full | Heading only. |
| basic.stc.dynamic.general | basic-03 | 3/3 | full |  |
| basic.stc.dynamic.allocation | basic-03 | 5/5 | full |  |
| basic.stc.dynamic.deallocation | basic-03 | 5/5 | full |  |
| class.temporary | basic-03 | 12/12 | full |  |
| basic.types | basic-04 | 0/0 | full | Section heading only ([basic.types]/intro has no \pnum); the umbrella module ties the subclause models together into TypeModel. |
| basic.types.general | basic-04 | 10/10 | full |  |
| basic.types.trivial | basic-04 | 4/4 | full |  |
| basic.fundamental | basic-04 | 19/19 | full | The exact text of ISO C 5.3.5.3.2 is not reproduced: IsoCIntegerConstraints records the constraints on signed and unsigned integer types that the C++ layout of a model is proved to satisfy (SignedUnsignedLayout.toIsoCConstraints). Reflection values are an abstract carrier V; std::meta::info library functions ([meta.define.static]) are not modelled. |
| basic.extended.fp | basic-04 | 7/7 | full | Literal suffix support ([lex.fcon]) and macro definition ([cpp.predefined]) are parameters of ExtFPSupport. The ISO/IEC 60559 names are modelled as a table of the five binary interchange formats (isoNamedFormat); other ISO-named formats are not enumerated. |
| basic.compound | basic-04 | 9/9 | full | Objects, evaluations, storage durations, happens-before, reinterpret_cast and subobject structure are parameters (ClassFacts, PointerModel, PointerLifetime); pointer arithmetic itself ([expr.add]) is not modelled. |
| basic.type.qualifier | basic-04 | 6/6 | full | /4 is a note referring to [dcl.fct] and [over.match.funcs]; function type cv-qualifiers are only named (functionTypeCv). |
| conv.rank | basic-04 | 4/4 | full | Sets of values of floating-point types and their ordering are parameters (FloatValueSets, FloatOrder); the usual arithmetic conversions themselves belong to [expr.arith.conv]. |
| basic.exec | basic-05 | 0/0 | full | Umbrella subclause; the [basic.exec] content is in intro.execution. |
| intro.execution | basic-05 | 16/16 | full | Observable checkpoints and the abstract machine are modeled by EventGraph and behaviorClass; the as-if rule of [intro.abstract] is left as a parameter. |
| intro.multithread | basic-05 | 2/2 | full | Threads, interleavings and signal-handler execution are modeled (ThreadedProgram, Interleaving, handlerThreadChoices); forward progress guarantees are in intro.progress. |
| intro.multithread.general | basic-05 | 2/2 | full |  |
| intro.races | basic-05 | 20/20 | full | Memory-model properties are proved for abstract Sequencing/Synchronization parameters (acyclicity, antisymmetry, no data race through a mutex); no concrete hardware-style model is built. |
| intro.progress | basic-05 | 17/17 | full | Forward progress is modeled by Trajectory functions and GuaranteeSemantics; lock-free executions and delegation are structures over a time-indexed model. |
| basic.start | basic-05 | 24/24 | full | Umbrella subclause: no paragraphs of its own; content lives in basic.start.main/.static/.dynamic/.term. |
| basic.start.main | basic-05 | 5/5 | full |  |
| basic.start.static | basic-05 | 3/3 | full |  |
| basic.start.dynamic | basic-05 | 8/8 | full | Deferred initialization is stated as implementation-choice structures (DynamicInitImplementation, DeferredInit, DeferredInlineInit, DeferredThreadInit); the a/b example is captured as an Option-valued predicate. |
| basic.start.term | basic-05 | 8/8 | full |  |
| basic.contract | basic-05 | 0/0 | full | Umbrella subclause: no paragraphs of its own; content lives in basic.contract.general/.control/.eval/.handler. |
| basic.contract.general | basic-05 | 4/4 | full |  |
| basic.contract.control | basic-05 | 2/2 | full |  |
| basic.contract.eval | basic-05 | 19/19 | full | Checkpoints are modeled generically (CheckpointBefore/After) over a Sequencing and happens-before relation; std::terminate/std::abort are modeled by ContractTerminationMethod. |
| basic.contract.handler | basic-05 | 3/3 | full |  |
| expr | expressions-01 | 4/4 | full | Paragraphs 1-4 are covered by the Expr/Operator model, overloading note, built-in operator selection and the arithmetic-expression UB predicate; the ISO/IEC 60559 note is only summarised. |
| expr.pre | expressions-01 | 2/2 | full | The precedence table is represented as an ordered list of levels with a derived `bindsTighter` relation; the grammar itself lives in [expr.compound] (unit expressions-02). |
| expr.prop | expressions-01 | 0/0 | heading | Section heading only: its content is the nested [basic.lval] subclause, which is recorded separately. |
| basic.lval | expressions-01 | 11/11 | full | Paragraphs 1-11 are covered (categories, xvalue rule, prvalue temporary materialization, glvalue/prvalue result rules, modifiable lvalue, union default member, aliasing). The type-accessibility test of [basic.lval]/11 and the 'denotes U' condition of [basic.lval]/12 are taken as hypotheses/Bools rather than derived from an object model; the function-call rvalue rules of paragraph 6 are stated through `Expr.result` only for the atom/operator model. |
| expr.type | expressions-01 | 3/3 | full | The composite pointer type (paragraph 3) is implemented for all bullets; class relationships are a `Hierarchy` parameter, pointer-to-member-of-function bullets use the same reference-relatedness predicate, and the nullptr/void cases are decided structurally. |
| expr.context | expressions-01 | 2/2 | full | Both paragraphs are covered; the list of forms for volatile discarded-value expressions is a syntactic predicate on the `Expr` model and the `std::terminate` note is not modelled. |
| conv | expressions-01 | 0/0 | full | Section heading only ([conv] has no \pnum of its own); its content is the subclauses [conv.general] through [conv.bool], recorded separately. The standard conversion sequence structure that the heading introduces is listed here. |
| conv.general | expressions-01 | 8/8 | full | All 8 paragraphs covered at the level of the unit's expression/type model: the well-formedness of `T t = E;` / `bool t(E);` is a parameter (copy-initialization belongs to [dcl.init], unit declarations-04). |
| conv.lval | expressions-01 | 4/4 | full | Paragraphs 1-4 covered; odr-use and 'potentially evaluated' are Booleans, the object model (bits validity, contained value) is abstract, and the reinterpret_cast-through-uintptr_t case for invalid volatile pointer values is a predicate `lvalueToRvaluePointerResult`. |
| conv.array | expressions-01 | 1/1 | full | Covered; 'similar to the type of E' of the result object is a Bool parameter. |
| conv.func | expressions-01 | 1/1 | full | Covered; function types carry no cv-qualifier/noexcept distinction in the conversion itself. |
| conv.rval | expressions-01 | 1/1 | full | Covered; completeness is a parameter and the destructor requirement is a note only. |
| conv.qual | expressions-01 | 5/5 | full | Paragraphs 1-5 fully covered with the cv decomposition machinery (similarity, qualification-combined type, qualification conversion relation and its `isCanonical` proof obligations); the example guards are evaluated with `#guard`. |
| conv.prom | expressions-01 | 8/8 | full | Paragraphs 1-8 covered: ranks are an `IntRanks` parameter, enumeration promotions use an `EnumInfo` parameter (values, fixed underlying type, extended types), bit-fields a `ConvertedBitField` structure. |
| conv.fpprom | expressions-01 | 2/2 | full | Covered (float to double, value unchanged); floating values are modelled as exact rationals in this unit. |
| conv.integral | expressions-01 | 4/4 | full | Paragraphs 1-4 covered by `convertIntegral` (existence, congruence mod 2^N, uniqueness) with the promotion exclusion. |
| conv.double | expressions-01 | 3/3 | full | Paragraphs 1-3 covered; exactness, range and adjacency of the floating-point destination are parameters (no IEEE-754 value model in Core). |
| conv.fpint | expressions-01 | 2/2 | full | Paragraphs 1-2 covered; truncation uses `Rat.floor` on the rational value model, representability of the destination is the implementation's `representable`. |
| conv.ptr | expressions-01 | 3/3 | full | Paragraphs 1-3 covered; class hierarchy, accessibility, ambiguity and virtual-base conditions are a `Hierarchy` parameter, and the 'points to a similar live object' condition is a Bool. |
| conv.mem | expressions-01 | 2/2 | full | Paragraphs 1-2 covered with the same hierarchy parameter; 'contains the original member' is the hierarchy's `containsMember`. |
| conv.fctptr | expressions-01 | 1/1 | full | Covered for both pointer to function and pointer to member of function type; the two ill-formed examples are captured by a guard (`functionPointerConversion` is `none`). |
| conv.bool | expressions-01 | 1/1 | full | Covered. |
| expr.arith.conv | expressions-01 | 1/1 | full | Covered: lvalue-to-rvalue applied first, scoped/unscoped enumeration ill-formedness cases, floating-point rank/subrank rules and integral promotion/rank rules for the common type, with integral ranks, floating-point ranks and enumeration info as parameters. |
| expr.prim | expressions-02 | 0/0 | heading | Section heading only: no numbered paragraphs of its own; its content is the subclauses below. Shared vocabulary for the unit (reference/pointer builders, ExprInfo, type adjustment, decltype rules, scopes) lives in CppStd/Expressions/Part02/Basic.lean. |
| expr.prim.grammar | expressions-02 | 0/0 | full | The grammar block is the primary-expression rule (rule_expressions_0); its alternatives are covered by the PrimaryExpr AST with a CoversRule proof. Terminals and nonterminals owned by other units (literal, this, lambda-expression, requires-expression, ...) are opaque symbols. |
| expr.prim.literal | expressions-02 | 1/1 | full |  |
| expr.prim.this | expressions-02 | 6/6 | full |  |
| expr.prim.paren | expressions-02 | 1/1 | full |  |
| expr.prim.id | expressions-02 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| expr.prim.id.general | expressions-02 | 6/6 | full |  |
| expr.prim.id.unqual | expressions-02 | 15/15 | full |  |
| expr.prim.id.qual | expressions-02 | 9/9 | full |  |
| expr.prim.pack.index | expressions-02 | 4/4 | full |  |
| expr.prim.id.dtor | expressions-02 | 3/3 | full |  |
| expr.prim.lambda | expressions-02 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| expr.prim.lambda.general | expressions-02 | 6/6 | full |  |
| expr.prim.lambda.closure | expressions-02 | 19/19 | full |  |
| expr.prim.lambda.capture | expressions-02 | 18/18 | full |  |
| expr.prim.fold | expressions-02 | 4/4 | full |  |
| expr.prim.req | expressions-02 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| expr.prim.req.general | expressions-02 | 5/5 | full | Substitution of template arguments and semantic-constraint checking are parameters (RequirementOutcome per requirement); evaluation order (lexical, short-circuit) and the resulting value are computed. |
| expr.prim.req.simple | expressions-02 | 2/2 | full |  |
| expr.prim.req.type | expressions-02 | 2/2 | full |  |
| expr.prim.req.compound | expressions-02 | 2/2 | full | Substitution validity, the noexcept constant-expression value, potentially-throwing status and constraint satisfaction are Boolean parameters; the order of checks and the overall result are computed. |
| expr.prim.req.nested | expressions-02 | 1/1 | full |  |
| expr.prim.splice | expressions-02 | 4/4 | full |  |
| expr.compound | expressions-02 | 0/0 | full | Section heading only: no numbered paragraphs in range; the subclause list of [expr.compound] and the coverage of every [expr.prim] grammar rule are recorded in Compound.lean. |
| expr.post | expressions-03 | 0/0 | heading | Section heading only ([expr.post] has no numbered paragraphs); the postfix-expression grammar is formalized under expr.post.general. |
| expr.post.general | expressions-03 | 1/1 | full | The grammar of postfix-expression (12 alternatives) and expression-list is checked against CppStd.Grammar.rules; the nonterminals defined by the following subclauses are formalized in their own modules. |
| expr.sub | expressions-03 | 3/3 | full | The comma operator sequencing of E1[E2] and the built-in subscript rules (/2, /3) are captured; the overloaded-operator rewriting of /1 and the dynamic-type rule for polymorphic class operands (/2) are parameters of the environment rather than computed. |
| expr.call | expressions-03 | 15/15 | full | /3 (no implicit function declaration; the call is ill-formed when lookup finds nothing) is captured by lookupStatus/call_declares_nothing with the lookup outcome as a parameter. Overload resolution (/1) is modelled as an abstract best-viable-function selection (OverloadResolution, resolveOverload); the implicit object argument initialization (/13) and the [dcl.init.ref] binding of reference parameters (/9) are computed from the class graph (initImplicitObject, ImplicitObjectInit). |
| expr.type.conv | expressions-03 | 1/1 | full | The placeholder-for-a-deduced-class-type replacement of /1 is modelled by a deduceAuto function for the example only; overload resolution in the example is modelled by a selection function on value categories. |
| expr.ref | expressions-03 | 10/10 | full | Overloaded operator-> and pack-index-expressions remain parameters: /1 is captured by arrowToDot (the built-in -> requires a prvalue of pointer type and is rewritten to (*(E1)).E2), /3 by checkPseudoDtor (pseudo-destructors on scalar objects) and pseudoDtorCall, /7 by MemberAccess.resultIsBitField and /8 (reference members, mutable members) by MemberAccess.resultType'. |
| expr.post.incr | expressions-03 | 1/1 | full | The deprecation of volatile-qualified operands ([depr.volatile.type]) is not separately formalized. |
| expr.dynamic.cast | expressions-03 | 10/10 | full | The '>' token note in /1 is captured by the shared token scanner of AngleTokens (scanTypeId/parseCastTokens), and the [class.cdtor] note by DynFacts.effective (casts during construction or destruction treat the object under construction as the most derived object). /8 (lifetime undefined behavior) remains a DynOutcome alternative rather than being derived from an object model. |
| expr.typeid | expressions-03 | 9/9 | full | The note in /1 on the type_info object's lifetime and the unspecified destructor call at the end of the program is captured by Lifetime/typeInfoLifetime/ProgramEnd; the [class.cdtor] note under /10 by typeidResultDuring. Whether std::type_info is declared and the type_info objects themselves remain environment facts. |
| expr.static.cast | expressions-03 | 12/12 | full | The bit-field case of /3 is captured by rvalueRefCastOperand/checkRvalueRefCast, the notes of /5 (inaccessible or ambiguous base; array of unknown bound becomes U[1]) by directInitToBaseCheck and staticCastDirectInitType. /5 (implicit conversion sequences, viable functions, aggregate first element) remains an environment predicate hasImplicitConv covering class-to-class and floating/integral conversions only. |
| expr.reinterpret.cast | expressions-03 | 11/11 | full | The implementation-defined pointer<->integer mappings (/3, /4) are modelled by PtrIntMap with the injectivity and round-trip requirements as fields/theorems, alignment and the round trips of /6 (object pointers) and /7 (function pointers) by alignOf/castObjectPtr/FnObjPtrMap. They are not derived from a byte-level memory model, and /10 (glvalue cast to reference) is captured as a kind only. |
| expr.const.cast | expressions-03 | 8/8 | full | /5's write rule is captured by constCastWrite (undefined only when the cast casts away constness and the object was originally const) and /8's note by constCastPointerOk_fnDest/constCastPointerOk_fnOperand/constCastPointerOk_memberFn and checkConstCast_toFnPtr. Whether the original object is const remains a parameter of the behavior. |
| expr.unary | expressions-04 | 0/0 | heading | Section heading only: no numbered paragraphs of its own; its content is the subclauses below. |
| expr.unary.general | expressions-04 | 1/1 | full |  |
| expr.unary.op | expressions-04 | 10/10 | full |  |
| expr.pre.incr | expressions-04 | 1/1 | full |  |
| expr.await | expressions-04 | 6/6 | full |  |
| expr.sizeof | expressions-04 | 5/5 | full |  |
| expr.alignof | expressions-04 | 3/3 | full |  |
| expr.unary.noexcept | expressions-04 | 2/2 | full |  |
| expr.new | expressions-04 | 31/31 | full | Placeholder-type deduction (/2) and per-call overload resolution (/19, /29) are parameters (deduce, sameParams), not computed. |
| expr.delete | expressions-04 | 10/10 | full |  |
| expr.reflect | expressions-04 | 7/7 | full |  |
| expr.cast | expressions-04 | 5/5 | full |  |
| expr.mptr.oper | expressions-04 | 6/6 | full |  |
| expr.mul | expressions-04 | 4/4 | full |  |
| expr.add | expressions-04 | 6/6 | full |  |
| expr.shift | expressions-04 | 4/4 | full |  |
| expr.spaceship | expressions-04 | 8/8 | full |  |
| expr.rel | expressions-04 | 6/6 | full |  |
| expr.eq | expressions-05 | 9/9 | full | Pointer (and pointer-to-member) equality is decided by an AddressWorld parameter (address identity plus a 'confused' relation) rather than an actual storage object model; the usual arithmetic conversions and overload resolution for == and != are ConvParams parameters owned by [expr.arith.conv]/[over.match.oper]. Notes and the /5 NaN discussion are captured only through FPVal.eq and the operand-level theorems. |
| expr.bit.and | expressions-05 | 1/1 | full | Operands are modelled as base-2 bit lists of a width parameter (I.width), with signedness handled by repSigned; the usual arithmetic conversions and overload resolution are ConvParams parameters. The reminder that & is not address-of is not modelled. |
| expr.xor | expressions-05 | 1/1 | full | Same bit-list model as [expr.bit.and]; ^ is established as commutative, associative, with identity 0 and expansion in terms of &, / and ~. |
| expr.or | expressions-05 | 1/1 | full | Same bit-list model as [expr.bit.and]; / is established as commutative, associative, idempotent, distributive over & and with De Morgan laws. |
| expr.log.and | expressions-05 | 2/2 | full | Contextual conversion to bool is a ConvParams parameter; short-circuit evaluation and the sequencing of E1 before E2 are modelled with the Eval monad trace. |
| expr.log.or | expressions-05 | 2/2 | full | Contextual conversion to bool is a ConvParams parameter; short-circuit and sequencing as for &&. |
| expr.cond | expressions-05 | 7/7 | full | Overload resolution for the conditional operator and implicit conversion sequences (including composite pointer type) are parameters (ConvParams) owned by [over.match.oper]/[conv.ptr]; value categories, the composite-type/lvalue rules (/4-/6) and the void/throw cases (/2-/3) are captured by condClassify/condOutcome/condWellFormedRequirement. |
| expr.yield | expressions-05 | 1/1 | full | The co_await semantics ([expr.await]) and coroutine frame mechanics are abstracted by yieldDesugar; the restriction to suspension contexts is modelled over an ExprContext parameter. |
| expr.throw | expressions-05 | 3/3 | full | Exception object copy-initialization, storage and the matching/handling machinery ([except.handle], [except.throw]) are abstracted by ThrowState; std::terminate on rethrow without a handled exception is modelled by rethrowStep. |
| expr.assign | expressions-05 | 8/8 | full | The object model (modifiable lvalue, overlapping objects, bit-field storage) is abstracted by TypedExpr/assignTarget/bitfieldStoreBehavior/overlapBehavior parameters rather than a real storage model; compound assignment for class types uses the overloaded operator via ConvParams overloadBinary. The notes on volatile and deprecated assignments are captured only as behavior classifications. |
| expr.comma | expressions-05 | 2/2 | full | The deleted-comma restriction is modelled over a CommaContext parameter; the recommendation about comma in subscript expressions is not normative and not modelled. |
| expr.const | expressions-05 | 0/0 | full | Section heading only: no numbered paragraphs of its own; its content is the subclauses below. |
| expr.const.general | expressions-05 | 2/2 | full | The recommended floating-point consistency is captured only as a FPConsistency property plus the unspecified behavior class; no evaluation model for floating-point is computed. |
| expr.const.core | expressions-05 | 9/9 | full | The evaluation of E is summarized as a list of CoreEvent steps with the deciding facts attached, not computed from an expression AST; the CKR predicate needs TypeFacts (class membership/bases) as a parameter. The /5 code examples are captured as lists of steps, not as evaluated programs. |
| expr.const.const | expressions-05 | 9/9 | full | Values are classified by ValueKind rather than computed; integral/converted/contextually-converted constant expressions take the conversion sequence as a list of AllowedConv parameters owned by [conv]; the example in /5 (g() being a consteval-only value) is captured by isImmediateConstantExpr, not by evaluating g. |
| expr.const.init | expressions-05 | 9/9 | full | Constituent values/references, scopes and constexpr-representability are modelled over Object/ObjectFacts/NonBlockScope parameters; reachability, TU-locality and const-default-constructibility are Boolean parameters owned by [module.reach]/[basic.link]/[dcl.init.general]. |
| expr.const.imm | expressions-05 | 5/5 | full | Immediate-escalating expressions are identified through Boolean facts about the expression tree (potentiallyEvaluated, subexprOfImmediateInvocation, isImmediateConstantExpr) rather than computed from a C++ AST; the /5 template examples are encoded as FunctionFacts records. |
| expr.const.reflect | expressions-05 | 5/5 | full | Scopes are identified by numbers with explicit 'encloses' lists; the synthesized point is computed as the successor of the last non-synthesized point of the translation unit, and the evaluation context is a list of points computed from parameters, not from a real instantiation context. |
| expr.const.defns | expressions-05 | 3/3 | full | Manifestly/potentially constant-evaluated are inductive predicates over a fixed set of cases rather than being computed from an expression tree; constant destruction takes the class-type facts as Boolean parameters. |
| stmt | statements-01 | 0/0 | full | Introductory section without numbered paragraphs; grammar is in CppStd.Grammar. |
| stmt.pre | statements-01 | 8/8 | full | The grammar productions themselves live in CppStd.Grammar; the statement-sequence execution is the relation StepsSeq rather than per-production equations, and attributes on declarations are only recorded, not constrained. |
| stmt.label | statements-01 | 4/4 | full |  |
| stmt.expr | statements-01 | 1/1 | full |  |
| stmt.block | statements-01 | 2/2 | full |  |
| stmt.select | statements-01 | 0/0 | heading | Introductory subclause without numbered paragraphs. |
| stmt.select.general | statements-01 | 2/2 | full |  |
| stmt.if | statements-01 | 6/6 | full | The equivalence of `if consteval` with its desugared form is a function, not a theorem (plain Steps has no induction principle); goto-entry lemmas cover the labelled substatements, not lambda bodies. |
| stmt.switch | statements-01 | 7/7 | full | The promoted/adjusted condition type is abstracted into SwitchTyping; caseMatches_of_adjusted needs a consistency hypothesis between valuesEqual on adjusted and raw values. [stmt.switch]/7's equivalence is stated via Steps.switchInit_iff only for the `brk none` interception form. |
| stmt.iter | statements-01 | 0/0 | heading | Introductory subclause without numbered paragraphs. |
| stmt.iter.general | statements-01 | 3/3 | full | The replacement of a trivial infinite loop by std::this_thread::yield is modelled as an implementation flag, not as a theorem about Steps. |
| stmt.while | statements-01 | 2/2 | full |  |
| stmt.do | statements-01 | 2/2 | full |  |
| stmt.for | statements-01 | 2/2 | full | The equivalence of the for statement with its while-form is stated by the desugaring function only, not proven. |
| stmt.ranged | statements-01 | 1/1 | full | The deduction of the range's type and begin/end (array, member, free forms) is captured by RangeFacts only, without typing rules; the equivalence with rangedForLoop is not proven. |
| stmt.expand | statements-01 | 8/8 | full | The equivalence of [stmt.expand]/5 is a desugaring function with shape lemmas (length, zero/succ destructuring); it is not proved equal to Steps.expansion since plain Steps has no induction principle (would need fuel). Examples of ¶6–8 are illustrative on Unit. |
| stmt.jump | statements-01 | 0/0 | heading | Introductory subclause without numbered paragraphs. |
| stmt.jump.general | statements-01 | 2/2 | full |  |
| stmt.break | statements-01 | 1/1 | full |  |
| stmt.cont | statements-01 | 1/1 | full |  |
| stmt.return | statements-01 | 6/6 | full | Flowing off the end is modelled per FunctionKind; `main` is treated as defined (return 0) per [basic.start.main]. The sequencing of ¶5 is an abstract strict order, not integrated into Steps. The invented std::is_convertible function exception is documented, not modelled. |
| stmt.return.coroutine | statements-01 | 3/3 | full | Only the flow-off-end rule is theorem-level; the return_value/return_void overload resolution itself is abstracted into CoroutineReturnKind. |
| stmt.goto | statements-01 | 1/1 | full |  |
| stmt.contract.assert | statements-01 | 3/3 | full |  |
| stmt.dcl | statements-01 | 4/4 | full | Destroy/construct bookkeeping is a per-state record; the destroy-iff-constructed theorem is relative to DestroyOps. [stmt.dcl]/2 transfer rules are predicates over DeclarationFacts, not theorems about Steps. |
| stmt.ambig | statements-01 | 4/4 | full | Disambiguation facts are abstract predicates on E; no parser is modelled. |
| dcl | declarations-01 | 0/0 | full |  |
| dcl.pre | declarations-01 | 17/17 | full | Grammar is only asserted as data (rule_declarations_N.alts); no parser. Name lookup / scope resolution is abstract (DeclKind, DeclContext); the well-formedness of a declarator-id against a scope is a predicate, not a model of [basic.lookup]. The static_assert message is a string-valued model; constant-expression evaluation is not modelled. Function-definition bodies, default arguments and the (dcl.pre/11) 'function shall not return arrays or functions' rule are predicates over a declarator's typeOf. |
| dcl.spec | declarations-01 | 0/0 | full |  |
| dcl.spec.general | declarations-01 | 4/4 | full | The attribute grammar ([dcl.attr.grammar]) and semantics ([dcl.attr]) are outside this unit; attributes are an opaque AttrSeq. |
| dcl.stc | declarations-01 | 9/9 | full | Linkage combination is a fold over an explicit list of declarations with a CombineResult; the [basic.link] notion of 'declaration reachable' is not modelled. The (dcl.stc/5) rule about a static member of a class in an unnamed namespace/anonymous union is a predicate over DeclSubject. 'Object' vs 'reference' storage duration is a predicate. |
| dcl.fct.spec | declarations-01 | 4/4 | full | The constant-expression of an explicit-specifier is given as an integer value; contextual conversion to bool and narrowing are predicates over that value rather than a model of [conv.bool]/[dcl.init.list]. |
| dcl.typedef | declarations-01 | 5/5 | full | Type environment is String -> Option QualType; the (dcl.typedef/2) statement that an alias-declaration has the same semantics as a typedef is proved only as equality of the declared name/type pair (typedefDeclares), not as an equivalence of the whole program. 'Deducible template' of (dcl.typedef/3) is a predicate. The unnamed-class eligibility of (dcl.typedef/5) is modelled on a right-nested MemberSeq (no general mutual recursion). |
| dcl.friend | declarations-01 | 1/1 | full | The effect of a friend declaration on access control is in [class.friend], outside this unit. |
| dcl.constexpr | declarations-01 | 6/6 | full | Constant evaluation itself (what makes a function or initializer a constant expression) is not modelled: constexpr-suitable is just 'not a coroutine', constant-initializability and constant destruction are boolean facts. The (dcl.constexpr/4) equivalence of constexpr and non-constexpr invocations is stated with the result function as a parameter. The (dcl.constexpr/5) 'no effect on the type' theorem compares the associated type with and without a constexpr specifier only (consteval and inline are handled by the same filter). |
| dcl.constinit | declarations-01 | 3/3 | full | Static initialization ([basic.start.static]) is not modelled; 'dynamic initialization' is a constructor of an enumeration. |
| dcl.inline | declarations-01 | 5/5 | full | Reachability ([module.reach]) is a boolean fact per definition domain; addressCount is 1/0 by definition rather than a model of storage. |
| dcl.type | declarations-01 | 0/0 | full |  |
| dcl.type.general | declarations-01 | 4/4 | full | The combination rule is a pairwise predicate over an abstract SimpleSpec (keywords or 'other'); the equivalence with the [dcl.type.simple] table is not proved. Attributes appertain to the type denoted by the preceding specifiers as a list-prefix relation. |
| dcl.type.cv | declarations-01 | 6/6 | full | Modifying a const object is classified per (access path const, object const, mutable member) into erroneous/undefined/defined; the example's expressions are reduced to those facts. Implementation-definedness of volatile access is stated as BehaviorClass.implementationDefined. |
| dcl.type.simple | declarations-01 | 4/4 | full | Component names of a computed-type-specifier are empty (their grammar is owned by other subclauses). Table rows for template-name and simple-template-id point to [dcl.type.class.deduct]/[temp.names]; they are covered only via denotes. |
| dcl.type.pack.index | declarations-01 | 4/4 | full | 'Denotes a pack' and the converted constant expression of type std::size_t are predicates; the index is a natural number. |
| dcl.type.elab | declarations-01 | 7/7 | full | Name lookup is an abstract LookupResult; 'target scope' is a constant. The (dcl.type.elab/4) rule about using-directives is a predicate on containment. |
| dcl.type.decltype | declarations-01 | 2/2 | full | Expressions are described by an ExprDesc (kind, value category, type); the example's decltype(...) results are checked on those descriptions. Overload resolution for the (dcl.type.decltype/2) example is reduced to whether the prvalue operand is an immediate invocation. |
| dcl.spec.auto | declarations-01 | 0/0 | full |  |
| dcl.spec.auto.general | declarations-01 | 19/19 | full | Deduction is from a list of already-typed return statements / initializers; the template argument deduction that computes those types is not modelled (it belongs to [temp.deduct]). The (dcl.spec.auto.general/13) rule is a predicate on 'deduced already'; (dcl.spec.auto.general/16) compares placeholders only, not the deduced types of redeclarations. |
| dcl.type.auto.deduct | declarations-01 | 5/5 | full | The (dcl.type.auto.deduct/3) invented function template and its deduction are given as a parameter type string and a predicate on list-initializer element types; the const-auto& example is computed on a cv-qualified referent, not through a general P/U substitution. Type-constraint satisfaction is a predicate. |
| dcl.type.class.deduct | declarations-01 | 3/3 | full | Class template argument deduction ([over.match.class.deduct]) is a function from selected constructor/arguments to the deduced template argument; the container example is decided on argument descriptions, not by overload resolution. |
| dcl.type.splice | declarations-01 | 3/3 | full | Reflection splicing ([expr.splice], [meta]) is outside this unit; what a splice designates is an abstract SpliceDesignee. |
| dcl.decl | declarations-02 | 0/0 | full | Only a heading and a note in range; the shared declarator syntax (Syntax.lean) and the abstract declarator (Name.lean) carry its content. No parser: declarators are an AST, not derived from tokens. |
| dcl.decl.general | declarations-02 | 7/7 | full | Grammar is asserted against the generated rule_declarations_34..45 data in CppStd.Grammar; scope/lookup is an abstract Scope record. Contract-attribute and requires-clause placement rules are predicates over the declarator shape. |
| dcl.name | declarations-02 | 2/2 | full | Valid pure-type-ids are a predicate over a typedef environment; no parsing of type-names. |
| dcl.ambig.res | declarations-02 | 3/3 | full | Disambiguation is a resolution function over an abstract syntax summary, not a parser; the sizeof/alignof/new/cast nofun-type-id rule is encoded in TypeIdContext. |
| dcl.meaning | declarations-02 | 0/0 | full | Heading only; the one-sentence statement that a declarator names an entity is recorded in Declarator.namesEntity. |
| dcl.meaning.general | declarations-02 | 8/8 | full | Name lookup is modelled by a FoundDecl list with an abstract scope graph; the requirement that exactly one function is selected is a Bool predicate over that list. |
| dcl.ptr | declarations-02 | 3/3 | full | The /2 example is checked through a type-level model of assignment (modifiable lvalue + qualification conversion); the initializers `&ci`, `&i` are modelled as pointer types rather than evaluated expressions. pointerLevels/ultimateType use a fuel of 8 pointer levels. |
| dcl.ref | declarations-02 | 8/8 | full | The /3 example uses a list-of-int store with scaled values; h(link*& p) is abstracted to its effect on the caller's pointer. The /6 undefined-behaviour cases are a BehaviourClass-valued function over BindingFacts, not a proof about an operational semantics. |
| dcl.mptr | declarations-02 | 5/5 | full | The obj.*pmi / (obj.*pmf)(7) uses are checked only as facts about the designated member's type. |
| dcl.array | declarations-02 | 11/11 | full | The bound expression is a record (converted, size_t, value) rather than an evaluated constant expression. Reachability and host scope for /8 are Booleans. |
| dcl.fct | declarations-02 | 27/27 | full | Paragraph numbering follows the draft. New in this pass: a deprecation diagnostic model (FctDeprecation.lean: Deprecation, deprecationsOf, TranslationReport; the Bool flags of /3, /4 and /16 are proved equivalent to membership in the reported deprecations, and Annex D examples are checks); the std::void_t example of /3 as a dependent-type model (TemplateParameterClause, interpretedAsEmptyAtDefinition, specialization_wf); the /14 overloading note as overload sets over declarations (FctOverload.lean: declarationsOf, distinctFunctions, overloadsOf, relationOf, checked on the declarations of the /5 example); the /21 and /22 notes as equivalence of the three declarations of fpif and of the two decltype operands of add (Declarator.operatorCount, NoteExpr). Not captured: no parser (declarators are an AST, not derived from tokens); binary + result types, template instantiation and overload resolution are parameters or abstract (viableOverloads counts parameters only); the expressions of /22 are a five-form fragment, not the full expression grammar. |
| dcl.fct.default | declarations-02 | 13/13 | full | Paragraph numbers below are the draft's (FctDefault.lean's section headings number the example of /5 and the notes separately, so they run one ahead from /5 on). New in this pass (FctDefaultCtx.lean): default arguments carry an optional expression (InitializerClause.value, InitExpr) with evaluation to values, so the /2 example is checked on the expressions 3, 4 rather than numeric stand-ins (fillDefaultExprs, fillDefaultExprs_take, fillDefaultExprs_length); name lookup at the point of appearance is a scope chain with declaration points (ScopeGraph, ScopeGraph.lookup, lookup_spec), checked on the /5 example at definition point and call point; the /6 complete-class context is a visibility rule over member declaration order with access checking ([class.access]/1: Class.memberVisibleAt, memberAccessible and their theorems), replacing the trivial isCompleteClassContext/accessChecked flags, which are kept; /12's notes on default arguments of an overload set (defaultsAvailableFor, overloadCall_wf) and /13 on virtual calls (VirtualCall.wf) were previously unaddressed. Not captured: expressions are a three-form fragment (literal, id, call) evaluated over integer stores; access checking models [class.access]/1 only (no friend classes by declaration, no protected-through-object rules); reachability and host scopes are abstract indices. |
| dcl.contract | declarations-03 | 0/0 | heading | Heading only ([dcl.contract] has no numbered paragraphs); the grammar of function-contract-specifier-seq is modelled by ContractSpec/ContractSeq. |
| dcl.contract.func | declarations-03 | 9/9 | full | Predicates are modelled in a small integer expression language (PredExpr) with positional parameters, so 'the same after renaming' ([dcl.contract.func]/5) is equality of predicates; attribute contents and the exact token-sequence comparison are not modelled beyond that. Contract assertion evaluation on entry/exit is a predicate on parameter, result and global values ([dcl.contract.func]/1–2). |
| dcl.contract.res | declarations-03 | 2/2 | full | The lifetime of the object returned and the 'temporary materialization' remark in the note are not modelled. |
| dcl.init | declarations-03 | 0/0 | full | Heading only; the listed declarations are the shared type/expression/initializer syntax and class table used by every [dcl.init] subclause. Type, expression and initializer syntax (CppType/QualType equality, Expr, InitClause, BracedInitList, Initializer, InitType, ClassTable) is shared infrastructure for all [dcl.init] subclauses; overload resolution ([over.match]), conversion sequences ([conv]) and constant evaluation ([expr.const]) are parameters (Conversions, Implementation, FloatFacts) rather than computed from a C++ AST. |
| dcl.init.general | declarations-03 | 22/22 | full | Type, expression and initializer syntax (CppType/QualType equality, Expr, InitClause, BracedInitList, Initializer, InitType, ClassTable) is shared infrastructure for all [dcl.init] subclauses; overload resolution ([over.match]), conversion sequences ([conv]) and constant evaluation ([expr.const]) are parameters (Conversions, Implementation, FloatFacts) rather than computed from a C++ AST. |
| dcl.init.aggr | declarations-03 | 22/22 | full | Element initialization of aggregates is computed for finite aggregates with known element lists; brace elision, designated initializers, unions and anonymous unions are covered. The [dcl.init.aggr]/3 'class with private virtual base' case is captured only through the aggregate predicate; Type, expression and initializer syntax (CppType/QualType equality, Expr, InitClause, BracedInitList, Initializer, InitType, ClassTable) is shared infrastructure for all [dcl.init] subclauses; overload resolution ([over.match]), conversion sequences ([conv]) and constant evaluation ([expr.const]) are parameters (Conversions, Implementation, FloatFacts) rather than computed from a C++ AST. |
| dcl.init.string | declarations-03 | 3/3 | full | Character encoding of the execution character set is an Implementation parameter; the integral conversion to the element type is computed modulo 2^width. |
| dcl.init.ref | declarations-03 | 6/6 | full | Similarity ([conv.qual]) and class derivation are parameters (Hierarchy, bounded recursion); the standard conversion sequence and conversion-function results of an expression are Booleans/functions supplied to refBinding, not computed from a C++ expression. |
| dcl.init.list | declarations-03 | 7/7 | full | Overload resolution among viable constructors ([over.match.list], [over.match.ctor]) selects the first viable constructor in table order; narrowing ([dcl.init.list]/7) is computed from implementation widths and floating-point facts (FloatFacts) with the standard's 'representable' notion for constants. |
| dcl.fct.def | declarations-04 | 0/0 | full | Section heading with the function-definition grammar but no numbered paragraphs; the grammar (function-definition, function-body, deleted-function-body) and its soundness/completeness with respect to Derives/DerivesSeq live in CppStd.Declarations.Part04.FunctionDef.General; defaulted-function-body tokens in CppStd.Declarations.Part04.FunctionDef.Default. |
| dcl.fct.def.general | declarations-04 | 8/8 | full |  |
| dcl.fct.def.default | declarations-04 | 6/6 | full | The tables of [dcl.fct.def.default]/3 (allowed differences for each special member kind) are modelled as SpecialMemberShape/AllowedDiff comparisons rather than as literal table data. |
| dcl.fct.def.delete | declarations-04 | 4/4 | full |  |
| dcl.fct.def.coroutine | declarations-04 | 15/15 | full | The replacement body, promise interactions, parameter copies, allocation/deallocation selection and sequencing are modelled as an abstract state machine and selection functions; the examples' programs are reduced to #guard checks of the model, and overload resolution ([over.match]) is a first approximation (Pre.resolveOverloaded). |
| dcl.fct.def.replace | declarations-04 | 1/1 | full | The list of replaceable functions ([replacement.functions]) is summarized by ReplaceableFunction, not enumerated exhaustively. |
| dcl.struct.bind | declarations-04 | 8/8 | full | The rules for U_i and T_i are modelled through QualType; the decision-variable conversion ([stmt.pre]) is only named. |
| enum | declarations-04 | 0/0 | full | Section heading only ([enum] has no numbered paragraphs or grammar); its content is the [dcl.enum] and [enum.udecl] material. |
| dcl.enum | declarations-04 | 12/12 | full | The underlying type with unfixed underlying type is left implementation-defined (underlyingTypeBehavior); representability uses a model width table (fundamentalWidth) rather than CppStd.Implementation; the example programs are reduced to value computations. |
| enum.udecl | declarations-04 | 4/4 | full | Type-only lookup and splice designation are abstracted into EnumTarget rather than computed from a program. |
| basic.namespace | declarations-04 | 0/0 | full | Section heading only; the namespace entity and tree are modelled in Pre (Namespace, Program) and in Namespace.General. |
| basic.namespace.general | declarations-04 | 3/3 | full |  |
| namespace.def | declarations-04 | 0/0 | full | Grammar only; the three namespace-definition forms are the constructors of NamespaceDefinition. |
| namespace.def.general | declarations-04 | 8/8 | full | The inline namespace set is computed by a fuel-limited closure (inlineSet) over the program snapshot. |
| namespace.unnamed | declarations-04 | 1/1 | full |  |
| namespace.alias | declarations-04 | 4/4 | full | Lookup of the qualified-namespace-specifier is abstracted (only namespace names considered is stated, not computed). |
| namespace.udir | declarations-04 | 8/8 | full |  |
| namespace.udecl | declarations-04 | 17/17 | full |  |
| dcl.asm | declarations-04 | 1/1 | full |  |
| dcl.link | declarations-04 | 10/10 | full |  |
| dcl.attr | declarations-05 | 0/0 | full |  |
| dcl.attr.grammar | declarations-05 | 9/9 | full | Terminals of balanced-token other than brackets are opaque spellings; the appertainment target ([dcl.attr.grammar]/7) is supplied by the syntactic context of other subclauses rather than computed from a full declaration grammar. |
| dcl.align | declarations-05 | 8/8 | full |  |
| dcl.attr.assume | declarations-05 | 3/3 | full |  |
| dcl.attr.deprecated | declarations-05 | 4/4 | full |  |
| dcl.attr.fallthrough | declarations-05 | 3/3 | full | 'The next statement that would be executed' is computed syntactically over compound/if/switch/iteration/expansion statements; jumps (goto, break, continue, return) out of the fallthrough position are not modelled. |
| dcl.attr.indet | declarations-05 | 3/3 | full |  |
| dcl.attr.likelihood | declarations-05 | 3/3 | full | The note on paths of execution ([dcl.attr.likelihood]/2) is an optimization hint with no normative content; only its has-attribute-expression expectation is captured. |
| dcl.attr.unused | declarations-05 | 5/5 | full |  |
| dcl.attr.nodiscard | declarations-05 | 5/5 | full |  |
| dcl.attr.noreturn | declarations-05 | 4/4 | full |  |
| dcl.attr.nouniqueaddr | declarations-05 | 2/2 | full |  |
| dcl.attr.annotation | declarations-05 | 4/4 | full | std::meta::reflect_constant and constant evaluation are parameters (AnnotationEvaluator); the note that an annotation on a parameter-declaration of a function definition applies to both the function parameter and the variable is not modelled. |
| module | modules-01 | 0/0 | full | Section heading only: no numbered paragraphs of its own; the notion of a module (a collection of module interface units with the same module name) is `Module`, whose well-formedness is [module.unit]/4. |
| module.unit | modules-01 | 8/8 | full |  |
| module.interface | modules-01 | 8/8 | full | 'Declares the same entity' and language linkage of entities are taken from the `EntityId`/`Linkage` model of `CppStd.Core`; the (not within a private-module-fragment) restrictions of /1 are modelled structurally (NestedDecl.isExported), not via the full grammar of export-declaration. |
| module.import | modules-01 | 10/10 | full | The partition import syntax guard ([module.import]/2) is recognized by its token sequence (`import : Part ;`) rather than by a full grammar; header-unit identification and importable headers are parameters (ImportableHeaders, HeaderUnitAssignment). |
| module.global.frag | modules-01 | 5/5 | full | Attachment of a declaration to the global module, name replacement and 'related through' equivalence are parameters of ReplacementPolicy; discarded declarations are computed with the computable closure and proved equal to the inductive notion. |
| module.private.frag | modules-01 | 3/3 | full |  |
| module.context | modules-01 | 9/9 | full | The ordering constraints between contributors (points of instantiation, end of translation unit, end of primary interface unit) are parameters of the context; the subclause is captured by the contributor function per instantiation kind and its subset/inclusion theorems, not by a temporal logic. |
| module.reach | modules-01 | 6/6 | full | Which additional translation units are reachable ([module.reach]/2) is left unspecified (ReachableUnits.behavior); 'appears prior to P in the same translation unit' is computed over the modelled item sequence. |
| class | classes-01 | 0/0 | heading |  |
| class.pre | classes-01 | 8/8 | full |  |
| class.prop | classes-01 | 8/8 | full |  |
| class.name | classes-01 | 5/5 | full |  |
| class.mem | classes-01 | 0/0 | heading |  |
| class.mem.general | classes-01 | 32/32 | full |  |
| class.mfct | classes-01 | 4/4 | full |  |
| class.mfct.non.static | classes-01 | 3/3 | full |  |
| special | classes-01 | 7/7 | full |  |
| class.ctor | classes-01 | 0/0 | heading |  |
| class.ctor.general | classes-01 | 7/7 | full |  |
| class.default.ctor | classes-01 | 6/6 | full |  |
| class.copy.ctor | classes-01 | 16/16 | full |  |
| class.copy.assign | classes-01 | 16/16 | full |  |
| class.dtor | classes-01 | 20/20 | full |  |
| class.conv | classes-02 | 0/0 | full | Umbrella label; content in class.conv.general/.ctor/.fct (Conv.lean). |
| class.conv.general | classes-02 | 4/4 | full | User-defined conversions are one-user-defined-conversion-at-most sequences; constructor vs conversion function ambiguity is decided by [over.match] (overloading-02), only the 'at most one' bound is formalized. |
| class.conv.ctor | classes-02 | 2/2 | full | Explicit constructors are treated separately in [over.match.copy] (overloading-01). |
| class.conv.fct | classes-02 | 8/8 | full | 'Shall not return an object of class type' is captured as a Boolean rule on the declarator; 'shall not be static, constexpr, inline' etc. are modeled as flags with Boolean well-formedness. |
| class.static | classes-02 | 0/0 | full | Umbrella label; content in class.static.general/.mfct/.data (Static.lean). |
| class.static.general | classes-02 | 2/2 | full | Static data members and static member functions; their storage duration and name lookup. |
| class.static.mfct | classes-02 | 2/2 | full | Static member functions have no this pointer, cannot be const/volatile/ref-qualified, cannot be virtual. |
| class.static.data | classes-02 | 6/6 | full | Inline and constexpr static data members, definitions, out-of-class definitions, name lookup for in-class initializers. |
| class.bit | classes-02 | 4/4 | full | Allocation and value representation of bit-fields (signed/unsigned, width limits, alignment, no address), unnamed bit-fields. |
| class.free | classes-02 | 6/6 | full | Allocation and deallocation functions as member functions: cannot be static, virtual, const; lookup rules; delete-expression access, noexcept and dynamic type rules. |
| class.nest | classes-02 | 3/3 | full | Nested classes: membership, access to enclosing class, complete-class context and name lookup of members from nested classes (Scopes). |
| class.mem.ambig | classes-02 | 1/1 | full | Ambiguous member lookups are ill-formed; resolution via qualification; the example is formalized end-to-end with decide. |
| class.union | classes-02 | 0/0 | full | Umbrella label; content in class.union.general/.anon (Union.lean). |
| class.union.general | classes-02 | 6/6 | full | Unions: storage, member size/alignment, deleted special members, restrictions on virtual functions, base classes, reference members and static data members. |
| class.union.anon | classes-02 | 4/4 | full | Anonymous unions: no private/protected members, member names injected into enclosing scope, must have no deleted default ctor; union-like classes and variant members. |
| class.local | classes-02 | 4/4 | full | Local classes: declared in block scope, no static data members, members restrictions, enclosing function has no special access. |
| class.derived | classes-02 | 0/0 | full | Umbrella label; content in class.derived.general/.mi/.virtual/.abstract (Derived.lean, Virtual.lean). |
| class.derived.general | classes-02 | 7/7 | full | Base class specifiers, direct/indirect base classes, virtual bases, subobjects and their containers; grammar rules from CppStd.Grammar.Rules are instantiated. |
| class.mi | classes-02 | 7/7 | full | Multiple inheritance: non-virtual duplicate base subobjects vs virtual base single subobject, ambiguous name lookup, lattice of subobjects. |
| class.virtual | classes-02 | 18/18 | full | Virtual functions: overriding, covariant return types, final overrider, virtual calls, pure virtual functions, overriding with using-declarations; the constructor/destructor final-overrider context is captured as the mode flag. |
| class.abstract | classes-02 | 6/6 | full | Abstract classes: creation restrictions and pure virtual definition rules, with the undefined behavior of calling a pure virtual function classified. |
| class.access | classes-03 | 0/0 | heading | Unnumbered introduction; the access model (Access, Member, ClassDecl, Program, accessible) is in AccessModel.lean. |
| class.access.general | classes-03 | 9/9 | full |  |
| class.access.spec | classes-03 | 4/4 | full | Redeclaration consistency (/3) is stated as a Requirement, not proved decidable. |
| class.access.base | classes-03 | 6/6 | full |  |
| class.friend | classes-03 | 10/10 | full | Examples of /2, /3 are modelled as concrete programs; /10 only records that a friend declaration binds no names. |
| class.protected | classes-03 | 1/1 | full |  |
| class.access.virt | classes-03 | 2/2 | full |  |
| class.paths | classes-03 | 1/1 | full | Ambiguity of multiple paths is modelled by the most-accessible path; duplicate-name ambiguity itself is not modelled. |
| class.access.nest | classes-03 | 1/1 | full |  |
| class.init | classes-03 | 0/0 | heading | Unnumbered introduction (pointer to [class.init.general]); modelled by Initializer/Semantics in Init.lean. |
| class.init.general | classes-03 | 3/3 | full | Array element constructors are modelled by call order lists, not by evaluation. |
| class.expl.init | classes-03 | 4/4 | full |  |
| class.base.init | classes-03 | 20/20 | full | Overload resolution for constructors and the evaluation of mem-initializers are abstracted (target selected by a parameter). |
| class.inhctor.init | classes-03 | 3/3 | full |  |
| class.cdtor | classes-03 | 6/6 | full | Construction states and call forms are modelled abstractly (ConstructionState, CallForm), not by an operational semantics. |
| class.copy.elision | classes-03 | 4/4 | full | Elision criteria are decision functions over syntactic categories; the constant-expression restriction is a context flag. |
| class.compare | classes-04 | 0/0 | full |  |
| class.compare.default | classes-04 | 5/5 | full | Overload resolution, expression validity/typing and access checking are parameters (Semantics) owned by [over.match]/[expr]/[class.access]; /1 'name lookups and access checks ... from a context equivalent to its function-body' is captured only as the ResolutionContext passed to those parameters. /4 note on the implicit exception specification is not modelled. /5 models bit-fields and anonymous-union members only through hasVariantMembers. |
| class.eq | classes-04 | 4/4 | full | Placeholder return type deduction is a local model of [dcl.type.auto.deduct] restricted to a prvalue operand; side effects of element comparisons are modelled only by evaluation order/count (evalEq). |
| class.spaceship | classes-04 | 6/6 | full | static_cast convertibility and comparison category recognition are Semantics parameters; the /1 note (ill-formed when usable candidates do not meet the requirements of the defined expression) is non-normative and not modelled. |
| class.compare.secondary | classes-04 | 4/4 | full | The form of the rewritten expression is taken from [over.match.oper] via Candidate.rewritten; the second overload resolution is modelled with the 'usable' notion of [class.compare.default]/3 (built-in validity when the <=> result is not of class type). |
| over | overloading-01 | 0/0 | heading | Container clause: no numbered paragraph in the range (the grammar section [gram.over] declares no productions in this file). |
| over.pre | overloading-01 | 2/2 | full |  |
| over.match | overloading-01 | 0/0 | heading | Container subclause with no numbered paragraph. |
| over.match.general | overloading-01 | 4/4 | full |  |
| over.match.funcs | overloading-01 | 0/0 | heading | Container subclause with no numbered paragraph. |
| over.match.funcs.general | overloading-01 | 9/9 | full | Paragraph /9 (defaulted move special member functions defined as deleted) is captured only as the exclusion predicate `isExcludedMoveDeleted`; the [class.copy.ctor] conditions under which the definition is deleted are owned by that clause and not restated. |
| over.match.call | overloading-01 | 0/0 | heading | Container subclause with no numbered paragraph. |
| over.match.call.general | overloading-01 | 2/2 | full |  |
| over.call.func | overloading-01 | 2/2 | full |  |
| over.call.object | overloading-01 | 3/3 | full | The conversion-function candidates of paragraph /2 reuse the permissible-type machinery of [over.match.conv] (`PermissibleTypes`, `conversionFunctionCandidates`); the exact grammar form of the conversion function is a Bool field of `CallToObject`. |
| over.match.oper | overloading-01 | 14/14 | full | Rewritten `operator==`/`operator<=>` candidates are modelled through the lookup oracle `OperatorLookups`; the requirement that a rewritten `operator==` candidate return a type convertible to bool is stated as a `Requirement` (`rewrittenEqualityReturnTypeRequirement`) rather than as a filter inside the oracle. Paragraph /13 is a note (non-normative) and is captured by `nonOverloadable`. |
| over.match.ctor | overloading-01 | 1/1 | full |  |
| over.match.copy | overloading-01 | 2/2 | full | The derived-from relation and the conversion-function lookup of `S` are parameters of `CopyInitialization`, owned by [dcl.init] and [class.lookup]. |
| over.match.conv | overloading-01 | 2/2 | full | Standard and qualification convertibility are oracle fields owned by [over.ics.scs] and [conv.qual]. |
| over.match.ref | overloading-01 | 2/2 | full | Reference-compatibility is an oracle field owned by [dcl.init.ref]. |
| over.match.list | overloading-01 | 1/1 | full | The `std::initializer_list<E>` argument is represented by an array of `E` with the list's length as a stand-in ([dcl.init.list]); the [dcl.init.list]/3.5 rule that an initializer-list constructor is preferred to other constructors is realized by the two-phase resolution. |
| over.match.class.deduct | overloading-01 | 9/9 | full | Paragraphs /2 and /10 are examples; they are turned into checks in `CppStd.Overloading.Part01.DeductExamples` (inherited constructors `C<T>`/`D`/`E`/`F`, `G`, the aggregate candidates `H`, `I`, `J`, `C`, `D`, `F`, and the alias templates `A = C<V*, V*>`, `B` with `std::integral`, whose guides are `f1'`, `f2'`, `f1'_for_B`, `f2'_for_B` with the `deduces_A`/`deduces_B` constraints of the exposition-only `AA`/`BB` partial specializations). Template argument deduction ([temp.deduct.call], [temp.deduct.type]) and the tie-breakers of [over.match.best] are supplied to `ClassTemplate.deduce` as oracles; `DeductType` and `DeductExamples` provide executable models of them (`deduceArg`, `deduceId`, `deduceParams`, `stdDeductionOraclesFor`) so the examples run. |
| over.match.viable | overloading-01 | 4/4 | full | The default-argument scopes `G` of paragraph /2 are modelled with the `Scope`/`Declaration` lookup; the rule that for a splice-expression the selected scope must not be a block scope is a `Requirement` (`defaultArgumentRequirement`). |
| over.match.best | overloading-02 | 0/0 | heading | Heading only; no paragraphs. |
| over.match.best.general | overloading-02 | 4/4 | full | The final note only cross-references [over.match.viable] (outside this unit). |
| over.best.ics | overloading-02 | 0/0 | heading | Heading only; no paragraphs. |
| over.best.ics.general | overloading-02 | 13/13 | full |  |
| over.ics.scs | overloading-02 | 3/3 | full |  |
| over.ics.user | overloading-02 | 4/4 | full |  |
| over.ics.ellipsis | overloading-02 | 1/1 | full |  |
| over.ics.ref | overloading-02 | 4/4 | full |  |
| over.ics.list | overloading-02 | 11/11 | full |  |
| over.ics.rank | overloading-02 | 4/4 | full | The hierarchy rules are stated over the abstract ClassHierarchy/Facts parameters (derivation and base-class subobject orderings are facts supplied by the class model, not computed here); the examples of the subclause are checked with #guard on a concrete instance. |
| over.over | overloading-02 | 8/8 | full | The example is checked on representative cases (function pointer, variadic, member pointer, template specializations) rather than line by line. |
| over.oper | overloading-02 | 0/0 | heading | Heading only; no paragraphs. |
| over.oper.general | overloading-02 | 11/11 | full |  |
| over.unary | overloading-02 | 2/2 | full |  |
| over.binary | overloading-02 | 0/0 | heading | Heading only; no paragraphs. |
| over.binary.general | overloading-02 | 2/2 | full |  |
| over.assign | overloading-02 | 3/3 | full |  |
| over.call | overloading-02 | 1/1 | full |  |
| over.sub | overloading-02 | 2/2 | full |  |
| over.ref | overloading-02 | 1/1 | full |  |
| over.inc | overloading-02 | 0/0 | heading | Heading only; no paragraphs. |
| over.inc.general | overloading-02 | 2/2 | full |  |
| over.inc.default | overloading-02 | 5/5 | full |  |
| over.built | overloading-02 | 25/25 | full | Each candidate form is generated as a list of BuiltInOp candidates for the given types; the exposition-only return type of operator->* and the semantics of the built-in operators are specified in [expr] and are not modelled. |
| over.literal | overloading-02 | 8/8 | full | The list of reserved literal suffix identifiers is the abstract set of identifiers starting with an uppercase letter or containing `__` ([usrlit.suffix]); the example and note are informational. |
| temp | templates-01 | 0/0 | heading | introductory heading only |
| temp.pre | templates-01 | 10/10 | full | linkage is now derived from storage class and scope (`deriveLinkage`) and reachability of template definitions is modeled on instantiation sites ([temp.pre]/10, ill-formed NDR); module linkage and the unit model are schematic, and `deriveLinkage` covers the storage-class/scope combinations of [basic.link]/3–7 only |
| temp.param | templates-01 | 21/21 | full | structural types are characterized through an abstract `ClassEnv`; the declared type of a constant parameter is an index into a type table rather than a `QualType` (Core's types carry no DecidableEq) |
| temp.names | templates-01 | 14/15 | partial | name lookup for template names ([temp.names]/7) and the `template` disambiguator ([temp.names]/9–12) are modeled on a scope stack; equivalence of template-ids ([temp.type]/1) is formalized for type and constant arguments only (`sameQualType`, `ConstValue.argEquiv`), full expression equivalence is out of range |
| temp.arg | templates-01 | 0/0 | heading | heading only; grammar recorded here |
| temp.arg.general | templates-01 | 10/11 | partial | argument-equivalence is formalized for type arguments (`sameQualType`, [temp.type]/1 modulo cv-qualification) and constant arguments (`ConstValue.argEquiv`); template template arguments and deduction ([temp.deduct]) are out of range |
| temp.arg.type | templates-01 | 2/2 | full |  |
| temp.arg.nontype | templates-01 | 10/10 | full | converted constant expressions ([expr.const.const]) are checked by `convert` on a core grammar of constant expressions (`ConstExpr`) against an abstract `Implementation`; class-type arguments are identified by representation (`classVal`) and [temp.arg.nontype]/6 (constant-initialized, constexpr constructors) is only summarized by the `ok` flag of `.classValue` |
| temp.arg.template | templates-01 | 5/5 | full | matching of template template parameters is a structural approximation of the partial-ordering rules |
| temp.constr | templates-01 | 0/0 | heading | heading only |
| temp.constr.general | templates-01 | 1/1 | full |  |
| temp.constr.constr | templates-01 | 0/0 | heading | heading only |
| temp.constr.constr.general | templates-01 | 2/2 | full | satisfaction uses a fuel-based well-founded recursion with an evaluation oracle (`SatEnv.atomic`) |
| temp.constr.op | templates-01 | 5/5 | full | short-circuiting is visible in the definition of `satisfiedF` |
| temp.constr.atomic | templates-01 | 3/3 | full | substitution into the expression is delegated to the oracle |
| temp.constr.concept | templates-01 | 4/4 | full |  |
| temp.constr.fold | templates-01 | 5/5 | full |  |
| temp.constr.decl | templates-01 | 4/4 | full | equivalence of expressions from distinct declarations is approximated by normal-form equality |
| temp.constr.normal | templates-01 | 2/2 | full | normalization is fuel-bounded; the invalid-type IFNDR cases are represented as `none` results |
| temp.constr.order | templates-01 | 6/6 | full |  |
| temp.type | templates-02 | 6/6 | full | Type equivalence is modeled on a pattern language (TypePattern/ArgPattern) rather than the full C++ grammar; reference-to-function arguments are modeled as ConstValue.reference. |
| temp.decls | templates-02 | 0/0 | heading | Heading only. |
| temp.decls.general | templates-02 | 4/4 | full |  |
| temp.class | templates-02 | 0/0 | heading | Heading only. |
| temp.class.general | templates-02 | 4/4 | full |  |
| temp.mem.func | templates-02 | 2/2 | full |  |
| temp.deduct.guide | templates-02 | 3/3 | full |  |
| temp.mem.class | templates-02 | 1/1 | full |  |
| temp.static | templates-02 | 2/2 | full |  |
| temp.mem.enum | templates-02 | 1/1 | full |  |
| temp.mem | templates-02 | 5/5 | full |  |
| temp.variadic | templates-02 | 17/17 | full | Pack expansions are modeled on the expression/pattern model; the list-initialized pack forms (init-capture, structured binding) are recorded as kinds with element counts rather than full grammar. |
| temp.friend | templates-02 | 9/9 | full |  |
| temp.spec.partial | templates-02 | 0/0 | heading | Heading only. |
| temp.spec.partial.general | templates-02 | 10/10 | full | Paragraph 9's restrictions are stated as predicates on the pattern representation (e.g. dependence of a constant argument's parameter type is a Boolean parameter), not derived from the full grammar. |
| temp.spec.partial.match | templates-02 | 4/4 | full | Actual template arguments are written in the pattern language (concrete patterns) so that structural deduction applies; cv-qualification of actual arguments is not modeled. |
| temp.spec.partial.order | templates-02 | 2/2 | full |  |
| temp.spec.partial.member | templates-02 | 2/2 | full |  |
| temp.fct | templates-02 | 0/0 | heading | Heading only. |
| temp.fct.general | templates-02 | 2/2 | full |  |
| temp.over.link | templates-02 | 8/8 | full | Expressions are modeled by a small first-order Expr language (params, literals, arithmetic, calls, lambdas); `decltype` and unevaluated operands naming types are not modeled. |
| temp.func.order | templates-02 | 8/8 | full | The tie-break rules of paragraph 9 are a Boolean function of its premises rather than derived from the templates; variadic function parameter packs (example with f(T, U...)) are not modeled in ordering; cv-qualification tie-break of paragraph 6 of [temp.deduct.partial] is not modeled. |
| temp.alias | templates-02 | 5/5 | full |  |
| temp.concept | templates-02 | 7/7 | full | The 'unevaluated operand' status (paragraph 6) is captured only as purity/congruence of concept-id evaluation; no side-effect model exists in Core. |
| temp.res | templates-03 | 0/0 | heading | Introductory text only; no paragraphs. |
| temp.res.general | templates-03 | 7/7 | full | Lookup is modeled over an abstract Scope/Entity model; the eight IFNDR cases are stated as a predicate on lookup facts, not derived from a full program model. |
| temp.local | templates-03 | 7/7 | full | Injected-class-name and hiding rules are executable over an abstract declaration list; the example is checked on a hand-built Scope, not parsed source. |
| temp.dep | templates-03 | 0/0 | heading | Introductory text only; no paragraphs. |
| temp.dep.general | templates-03 | 3/3 | full | Dependence of a name is computed from facts supplied by a Ctx record (lookup results: whether an id-expression names a member of the current instantiation, a dependent base, a template parameter, etc.); the lookup itself is not derived from a declaration table, and the fuel-based recursion is given as equations, not proved complete. Notes/examples are checks over those facts. |
| temp.dep.type | templates-03 | 11/11 | full | Dependence of a name is computed from facts supplied by a Ctx record (lookup results: whether an id-expression names a member of the current instantiation, a dependent base, a template parameter, etc.); the lookup itself is not derived from a declaration table, and the fuel-based recursion is given as equations, not proved complete. Notes/examples are checks over those facts. |
| temp.dep.expr | templates-03 | 9/9 | full | The bullet list is captured by the exprTypeDependent predicate (in Dependence) and this file's equational theorems and example checks; subexpression facts such as 'declared with a dependent type' are Ctx fields rather than computed from declarations. |
| temp.dep.constexpr | templates-03 | 8/8 | full | Captured by exprValueDependent (in Dependence) with equational theorems and example checks; constant template parameter identification and 'address refers to a templated object' are Ctx facts. |
| temp.dep.splice | templates-03 | 3/3 | full | Splice dependence is executable over the abstract expression syntax; the example's class-template arity check is a simple numeric predicate. |
| temp.dep.namespace | templates-03 | 2/2 | full | Namespace alias dependence is a predicate over an alias table; resolution of Alias::T at instantiation is not modeled. |
| temp.dep.temp | templates-03 | 5/5 | full | Dependent template arguments are equations over argDependent; the reference/pointer 'designates a member' condition is a Ctx fact. |
| temp.dep.res | templates-03 | 0/0 | heading | Introductory text only; no paragraphs. |
| temp.point | templates-03 | 8/8 | full | Points of instantiation are an ordered numeric model (boundary, phase); the IFNDR rule is a predicate over an abstract meaning function. |
| temp.dep.candidate | templates-03 | 5/5 | full | Candidate sets are modeled as records with viability and rank; visibility in module units is a boolean per declaration rather than derived from module import structure. |
| temp.spec | templates-04 | 0/0 | heading | Section heading only: no numbered paragraphs of its own; its content is the four subclauses below. |
| temp.spec.general | templates-04 | 8/8 | full |  |
| temp.inst | templates-04 | 19/19 | full | No paragraph gaps. Modeling note: semantic facts owned by other subclauses (whether a context requires a complete type, overload resolution outcomes, constant evaluation, constraint satisfaction) and the point of instantiation ([temp.point]) enter as explicit Boolean/function parameters and as the minimal local notion of ReferenceSite/PointPlacement rather than being computed from a C++ AST. |
| temp.explicit | templates-04 | 13/13 | full | The implementation-dependent class data mentioned in the note of /9 is not modeled. Correspondence of an explicit instantiation's declaration to the template (/6) is modeled for the declared type only; [class.dtor] destructor selection (/11) is a parameter. |
| temp.expl.spec | templates-04 | 19/19 | full | No paragraph gaps. The limerick closing /8 ("When writing a specialization, be careful about its location; or to make it compile will be such a trial as to kindle its self-immolation.") is advice, not a rule. |
| temp.fct.spec | templates-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| temp.fct.spec.general | templates-05 | 2/2 | full |  |
| temp.arg.explicit | templates-05 | 9/9 | full | The syntactic forms in which an explicit template argument list may appear (/3) are parameters of the grammar; the examples (/5, /8) are checks. |
| temp.deduct | templates-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| temp.deduct.general | templates-05 | 11/12 | partial | /4 (note: a top-level qualifier in a parameter declaration does not affect the function type but still affects the type of the parameter variable) is not modelled: function types carry parameter types only, there are no parameter variables. The function type used for deduction (6) is modelled as the declared function type with default arguments dropped (FnDecl.forDeduction, deduceCall_indep_of_defaults, deduceCall_unused_params); the explicit-then-deduced substitution of /6 is Phases with Expr.subst_subst. /9-/12 are notes and examples, formalized as checks. |
| temp.deduct.call | templates-05 | 10/10 | full |  |
| temp.deduct.funcaddr | templates-05 | 2/2 | full |  |
| temp.deduct.conv | templates-05 | 5/5 | full |  |
| temp.deduct.partial | templates-05 | 13/13 | full | Synthesized unique types are modelled by renumbering template parameters (Ty.shift, shown fresh from the parameter template's parameters by transformedFresh) rather than by fresh type constants. The note /13 (the ordering is independent of the number of arguments deduced for packs) is formalized for calls with at least one argument per parameter type, with the Tuple<Types...> example as checks; parameters occurring only in non-deduced contexts are considered used (12) via an explicit `hidden` parameter of usedInOrdering, since the type structure does not record them. |
| temp.deduct.type | templates-05 | 24/24 | full | The composition of P (3) is the list of component types and constant expressions of a type (Ty.components, Ty.exprComponents); the expression inside a value argument (valArg) is not counted among the parameters of a type by Ty.params, so it is not a component. Non-deduced contexts (4) are modelled as opaque tags (Ty.nonded k) compared by tag; matching yields no bindings (matchTy_nonded). |
| temp.deduct.decl | templates-05 | 2/2 | full |  |
| temp.over | templates-05 | 5/5 | full | Overload resolution among the candidates ([over.match]) is outside this unit; the candidate set is the function types of the synthesized specializations and the non-template functions. |
| except | exceptions-01 | 0/0 | heading |  |
| except.pre | exceptions-01 | 5/5 | full |  |
| except.throw | exceptions-01 | 9/9 | full |  |
| except.ctor | exceptions-01 | 5/5 | full |  |
| except.handle | exceptions-01 | 16/16 | full |  |
| except.spec | exceptions-01 | 13/13 | full |  |
| except.special | exceptions-01 | 0/0 | heading |  |
| except.special.general | exceptions-01 | 1/1 | full |  |
| except.terminate | exceptions-01 | 2/2 | full |  |
| cpp | preprocessor-01 | 0/0 | full | Section heading only: no numbered paragraphs of its own; its content is the subclauses below, tied together by `preprocess`. |
| cpp.pre | preprocessor-01 | 8/8 | full | Paragraph 3's conditionally-supported-directive notion is modelled as the `conditionallySupported` line kind (implementation-defined semantics left to the environment). The directive-introducing `import`/`module` forms are recognized by `introducesDirective`; phase 1–3 (line splicing, comment removal) are taken from the Lex unit. |
| cpp.cond | preprocessor-01 | 15/15 | full | The examples of paragraphs 13 and 15 are run as checks with the headers and the library feature-test macros supplied by the environment. The evaluation of the controlling expression (paragraph 10) follows [expr.const] only for integer operators, `?:`, unary `- + ! ~`, character and integer literals, and `defined`; floating literals, `sizeof`, casts and C++ value categories are not modelled (`PExpr`). |
| cpp.include | preprocessor-01 | 12/12 | full | Paragraph 11 is a note; its statement that an implementation can make source files available to the `< >` search is captured by `sourceFileSearch_unsupported` (the quoted form falls back to the header search). |
| cpp.embed | preprocessor-01 | 0/0 | full | Section heading only: no numbered paragraphs; its content is [cpp.embed.gen] and [cpp.embed.param]. |
| cpp.embed.gen | preprocessor-01 | 14/14 | full | Paragraph 7 (recommendation) is captured only as the independence of `#embed` from the header searches; paragraph 13 (recommendation) as the fact that the literals spell the octets unmodified (`octetLiterals_spellings`). Paragraph 12's `std::fgetc`-based reading is modelled abstractly by `Resource.count`, `resourceOffset` and `resourceCount`, with the `EOF` case as the `octets.length < n` failure of `expandEmbed`. |
| cpp.embed.param | preprocessor-01 | 0/0 | full | Section heading only: the grammar of embed parameters is the `EmbedParam` type and the four subclauses below. |
| cpp.embed.param.limit | preprocessor-01 | 3/3 | full |  |
| cpp.embed.param.offset | preprocessor-01 | 4/4 | full |  |
| cpp.embed.param.prefix | preprocessor-01 | 2/2 | full |  |
| cpp.embed.param.suffix | preprocessor-01 | 2/2 | full |  |
| cpp.embed.param.if.empty | preprocessor-01 | 2/2 | full |  |
| cpp.module | preprocessor-01 | 3/3 | full | The keyword tokens replacing `module` and `export` are kept as their spellings (not macro-replaced), since the token model has no separate keyword token. |
| cpp.import | preprocessor-01 | 7/7 | full | Points of definition and undefinition are computed over events (`#define`, `#undef`, imports of header units); the import of the module unit `f` in the example of paragraph 7 is modelled by the absence of events, so its macros are not active in the importing unit. The keyword tokens replacing `import` and `export` are kept as their spellings. |
| cpp.replace | preprocessor-01 | 0/0 | full | Section heading only: no numbered paragraphs; its content is [cpp.replace.general] through [cpp.scope], tied together by `expand`. |
| cpp.replace.general | preprocessor-01 | 16/16 | full |  |
| cpp.subst | preprocessor-01 | 4/4 | full |  |
| cpp.stringize | preprocessor-01 | 2/2 | full |  |
| cpp.concat | preprocessor-01 | 6/6 | full |  |
| cpp.rescan | preprocessor-01 | 4/4 | full | Paragraph 4's clause on `#pragma` unary operator expressions (`_Pragma`) inside the replacement is not captured: a `#` that would start a directive is detected (`couldIntroduceDirective`) but `_Pragma` is left as a text token. |
| cpp.scope | preprocessor-01 | 2/2 | full |  |
| cpp.line | preprocessor-01 | 5/5 | full |  |
| cpp.error | preprocessor-01 | 2/2 | full |  |
| cpp.pragma | preprocessor-01 | 1/1 | full | Implementation-defined behaviour is a parameter: `stepLine` records the pragma tokens and the environment decides; no concrete pragma is implemented. |
| cpp.null | preprocessor-01 | 1/1 | full |  |
| cpp.predefined | preprocessor-01 | 4/4 | full |  |
| cpp.pragma.op | preprocessor-02 | 2/2 | full | Preprocessing tokens and translation phase 3 are not yet available from their owning units, so a local executable model (PPTok, phase3) is used: it does not produce header-name, import-keyword, module-keyword or export-keyword tokens and does not replace universal-character-names. Destringization of a raw-string operand follows the letter of the paragraph (the only characters changed are \" and \\); for plain string literals it is proven equal to escape replacement on the s-char-sequence. The removal of the four tokens is modelled as one left-to-right pass over a pp-token sequence (removePragmaOperators); the ill-formed consequence for an operand whose destringized characters end in an incomplete preprocessing token is read from [lex.phases]/3. Macro replacement in the example ([cpp.replace]) is modelled only by a local stringizing function (stringizeTokens), which is owned by preprocessor-01; the full macro expansion machinery is not modelled. |
| library | lib-intro-01 | 0/0 | heading |  |
| library.general | lib-intro-01 | 18/18 | full | The per-category paragraphs (/5-/18) are captured by a provision summary plus the concrete components named in each paragraph; the prose motivation in them is not otherwise formalized. |
| library.c | lib-intro-01 | 3/3 | full |  |
| description | lib-intro-01 | 0/0 | heading |  |
| description.general | lib-intro-01 | 1/1 | full |  |
| structure | lib-intro-01 | 0/0 | heading |  |
| structure.elements | lib-intro-01 | 1/1 | full |  |
| structure.summary | lib-intro-01 | 2/2 | full |  |
| structure.requirements | lib-intro-01 | 9/9 | full | The tables of expression requirements are modelled generically (ExpressionRequirement, ValidExpressions), not row by row. |
| structure.specifications | lib-intro-01 | 8/8 | full | Recommended-practice and example paragraphs within /3-/6 are not formalized. |
| structure.see.also | lib-intro-01 | 1/1 | full |  |
| conventions | lib-intro-01 | 0/0 | heading |  |
| conventions.general | lib-intro-01 | 1/1 | full |  |
| expos.only.entity | lib-intro-01 | 3/3 | full |  |
| type.descriptions | lib-intro-01 | 0/0 | heading |  |
| type.descriptions.general | lib-intro-01 | 2/2 | full |  |
| enumerated.types | lib-intro-01 | 3/3 | full |  |
| bitmask.types | lib-intro-01 | 4/4 | full |  |
| character.seq | lib-intro-01 | 0/0 | heading |  |
| character.seq.general | lib-intro-01 | 1/1 | full | Locale-dependent behaviour is modelled by predicates, not by the C locale machinery. |
| byte.strings | lib-intro-01 | 4/4 | full |  |
| multibyte.strings | lib-intro-01 | 3/3 | full | The decoder is an abstract interface; concrete encodings (UTF-8 etc.) are outside this subclause. |
| customization.point.object | lib-intro-01 | 5/5 | full |  |
| alg.func.obj | lib-intro-01 | 2/2 | full |  |
| functions.within.classes | lib-intro-01 | 1/1 | full |  |
| objects.within.classes | lib-intro-01 | 3/3 | full |  |
| freestanding.item | lib-intro-01 | 7/7 | full |  |
| requirements | lib-intro-01 | 0/0 | heading |  |
| requirements.general | lib-intro-01 | 3/3 | full |  |
| organization | lib-intro-01 | 0/0 | heading |  |
| organization.general | lib-intro-01 | 1/1 | full |  |
| contents | lib-intro-01 | 3/3 | full |  |
| headers | lib-intro-01 | 11/11 | full | Table [c.annex.k.names] membership and suffix rules are verified; the [macro.names] restriction is only referenced through CppStd.Lex.isReservedAnyUse. |
| std.modules | lib-intro-01 | 6/6 | full |  |
| compliance | lib-intro-01 | 5/5 | full |  |
| using | lib-intro-01 | 0/0 | heading |  |
| using.overview | lib-intro-01 | 1/1 | full |  |
| using.headers | lib-intro-01 | 3/3 | full |  |
| using.linkage | lib-intro-01 | 4/4 | full |  |
| utility.requirements | lib-intro-02 | 0/0 | full | Section heading; content lives in its child subclauses. |
| utility.requirements.general | lib-intro-02 | 1/1 | full |  |
| utility.arg.requirements | lib-intro-02 | 1/1 | full | Tables 31–36 (EqualityComparable, LessThanComparable, DefaultConstructible, MoveConstructible, CopyConstructible, MoveAssignable, CopyAssignable, Destructible) and the notation conventions are modeled; the bool-convertible and Boolean-testable notions are a local `toBool` model. |
| swappable.requirements | lib-intro-02 | 7/7 | full | The example program of /7 is modeled as `lvSwap`/`swapAProxy` functions with `#guard` checks rather than as parsed C++. |
| nullablepointer.requirements | lib-intro-02 | 5/5 | full | Table 37 is modeled with Option as the model of a nullable pointer type; the `p->m` and `*p` rows are stated on the abstract ops. |
| hash.requirements | lib-intro-02 | 2/2 | full |  |
| allocator.requirements | lib-intro-02 | 0/0 | full | Section heading; content lives in its child subclauses. |
| allocator.requirements.general | lib-intro-02 | 97/97 | full | Complexity clauses (constant time for allocate, deallocate, max_size, ==, construct/destroy) are documented on the operations but not encoded as a measurable bound; allocate_at_least's annotated-pointer return is modeled as an Option pair. |
| allocator.requirements.completeness | lib-intro-02 | 1/1 | full |  |
| constraints | lib-intro-02 | 0/0 | full | Section heading. |
| constraints.overview | lib-intro-02 | 1/1 | full |  |
| namespace.constraints | lib-intro-02 | 0/0 | full | Section heading; its child subclauses namespace.std/posix/future are formalized. |
| namespace.std | lib-intro-02 | 9/9 | full | Paragraphs /1–/9 each have an outcome function and a theorem; the differences between C++ and POSIX/Future namespaces are modeled as `NamespacePath`s. |
| namespace.posix | lib-intro-02 | 1/1 | full |  |
| namespace.future | lib-intro-02 | 1/1 | full |  |
| reserved.names | lib-intro-02 | 0/0 | full | Section heading. |
| reserved.names.general | lib-intro-02 | 2/2 | full |  |
| zombie.names | lib-intro-02 | 4/4 | full | The four tables (std names, object-like macros, function-like macros, zombie headers) are Lean lists with nodup/disjoint theorems. |
| macro.names | lib-intro-02 | 1/1 | full |  |
| extern.names | lib-intro-02 | 4/4 | full |  |
| extern.types | lib-intro-02 | 1/1 | full |  |
| usrlit.suffix | lib-intro-02 | 1/1 | full |  |
| alt.headers | lib-intro-02 | 1/1 | full |  |
| derived.classes | lib-intro-02 | 1/1 | full |  |
| replacement.functions | lib-intro-02 | 1/1 | full | The 'may be used as a replacement' clause is a relation `ImplementsSemantics`, not a theorem about actual C++ semantics. |
| handler.functions | lib-intro-02 | 4/4 | full | Data-race freedom of handler access is modeled on an abstract call/state machine. |
| res.on.functions | lib-intro-02 | 2/2 | full |  |
| res.on.arguments | lib-intro-02 | 1/1 | full |  |
| res.on.objects | lib-intro-02 | 2/2 | full |  |
| res.on.requirements | lib-intro-02 | 3/3 | full |  |
| conforming | lib-intro-02 | 0/0 | full | Section heading. |
| conforming.overview | lib-intro-02 | 2/2 | full | Paragraph /2 is a list of topics; modeled as `ImplementationTopic` with its subclause mapping. |
| res.on.headers | lib-intro-02 | 3/3 | full |  |
| res.on.macro.definitions | lib-intro-02 | 2/2 | full |  |
| global.functions | lib-intro-02 | 4/4 | full |  |
| member.functions | lib-intro-02 | 2/2 | full | The 'behaves as if that overload were selected' clause is an abstract `behavesLike` parameter. |
| hidden.friends | lib-intro-02 | 1/1 | full |  |
| constexpr.functions | lib-intro-02 | 1/1 | full |  |
| algorithm.stable | lib-intro-02 | 1/1 | full | The bullets are captured as StableSort/StableRemove/StableMerge with list-filter and append models; an actual sort algorithm is not executed. |
| reentrancy | lib-intro-02 | 2/2 | full |  |
| res.on.data.races | lib-intro-02 | 9/9 | full |  |
| library.class.props | lib-intro-02 | 1/1 | full |  |
| protection.within.classes | lib-intro-02 | 1/1 | full |  |
| derivation | lib-intro-02 | 4/4 | full |  |
| res.on.exception.handling | lib-intro-02 | 5/5 | full | The 'should' clause of /4 is not normative and is recorded as a Bool predicate only. |
| res.contract.assertions | lib-intro-02 | 1/1 | full |  |
| value.error.codes | lib-intro-02 | 1/1 | full | The POSIX example is recorded as data (posixErrnoValues) and is non-normative. |
| lib.types.movedfrom | lib-intro-02 | 2/2 | full |  |
| support | support-01 | 0/0 | heading | Section heading only; no paragraphs of its own (the content is in [support.general] onward). |
| support.general | support-01 | 2/2 | full | Paragraph 1 (descriptive scope) is captured only by the summary-table data and the nonempty-header check; the implicit function signatures themselves are owned by the later subclauses. |
| support.types | support-01 | 0/0 | heading | Heading only; no paragraphs. |
| cstddef.syn | support-01 | 1/1 | full |  |
| cstdlib.syn | support-01 | 1/1 | full | The synopsis is data (names, kinds, freestanding flags) without parameter types; the C-meaning of the non-termination functions is an opaque header meaning. |
| support.types.nullptr | support-01 | 2/2 | full |  |
| support.types.layout | support-01 | 5/5 | full | The implementation-defined choices of ptrdiff_t/size_t/max_align_t are parameters; the 'should' recommendation is a predicate, not a theorem. |
| support.types.byteops | support-01 | 17/17 | full | The 'promoted' integral operand types are parameters (IntType constraint); the numeric checks run under the lp64 model only. |
| support.limits | support-01 | 0/0 | heading | Heading only; no paragraphs. |
| support.limits.general | support-01 | 1/1 | full |  |
| version.syn | support-01 | 7/7 | full |  |
| limits.syn | support-01 | 0/0 | full | No numbered paragraphs; the synopsis is data. |
| round.style | support-01 | 1/1 | full | Uniqueness of round_toward_zero is not proved (ties give several valid roundings); only the three other styles are proved unique. |
| numeric.limits | support-01 | 0/0 | heading | Heading only; no paragraphs. |
| numeric.limits.general | support-01 | 6/6 | full | constexpr-ness of members is an abstract ConstExprSpec parameter; 'value-initialized' is an abstract ZeroSpec parameter. |
| numeric.limits.members | support-01 | 65/65 | full | Each member's 'Meaningful for' rule is a predicate; actual values are only given for the float and bool specializations ([numeric.special]); the noexcept/signature types of the member functions are data, not typed model. |
| numeric.special | support-01 | 3/3 | full | The decimal literals of the example (1.17549435E-38F etc.) are checked as Nat inequalities on neighbours, not as Rat equalities. |
| climits.syn | support-01 | 1/1 | full | MB_LEN_MAX is a locale parameter; the promoted-type rule is stated for the macros that refer to an integer type. |
| cfloat.syn | support-01 | 1/1 | full | FLT_EVAL_METHOD is a parameter; NaN/Infinity values are symbolic. |
| support.arith.types | support-01 | 0/0 | heading | Heading only; no paragraphs. |
| cstdint.syn | support-01 | 3/3 | full | 'No padding bits' is a padding-count parameter; the C macro values of the named macros (PTRDIFF_MAX etc.) are not computed, only their definedness. |
| stdfloat.syn | support-01 | 1/1 | full | The numeric_limits specializations of the extended types are tied to the formats only via FPModel; the [basic.extended.fp] grammar of literals is outside this unit. |
| support.start.term | support-01 | 14/14 | full | Signal-safety is not modelled (no signal model in this unit); happens-before is an abstract 'registered before exit' parameter; the C-stream flush/close/tmpfile removal are single events. |
| support.dynamic | support-02 | 0/0 | full | Heading only; no paragraphs. |
| support.dynamic.general | support-02 | 1/1 | full |  |
| new.syn | support-02 | 0/0 | full | No paragraphs; the synopsis is data (OpSignature list); the empty tag types nothrow_t and destroying_delete_t are not given separate declarations. |
| new.delete | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| new.delete.general | support-02 | 2/2 | full |  |
| new.delete.single | support-02 | 21/21 | full | Preconditions (10-11) and effects (15) are stated over an abstract heap of blocks; reuse of reclaimed storage (16) is recorded only as the unspecified behavior class. |
| new.delete.array | support-02 | 19/19 | full | Specified together with the single-object forms (shared preconditions, required behavior, defaults, replacement rules); the footnote is captured as arrayNewSize. |
| new.delete.placement | support-02 | 10/10 | full |  |
| new.delete.dataraces | support-02 | 1/1 | full |  |
| alloc.errors | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| bad.alloc | support-02 | 2/2 | full |  |
| new.badlength | support-02 | 2/2 | full |  |
| new.handler | support-02 | 2/2 | full |  |
| set.new.handler | support-02 | 3/3 | full |  |
| get.new.handler | support-02 | 1/1 | full |  |
| ptr.launder | support-02 | 6/6 | full |  |
| hardware.interference | support-02 | 2/2 | full |  |
| support.rtti | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| support.rtti.general | support-02 | 1/1 | full |  |
| typeinfo.syn | support-02 | 0/0 | full | No paragraphs; the synopsis is data (TypeinfoEntity list). |
| type.info | support-02 | 9/9 | full | The remark that name() may be a null-terminated multibyte string suitable for conversion to wstring is not captured beyond the NTBS model. |
| bad.cast | support-02 | 2/2 | full |  |
| bad.typeid | support-02 | 2/2 | full |  |
| type.index.synopsis | support-02 | 0/0 | full | No paragraphs; the synopsis is data (TypeindexEntity list). |
| type.index | support-02 | 11/11 | full |  |
| support.srcloc | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| source.location.syn | support-02 | 1/1 | full |  |
| support.srcloc.class | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| support.srcloc.class.general | support-02 | 3/3 | full |  |
| support.srcloc.cons | support-02 | 4/4 | full | Paragraph 2 (remarks on default member initializers / default arguments) is captured only as the recommended-correspondence predicate correspondsTo with the site argument of current; the example is checked on the exampleCurrent implementation. |
| support.srcloc.obs | support-02 | 4/4 | full |  |
| support.exception | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| support.exception.general | support-02 | 1/1 | full |  |
| exception.syn | support-02 | 0/0 | full | No paragraphs; the synopsis is data (ExceptionSynEntity list with constexpr/noexcept/noreturn flags). |
| exception | support-02 | 6/6 | full |  |
| bad.exception | support-02 | 2/2 | full |  |
| exception.terminate | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| terminate.handler | support-02 | 3/3 | full |  |
| set.terminate | support-02 | 3/3 | full |  |
| get.terminate | support-02 | 1/1 | full |  |
| terminate | support-02 | 2/2 | full |  |
| uncaught.exceptions | support-02 | 2/2 | full |  |
| propagation | support-02 | 14/14 | full |  |
| except.nested | support-02 | 9/9 | full |  |
| support.contract | support-02 | 0/0 | heading | Heading only; no paragraphs. |
| contracts.syn | support-02 | 1/1 | full |  |
| support.contract.enum | support-02 | 4/4 | full |  |
| support.contract.violation | support-02 | 9/9 | full | The recommended contents of comment() and location() are predicates over an undecidable isTextOfPredicate / siteOf parameter. |
| support.contract.invoke | support-02 | 1/1 | full |  |
| support.initlist | support-02 | 0/0 | full | Heading only; no paragraphs. |
| support.initlist.general | support-02 | 1/1 | full | Signal-safety is a predicate on an implementation-provided signalSafe relation ([support.signal]). |
| initializer.list.syn | support-02 | 2/2 | full | Paragraph 1's note on representations is reflected in the model (base address plus shared backing list); copying shares the backing array. |
| support.initlist.cons | support-02 | 1/1 | full |  |
| support.initlist.access | support-02 | 6/6 | full |  |
| cmp | support-03 | 0/0 | heading |  |
| compare.syn | support-03 | 1/1 | full |  |
| cmp.categories | support-03 | 0/0 | heading |  |
| cmp.categories.pre | support-03 | 4/4 | full |  |
| cmp.partialord | support-03 | 5/5 | full |  |
| cmp.weakord | support-03 | 6/6 | full |  |
| cmp.strongord | support-03 | 7/7 | full |  |
| cmp.common | support-03 | 2/2 | full |  |
| cmp.concept | support-03 | 3/3 | full |  |
| cmp.result | support-03 | 2/2 | full |  |
| cmp.alg | support-03 | 6/6 | full |  |
| compare.type | support-03 | 4/4 | full |  |
| support.coroutine | support-03 | 0/0 | heading |  |
| support.coroutine.general | support-03 | 1/1 | full |  |
| coroutine.syn | support-03 | 0/0 | heading |  |
| coroutine.traits | support-03 | 0/0 | heading |  |
| coroutine.traits.general | support-03 | 1/1 | full |  |
| coroutine.traits.primary | support-03 | 2/2 | full |  |
| coroutine.handle | support-03 | 0/0 | full |  |
| coroutine.handle.general | support-03 | 2/2 | full |  |
| coroutine.handle.con | support-03 | 6/6 | full |  |
| coroutine.handle.conv | support-03 | 1/1 | full |  |
| coroutine.handle.export.import | support-03 | 5/5 | full |  |
| coroutine.handle.observers | support-03 | 3/3 | full |  |
| coroutine.handle.resumption | support-03 | 5/5 | full |  |
| coroutine.handle.promise | support-03 | 2/2 | full |  |
| coroutine.handle.compare | support-03 | 2/2 | full |  |
| coroutine.handle.hash | support-03 | 1/1 | full |  |
| coroutine.noop | support-03 | 0/0 | heading |  |
| coroutine.promise.noop | support-03 | 1/1 | full |  |
| coroutine.handle.noop | support-03 | 0/0 | heading |  |
| coroutine.handle.noop.general | support-03 | 0/0 | full |  |
| coroutine.handle.noop.conv | support-03 | 1/1 | full |  |
| coroutine.handle.noop.observers | support-03 | 2/2 | full |  |
| coroutine.handle.noop.resumption | support-03 | 2/2 | full |  |
| coroutine.handle.noop.promise | support-03 | 1/1 | full |  |
| coroutine.handle.noop.address | support-03 | 2/2 | full |  |
| coroutine.noop.coroutine | support-03 | 2/2 | full |  |
| coroutine.trivial.awaitables | support-03 | 1/1 | full |  |
| support.runtime | support-03 | 0/0 | heading |  |
| support.runtime.general | support-03 | 3/3 | full |  |
| cstdarg.syn | support-03 | 1/1 | full |  |
| csetjmp.syn | support-03 | 2/2 | full |  |
| csignal.syn | support-03 | 1/1 | full |  |
| support.signal | support-03 | 4/4 | full |  |
| support.c.headers | support-03 | 0/0 | heading |  |
| support.c.headers.general | support-03 | 1/1 | full |  |
| complex.h.syn | support-03 | 2/2 | full |  |
| iso646.h.syn | support-03 | 1/1 | full |  |
| stdalign.h.syn | support-03 | 1/1 | full |  |
| stdbool.h.syn | support-03 | 1/1 | full |  |
| tgmath.h.syn | support-03 | 3/3 | full |  |
| support.c.headers.other | support-03 | 2/2 | full |  |
| concepts | concepts-01 | 0/0 | full | Clause heading only. The listed declarations are shared infrastructure: `Lang` holds oracles for facts owned by other clauses (convertibility, common_reference_t/common_type_t, is_constructible, overload resolution for operators, swap and invoke); they are parameters, not derived from a core-language model. |
| concepts.general | concepts-01 | 2/2 | full |  |
| concepts.equality | concepts-01 | 8/8 | full | Expressions are modeled abstractly (operand tree plus an input/output relation), not as C++ expressions with real evaluation; /6's 'unspecified extent of validation' is an implementation parameter. |
| concepts.syn | concepts-01 | 0/0 | full |  |
| concepts.lang | concepts-01 | 0/0 | heading | Heading only. |
| concepts.lang.general | concepts-01 | 1/1 | full |  |
| concept.same | concepts-01 | 1/1 | full |  |
| concept.derived | concepts-01 | 1/1 | full | The note's characterization is proved relative to `DerivedFacts`, an assumed interface to [class.derived]/[conv.ptr], not derived from a class model. |
| concept.convertible | concepts-01 | 2/2 | full | The function `f`/`test` of /1 is modeled as two evaluations on abstract values; implicit vs explicit conversion validity are `Lang` oracles. |
| concept.commonref | concepts-01 | 3/3 | full | `common_reference_t` itself is an oracle ([meta.trans.other]); the /3 note is captured by the `BasicCommonReference` structure the oracle is built from, congruence of the concept in the oracle, and a check that a user specialization changes satisfaction. |
| concept.common | concepts-01 | 3/3 | full | `common_type_t` itself is an oracle ([meta.trans.other]); the /3 note is captured by the `CommonTypeSpecialization` structure the oracle is built from, congruence of the concept in its oracles, and a check that a user specialization changes satisfaction. |
| concepts.arithmetic | concepts-01 | 2/2 | full |  |
| concept.assignable | concepts-01 | 2/2 | full |  |
| concept.swappable | concepts-01 | 5/5 | full | Overload resolution for bullet 2.1 is the oracle `Lang.adlSwap`; `ranges::swap_ranges` semantics ([alg.swap]) are not modeled, only its selection and noexcept; the /5 example is checked on a hand-written toy program, not on parsed C++. |
| concept.destructible | concepts-01 | 2/2 | full |  |
| concept.constructible | concepts-01 | 1/1 | full |  |
| concept.default.init | concepts-01 | 1/1 | full | Well-formedness of `T t;` and `T{}` are oracles. |
| concept.moveconstructible | concepts-01 | 1/1 | full |  |
| concept.copyconstructible | concepts-01 | 1/1 | full |  |
| concepts.compare | concepts-01 | 0/0 | heading | Heading only. |
| concepts.compare.general | concepts-01 | 2/2 | full |  |
| concept.booleantestable | concepts-01 | 8/8 | full | Name lookup results and per-parameter facts (conversion sequence exists, deduction succeeds) are inputs of the model rather than computed; the /6 note is proved only for non-template candidates; /8 is checked for bool and pointer-like values, not for true_type or bitset<N>::reference. |
| concept.comparisoncommontype | concepts-01 | 1/1 | full |  |
| concept.equalitycomparable | concepts-01 | 4/4 | full | `t2`/`u2` (distinct equal objects) are identified with `t`/`u` at the level of abstract values. |
| concept.totallyordered | concepts-01 | 2/2 | full | The semantic requirements of partially-ordered-with live in [cmp.concept] (outside this unit); only its syntactic definition is included. Operators are total functions on the domain values. |
| concepts.object | concepts-01 | 3/3 | full | /2-/3 are notes; they are illustrated by checks on the toy program only. |
| concepts.callable | concepts-01 | 0/0 | heading | Heading only. |
| concepts.callable.general | concepts-01 | 1/1 | full |  |
| concept.invocable | concepts-01 | 2/2 | full | `invoke` validity is the oracle `Lang.invokeResult` ([func.require]). |
| concept.regularinvocable | concepts-01 | 3/3 | full |  |
| concept.predicate | concepts-01 | 0/0 | full |  |
| concept.relation | concepts-01 | 0/0 | full |  |
| concept.equiv | concepts-01 | 1/1 | full | 'Imposes an equivalence relation on its arguments' is read as: on the disjoint union of the value sets of T and U. |
| concept.strictweakorder | concepts-01 | 3/3 | full | Same reading of 'its arguments' as for [concept.equiv]; the /3 note is fully proved (quotient construction). |
| diagnostics | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| diagnostics.general | diagnostics-01 | 2/2 | full |  |
| std.exceptions | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| std.exceptions.general | diagnostics-01 | 3/3 | full | 'Preventable in theory' / 'cannot be easily predicted' are rendered only as the detectability classification. |
| stdexcept.syn | diagnostics-01 | 0/0 | full |  |
| logic.error | diagnostics-01 | 3/3 | full |  |
| domain.error | diagnostics-01 | 3/3 | full | What constitutes a 'domain error' is not defined by the draft; only the class, its base and its constructors are modeled. |
| invalid.argument | diagnostics-01 | 3/3 | full | What constitutes an 'invalid argument' is not defined by the draft; only the class, its base and its constructors are modeled. |
| length.error | diagnostics-01 | 3/3 | full |  |
| out.of.range | diagnostics-01 | 3/3 | full |  |
| runtime.error | diagnostics-01 | 3/3 | full |  |
| range.error | diagnostics-01 | 3/3 | full | 'Range errors in internal computations' is not given a formal condition (the draft gives none). |
| overflow.error | diagnostics-01 | 3/3 | full | 'Arithmetic overflow error' is not given a formal condition (the draft gives none). |
| underflow.error | diagnostics-01 | 3/3 | full | 'Arithmetic underflow error' is not given a formal condition (the draft gives none). |
| assertions | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| assertions.general | diagnostics-01 | 1/1 | full |  |
| cassert.syn | diagnostics-01 | 0/0 | full |  |
| assertions.assert | diagnostics-01 | 5/5 | full | Whether __VA_ARGS__ is a well-formed assignment-expression is an input (it belongs to [expr]); the diagnostic format is an implementation parameter. |
| errno | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| errno.general | diagnostics-01 | 1/1 | full | The remaining contents of POSIX <errno.h> are delegated to POSIX (parameter PosixErrno). |
| cerrno.syn | diagnostics-01 | 1/1 | full | The meaning of each macro is defined by POSIX and is a parameter. |
| syserr | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| syserr.general | diagnostics-01 | 2/2 | full | The recommended practice (a 'should') is formalized as the property FollowsRecommendedPractice, which state-independent components satisfy; no requirement follows from it. |
| system.error.syn | diagnostics-01 | 2/2 | full |  |
| syserr.errcat | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| syserr.errcat.overview | diagnostics-01 | 1/1 | full |  |
| syserr.errcat.virtuals | diagnostics-01 | 5/5 | full | The encodings of name() (ordinary literal encoding) and message() (multibyte, execution character set) are not modeled: strings are character sequences. |
| syserr.errcat.nonvirtuals | diagnostics-01 | 2/2 | full |  |
| syserr.errcat.derived | diagnostics-01 | 4/4 | full | The requirements are the fields of ErrorCategory; 'corresponds to ev' and 'is considered equivalent' are left to the program-defined class, as in the draft. |
| syserr.errcat.objects | diagnostics-01 | 4/4 | full |  |
| syserr.errcode | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| syserr.errcode.overview | diagnostics-01 | 1/1 | full |  |
| syserr.errcode.constructors | diagnostics-01 | 4/4 | full |  |
| syserr.errcode.modifiers | diagnostics-01 | 5/5 | full |  |
| syserr.errcode.observers | diagnostics-01 | 5/5 | full |  |
| syserr.errcode.nonmembers | diagnostics-01 | 2/2 | full | operator<< is modeled as the characters inserted with default stream formatting state; stream width/flags/failure states ([ostream.formatted]) and charT other than char are not modeled. |
| syserr.fmt | diagnostics-01 | 6/6 | full | Transcoding, escaping ([format.string.escaped]) and estimated width are parameters (Unicode / implementation-defined / other subclauses). No general parse/unparse round-trip theorem is proved (checked on examples only). |
| syserr.errcondition | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| syserr.errcondition.overview | diagnostics-01 | 1/1 | full |  |
| syserr.errcondition.constructors | diagnostics-01 | 4/4 | full |  |
| syserr.errcondition.modifiers | diagnostics-01 | 5/5 | full |  |
| syserr.errcondition.observers | diagnostics-01 | 4/4 | full |  |
| syserr.errcondition.nonmembers | diagnostics-01 | 1/1 | full |  |
| syserr.compare | diagnostics-01 | 5/5 | full |  |
| syserr.hash | diagnostics-01 | 1/1 | full |  |
| syserr.syserr | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| syserr.syserr.overview | diagnostics-01 | 1/2 | partial | Paragraph 2 is a note (encouragement to throw bad_alloc for out-of-memory), non-normative and not formalized. |
| syserr.syserr.members | diagnostics-01 | 8/8 | full | 'Incorporating the arguments supplied in the constructor' (paragraph 8) is captured only as NTBS-ness plus the find postconditions. |
| stacktrace | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| stacktrace.general | diagnostics-01 | 3/3 | full | The draft gives no criterion for 'approximate representation' (paragraph 3); the weakest reading consistent with the words (the represented evaluations form a subsequence of the invocation sequence, empty entries carry no information) is defined and related to the exact ideal. |
| stacktrace.syn | diagnostics-01 | 0/0 | full | The typedef-names stacktrace and pmr::stacktrace are instances of BasicStacktrace at particular allocator types and have no separate declaration. |
| stacktrace.entry | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| stacktrace.entry.overview | diagnostics-01 | 1/1 | full | 'models regular' is inherent in the value model (copies are equal) and not stated as a separate concept definition. |
| stacktrace.entry.cons | diagnostics-01 | 1/1 | full |  |
| stacktrace.entry.obs | diagnostics-01 | 3/3 | full |  |
| stacktrace.entry.query | diagnostics-01 | 7/7 | full | The note's required shape (other errors -> no-information value, no throw; only bad_alloc thrown) is given by queryOutcome; source_file/source_line are proved to have that shape, description() only through descriptionWith since the implementation's handling of other errors is an unspecified implementation parameter. |
| stacktrace.entry.cmp | diagnostics-01 | 1/1 | full |  |
| stacktrace.basic | diagnostics-01 | 0/0 | heading | Container heading only; its content is in the subclauses below. |
| stacktrace.basic.overview | diagnostics-01 | 1/1 | full |  |
| stacktrace.basic.cons | diagnostics-01 | 10/10 | full | Allocator selection for the copy/move operations follows [container.alloc.reqmts] and is a parameter of copyWith. |
| stacktrace.basic.obs | diagnostics-01 | 14/14 | full |  |
| stacktrace.basic.cmp | diagnostics-01 | 2/2 | full |  |
| stacktrace.basic.mod | diagnostics-01 | 1/1 | full |  |
| stacktrace.basic.nonmem | diagnostics-01 | 6/6 | full | The actual text of to_string is unspecified (an implementation parameter); the recommended practice is a predicate on that parameter with a reference instance. Stream state is modeled only as the written characters and the good flag. |
| stacktrace.format | diagnostics-01 | 4/4 | full |  |
| stacktrace.basic.hash | diagnostics-01 | 1/1 | full |  |
| debugging | diagnostics-02 | 0/0 | heading |  |
| debugging.general | diagnostics-02 | 1/1 | full | The paragraph is a scope statement with no normative rule; it is captured as data (Scope: header, facilities = the header synopsis, capabilities = introspect and interact) with theorems tying each facility to its capabilities and return type, and the note as a Tracer/Handoff model from which an Implementation is derived. |
| debugging.syn | diagnostics-02 | 0/0 | full |  |
| debugging.utility | diagnostics-02 | 5/5 | full | Semantics of breakpoint (/1) and the default is_debugger_present (/4) are implementation-defined and appear as Implementation parameters; the intent described in the notes is only illustrated by Sample.impl. 'Valid as a redeclaration of the header declaration' ([dcl.fct.def.replace]) is a Boolean input, not derived. |
| mem | memory-01 | 0/0 | heading |  |
| mem.general | memory-01 | 2/2 | full |  |
| memory | memory-01 | 0/0 | heading |  |
| memory.general | memory-01 | 1/1 | full |  |
| memory.syn | memory-01 | 3/3 | full | Synopsis declarations are recorded as data (section, namespace, name, kind, template-ness, freestanding status, exposition-only) rather than with full C++ parameter/return types; the signatures of entities in this unit appear in their specifications. |
| pointer.traits | memory-01 | 0/0 | heading |  |
| pointer.traits.general | memory-01 | 1/1 | full |  |
| pointer.traits.types | memory-01 | 6/6 | full | Validity of qualified-ids ([temp.deduct]) is a parameter (TypeEnv); only type template arguments are modelled for the SomePointer<T, Args> form, as the draft requires. |
| pointer.traits.functions | memory-01 | 4/4 | full |  |
| pointer.traits.optmem | memory-01 | 3/3 | full |  |
| pointer.conversion | memory-01 | 3/3 | full |  |
| ptr.align | memory-01 | 13/13 | full | Paragraph 9 is a note; it is formalized as a model of code generation (AssumptionScope, Optimization) and of the call not verifying the assumption (assumeAlignedResponse, relyingOpBehavior), with an example generator. The "similar types" relation of [conv.qual] is given as a minimal local definition (similarTypes, over a verified structural type equality in TypeEq.lean), not a full treatment of qualification conversions. |
| obj.lifetime | memory-01 | 10/10 | full | The object model is abstract (objects as address/type/value records); bit_cast value determination and reachability ([basic.compound]) are parameters; cv-overloads are specified once. |
| allocator.tag | memory-01 | 1/1 | full |  |
| allocator.uses | memory-01 | 0/0 | heading |  |
| allocator.uses.trait | memory-01 | 1/1 | full | Cpp17BinaryTypeTrait requirements ([meta.rqmts]) are not restated; is_convertible_v is a parameter. |
| allocator.uses.construction | memory-01 | 24/24 | full | Value categories/perfect forwarding and noexcept are abstracted (arguments are opaque values classified by an oracle); is_constructible_v and uses_allocator_v are parameters; tuples of references are modelled as argument lists. |
| allocator.traits | memory-01 | 0/0 | heading |  |
| allocator.traits.general | memory-01 | 1/1 | full |  |
| allocator.traits.types | memory-01 | 11/11 | full | make_unsigned_t is modelled only for integer fundamental types (not enumerations); propagate_*/is_always_equal are symbolic true_type/false_type/named types. |
| allocator.traits.members | memory-01 | 9/9 | full | constexpr-ness is not modelled; "well-formed expression" tests are Option-valued members. |
| allocator.traits.other | memory-01 | 1/1 | full |  |
| default.allocator | memory-01 | 0/0 | heading |  |
| default.allocator.general | memory-01 | 2/2 | full | The allocator completeness requirements are restated minimally (Completeness, MeetsAllocatorCompleteness) since [allocator.requirements.completeness] is outside this unit; completeness of types is an oracle with the draft's basic facts as fields. The special members of the synopsis are specified as the stateless ones (noexcept, identity on a subsingleton state); constexpr-ness is not modelled. |
| allocator.members | memory-01 | 12/12 | full | Paragraph 1: freedom from data races is recorded only as the set of member functions it applies to (no thread model); the single-total-order rule is formalized as storageHistoryOk. ::operator new/delete are modelled as call counters. |
| allocator.globals | memory-01 | 1/1 | full |  |
| specialized.addressof | memory-01 | 2/2 | full | "Constant subexpression" is modelled on a minimal expression type. |
| c.malloc | memory-01 | 9/9 | full | ISO C semantics are a parameter (CLibrary), with the C++ additions as constraints; "suitable created object" is captured only as objects created in the returned region at the returned address. |
| ptrtag | memory-01 | 0/0 | heading |  |
| ptrtag.bits | memory-01 | 7/7 | full | Pointers are modelled as addresses; invalid-pointer operations are an abstract parameter. |
| ptrtag.pair | memory-01 | 0/0 | heading |  |
| ptrtag.pair.general | memory-01 | 5/5 | full | The `copyable` concept is a Boolean parameter in the layout requirement. |
| ptrtag.pair.cons | memory-01 | 5/5 | full |  |
| ptrtag.pair.overalign | memory-01 | 4/4 | full |  |
| ptrtag.pair.tagops | memory-01 | 3/3 | full | reinterpret_cast/static_cast between pointer/tag types of different specializations are identities on the address/underlying-value model. |
| ptrtag.pair.accessors | memory-01 | 2/2 | full |  |
| ptrtag.pair.swap | memory-01 | 1/1 | full |  |
| ptrtag.pair.comp | memory-01 | 4/4 | full | The recommended practice for <=> (compare bit representations) is checked on examples of the typical implementation rather than proved in general; the comparison category type is Lean Ordering. |
| ptrtag.pair.get | memory-01 | 2/2 | full |  |
| smartptr | memory-01 | 0/0 | heading |  |
| unique.ptr | memory-02 | 0/0 | full | No numbered paragraphs; the label only groups its subclauses. |
| unique.ptr.general | memory-02 | 5/5 | full |  |
| unique.ptr.dltr | memory-02 | 0/0 | full | No numbered paragraphs; content is in the nested subclauses. |
| unique.ptr.dltr.general | memory-02 | 2/2 | full |  |
| unique.ptr.dltr.dflt | memory-02 | 4/4 | full |  |
| unique.ptr.dltr.dflt1 | memory-02 | 5/5 | full |  |
| unique.ptr.single | memory-02 | 0/0 | full | No numbered paragraphs; content is in the nested subclauses. |
| unique.ptr.single.general | memory-02 | 5/5 | full | The content of [allocator.requirements.general] (that the four pointer types meet Cpp17NullablePointer) is a parameter, `IsAllocatorPointer`; the Cpp17Destructible and Cpp17NullablePointer requirements of /3, /4 remain obligations on `ReqEnv` because their tables belong to [utility.arg.requirements] and [nullablepointer.requirements]. |
| unique.ptr.single.ctor | memory-02 | 22/22 | full | Type-system facts (is_constructible, convertibility, template argument deduction failure of /13, /16) are parameters of TypeEnv; the /14 example is checked only at the level of overload selection for the deleter parameter. |
| unique.ptr.single.dtor | memory-02 | 2/2 | full |  |
| unique.ptr.single.asgn | memory-02 | 13/13 | full |  |
| unique.ptr.single.observers | memory-02 | 10/10 | full | noexcept(noexcept(*declval<pointer>())) of operator* is a TypeEnv parameter (`derefNoexcept`); completeness of class types and the member named by `u->m` are parameters of `TypeEnv.isComplete` and of `ArrowUse.member`. |
| unique.ptr.single.modifiers | memory-02 | 7/7 | full |  |
| unique.ptr.runtime | memory-02 | 0/0 | full | No numbered paragraphs; content is in the nested subclauses. |
| unique.ptr.runtime.general | memory-02 | 3/3 | full |  |
| unique.ptr.runtime.ctor | memory-02 | 6/6 | full |  |
| unique.ptr.runtime.asgn | memory-02 | 2/2 | full |  |
| unique.ptr.runtime.observers | memory-02 | 2/2 | full |  |
| unique.ptr.runtime.modifiers | memory-02 | 3/3 | full |  |
| unique.ptr.create | memory-02 | 10/10 | full | Failure of the new-expression (bad_alloc or a throwing initializer, [expr.new]) is not modeled; allocation always succeeds at an implementation-chosen fresh address. |
| unique.ptr.special | memory-02 | 18/18 | full | The meaning of ==, less<CT> and compare_three_way on pointer values are parameters; 'less<CT> is a function object type' is checked through TypeEnv. |
| unique.ptr.io | memory-02 | 3/3 | full | basic_ostream is abstract: the stream state and the meaning of os << pointer are parameters. |
| util.sharedptr | memory-03 | 0/0 | full | Section heading only (no numbered paragraphs): the abstract state shared by [util.smartptr] is the World model (ownership groups, release/retire/erase actions, smart-pointer objects, well-formedness). |
| util.smartptr.weak.bad | memory-03 | 2/2 | full |  |
| util.smartptr.shared | memory-03 | 0/0 | full | Heading and synopsis only: the members are specified in the subclauses below; the synopsis entries are the signatures under CppStd.Memory.Part03.SharedPtr, CppStd.Memory.Part03.WeakPtr, CppStd.Memory.Part03.Compare, CppStd.Memory.Part03.Spec, CppStd.Memory.Part03.GetDeleter and CppStd.Memory.Part03.SharedPtrIO. |
| util.smartptr.shared.general | memory-03 | 6/6 | full |  |
| util.smartptr.shared.const | memory-03 | 29/29 | full | The (Y*, D, A) overloads (/9-/13) are modelled by ctorOwnsAllocA over a CppAllocator with an explicit heap: the Cpp17Allocator requirements ([allocator.requirements.general]) are the fields of CppAllocator.Requirements, 'shall use a copy of a to allocate memory for internal use' is the allocation through `copy a` (equal to `a`, so the block can be released through either), with ctorOwnsAlloc as its world-level projection. /29's reference-type deleter D is distinguished (sharedDeleter, deleterAfter, CtorUniqueConstraintWith: no is_move_constructible_v<D> needed). Not modelled: the deallocation of the control block's memory when the group is retired (the World records no heap), and the fact that the stored deleter's type is reference_wrapper<D> rather than D (Deleter.dtype names the user's deleter type in both cases). |
| util.smartptr.shared.dest | memory-03 | 2/2 | full |  |
| util.smartptr.shared.assign | memory-03 | 7/7 | full | The remark /5 (implementation may avoid the temporary) is captured by assignCopy_viaTemporary: the literal temporary-plus-swap reading agrees with the direct assignment on value, events, control blocks and counts. |
| util.smartptr.shared.mod | memory-03 | 5/5 | full |  |
| util.smartptr.shared.obs | memory-03 | 22/22 | full | The multi-threaded remarks on use_count() (/13-/14: approximate results under concurrent access) are captured only as the sequential count; the 'unspecified whether declared' remarks (/4, /7, /11) are modelled as the implementation-choice record ObserverDeclarations. |
| util.smartptr.shared.create | memory-03 | 29/29 | full | The example paragraphs (/11, /14, /17, /20, /23, /26, /29) are turned into checks of makeShared/makeArray with concrete initializer shapes; the recommendation of 'no more than one memory allocation' (/7, first bullet) is not modelled (the model records no allocation events). |
| util.smartptr.shared.cmp | memory-03 | 5/5 | full |  |
| util.smartptr.shared.spec | memory-03 | 1/1 | full |  |
| util.smartptr.shared.cast | memory-03 | 13/13 | full | The cast conversion itself (static_cast<T*>(U*> well-formed, dynamic_cast result) is a parameter of each specification; the undefined behaviour of the seemingly equivalent shared_ptr<T>(cast(r.get())) construction in the notes (/3, /6, /9, /13) is captured by naiveCast_doubleDelete. |
| util.smartptr.getdeleter | memory-03 | 1/1 | full |  |
| util.smartptr.shared.io | memory-03 | 2/2 | full | The ostream is abstract: operator<< is modelled as the value written, get(). |
| util.smartptr.weak | memory-03 | 0/0 | full | Heading and synopsis only; members are specified in the subclauses below (WeakPtr reuses SharedPtr.ptrAt/useCount for its stored pointer and use_count). |
| util.smartptr.weak.general | memory-03 | 2/2 | full |  |
| util.smartptr.weak.const | memory-03 | 8/8 | full |  |
| util.smartptr.weak.dest | memory-03 | 1/1 | full |  |
| util.smartptr.weak.assign | memory-03 | 5/5 | full | The remark /3 (implementation may avoid the temporary) is captured by WeakPtr.assignCopy_viaTemporary: the temporary-plus-swap reading agrees with the direct assignment on value, events, control blocks and counts. |
| util.smartptr.weak.mod | memory-03 | 2/2 | full |  |
| util.smartptr.weak.obs | memory-03 | 7/7 | full | Atomicity of lock() (/3) is not modelled; lock is a single state step. |
| util.smartptr.weak.spec | memory-03 | 1/1 | full |  |
| util.smartptr.ownerless | memory-03 | 2/2 | full |  |
| util.smartptr.owner.hash | memory-03 | 3/3 | full |  |
| util.smartptr.owner.equal | memory-03 | 3/3 | full |  |
| util.smartptr.enab | memory-03 | 8/8 | full |  |
| util.smartptr.hash | memory-03 | 2/2 | full | The unique_ptr hash of /1 (enabled iff hash<unique_ptr::pointer> is enabled) is not modelled; only its shared_ptr part (/2) and the weak_ptr consistency with hash<shared_ptr> are. |
| smartptr.adapt | memory-03 | 0/0 | full | Heading only: the Smart/Storage model of a smart pointer adapted by out_ptr_t/inout_ptr_t is declared here. |
| out.ptr.t | memory-03 | 17/17 | full | Program-defined specializations (/4) are the Specialization/specializationConformance exemption and the race remark (/5) is conversionRaceBehavior over the Member-accessing conversion functions (AdaptSpec.lean). The Pointer*/void** operators are Views (lenses) on the exposition-only `p` with the stated constraints, preconditions, initial value, modification and outside-lifetime behaviour; the destructor forms (/8-/9) are DtorForm/outPtrDestroyForm over static_cast<SP>. Not modelled: the type-level identity of `void**` versus `Pointer*` (both are the same lens on the modelled storage). |
| out.ptr | memory-03 | 2/2 | full |  |
| inout.ptr.t | memory-03 | 19/19 | full | Program-defined specializations (/4) and the race remark (/5) are modelled as for out_ptr_t (AdaptSpec.lean). The destructor forms (/9-/11) are InoutDtorForm/inoutPtrDestroyForm with releaseStatement (/10); s.release() now sets get() == nullptr ([unique.ptr.single.mod]/6) and the two implementation strategies (/7) are proved to leave the same end state (inoutPtr_strategy_independent). Not modelled: the type-level identity of `void**` versus `Pointer*`, and the raw-pointer form of /11 only assigns the pointer value (no ownership notion). |
| inout.ptr | memory-03 | 2/2 | full |  |
| mem.composite.types | memory-04 | 0/0 | heading | Heading only: no paragraphs, tables or code in this subclause itself. |
| indirect | memory-04 | 0/0 | full | Heading only: no paragraphs; content is in the nested subclauses. |
| indirect.general | memory-04 | 8/8 | full | /1 "may become valueless only after it has been moved from" is shown per operation (constructors and assignments yield valueless results only from valueless or moved-from sources), not as one global invariant over all programs. /7 Cpp17Allocator is an abstract predicate parameter (owned by [allocator.requirements]). |
| indirect.syn | memory-04 | 0/0 | full | constexpr is not modelled. The comparison operator templates and hash specialization are given by their semantics (Indirect.eq/cmp/eqT/cmpT/hash) rather than as IndirectMember signatures. |
| indirect.ctor | memory-04 | 28/28 | full | /1 (the Throws element applies to all functions) is captured through /2 theorems for every constructor (ctorArgs_error, ctorCopyWith_error, ctorAllocMove_error, ctors_noThrow). Mandates that T is complete for copy/move construction are in IndirectMember.mandates. Type traits (is_constructible etc.) are abstract parameters of TypeEnv. |
| indirect.dtor | memory-04 | 2/2 | full |  |
| indirect.assign | memory-04 | 12/12 | full | Whether assigning to the owned object throws is delegated to the Model parameter. |
| indirect.obs | memory-04 | 8/8 | full |  |
| indirect.swap | memory-04 | 3/3 | full |  |
| indirect.relops | memory-04 | 3/3 | full | synth-three-way ([expos.only.entity]) is a parameter; a local synthThreeWay from < is provided. noexcept(noexcept(*lhs == *rhs)) is not modelled. |
| indirect.comp.with.t | memory-04 | 3/3 | full | noexcept(noexcept(*lhs == rhs)) is not modelled. |
| indirect.hash | memory-04 | 1/1 | full | "The member functions are not guaranteed to be noexcept" has no positive content to state. |
| polymorphic | memory-04 | 0/0 | full | Heading only: no paragraphs; content is in the nested subclauses. |
| polymorphic.general | memory-04 | 8/8 | full | Same as indirect.general: /1 valueless-only-after-move is shown per operation, not as a global invariant; /7 Cpp17Allocator is an abstract parameter. |
| polymorphic.syn | memory-04 | 0/0 | full | constexpr is not modelled; the default template argument allocator<T> is not recorded. |
| polymorphic.ctor | memory-04 | 23/23 | full | /1 captured through the /2 theorems for every constructor. /10-11 implementation freedom (take ownership vs construct) is the MoveChoice parameter; std::terminate on an exception escaping the noexcept move constructor is only noted. Type traits and derived_from are abstract parameters of TypeEnv. |
| polymorphic.dtor | memory-04 | 2/2 | full |  |
| polymorphic.assign | memory-04 | 8/8 | full |  |
| polymorphic.obs | memory-04 | 6/6 | full |  |
| polymorphic.swap | memory-04 | 3/3 | full |  |
| mem.res | memory-05 | 0/0 | full | Introduction (overview of memory resources and the alignment/power-of-two vocabulary) has no numbered paragraphs; the vocabulary is formalized as the parameters of the class model. |
| mem.res.syn | memory-05 | 0/0 | full | Header synopsis: the signatures of the abstract class are the fields of MemoryResourceClass and the public member functions. |
| mem.res.class | memory-05 | 0/0 | full | Class synopsis: the abstract state machine of memory_resource is MemoryResourceClass; the exposition-only class AnyResource is an abbreviation. |
| mem.res.class.general | memory-05 | 1/1 | full |  |
| mem.res.public | memory-05 | 6/6 | full |  |
| mem.res.private | memory-05 | 7/7 | full |  |
| mem.res.eq | memory-05 | 1/1 | full |  |
| mem.poly.allocator.class | memory-05 | 0/0 | full | Class synopsis: the state is the memory_resource pointer; the core-language notions sizeof/alignof/max_align_t/size_t max are the TypeLayout parameters. |
| mem.poly.allocator.class.general | memory-05 | 2/2 | full |  |
| mem.poly.allocator.ctor | memory-05 | 6/6 | full |  |
| mem.poly.allocator.mem | memory-05 | 20/20 | full | Uses-allocator construction itself ([allocator.uses.construction]) and the core-language constructors of T are parameters (ConstructorOps); type identity for the identity pointer conversion is a parameter (TypeIdentity). The draft range contains no remarks on arrays of unbounded bound or over-aligned types. |
| mem.poly.allocator.eq | memory-05 | 1/1 | full |  |
| mem.res.global | memory-05 | 7/7 | full | The thread-safety guarantee is stated as a linearizability-style relation on call histories and proved for sequential histories; the concurrent case is assumed, not derived from an execution model. |
| mem.res.pool | memory-05 | 0/0 | full | Introduction to the pool resource classes (overview of pooling, synchronized vs unsynchronized) has no numbered paragraphs; the shared behaviour is formalized under the following subclauses, the synchronization difference is not modeled. |
| mem.res.pool.overview | memory-05 | 2/2 | full | The unspecified block-size granularity (a size_t multiple of a power of two) is a parameter (PoolConfig.blockSizes); the 'memory used increases monotonically' remark is not stated. |
| mem.res.pool.options | memory-05 | 3/3 | full |  |
| mem.res.pool.ctor | memory-05 | 4/4 | full | The difference between synchronized_pool_resource and unsynchronized_pool_resource (internal locking) is not modeled: both are the same PoolResourceState, as the draft specifies their behaviour identically. |
| mem.res.pool.mem | memory-05 | 9/9 | full |  |
| mem.res.monotonic.buffer | memory-05 | 0/0 | full | Introduction to monotonic_buffer_resource (overview of the single-upstream, forward-marching allocation model) has no numbered paragraphs; the behaviour is formalized under the following subclauses. |
| mem.res.monotonic.buffer.general | memory-05 | 1/1 | full |  |
| mem.res.monotonic.buffer.ctor | memory-05 | 5/5 | full |  |
| mem.res.monotonic.buffer.mem | memory-05 | 10/10 | full |  |
| allocator.adaptor | memory-05 | 0/0 | full | Introduction (overview and the scoped_allocator_adaptor model) has no numbered paragraphs; the class is modeled by ScopedAdaptor with an AllocNode describing the nesting of outer and inner allocators. |
| allocator.adaptor.syn | memory-05 | 1/1 | full | The exposition-only scoped_allocator_wrapper class is represented by AllocNode and the recursion limit by AllocNode.single_recursion. |
| allocator.adaptor.types | memory-05 | 5/5 | full | The member types of a plain allocator's allocator_traits are a parameter (TraitsTypes), as types are not part of AllocatorTraits. |
| allocator.adaptor.cnstr | memory-05 | 9/9 | full |  |
| allocator.adaptor.members | memory-05 | 11/11 | full | uses-allocator construction remains abstracted into the usesArgs parameter of construct; the hinted allocate overload of the outer allocator is a parameter. |
| scoped.adaptor.operators | memory-05 | 1/1 | full |  |
| meta | meta-01 | 0/0 | heading |  |
| meta.general | meta-01 | 1/1 | full |  |
| intseq | meta-01 | 0/0 | heading |  |
| intseq.general | meta-01 | 1/1 | full | Template argument deduction and pack expansion are modelled only for the single parameter form integer_sequence<T, I...>; the general rules belong to [temp.deduct] and [temp.variadic]. |
| intseq.intseq | meta-01 | 1/1 | full |  |
| intseq.make | meta-01 | 2/2 | full |  |
| intseq.binding | meta-01 | 3/3 | full | The structured-binding protocol itself ([dcl.struct.bind]) is modelled only as far as needed to relate tuple_size, tuple_element and get. |
| type.traits | meta-02 | 0/0 | full | Section heading only: no numbered paragraphs; its content is the subclauses below. |
| type.traits.general | meta-02 | 2/2 | full | /2 signal-safety is captured as a purity property of trait evaluation (dependence on the oracle and the type argument only), not as a model of signal handlers. |
| meta.rqmts | meta-02 | 5/5 | full | The C++ notions DefaultConstructible/CopyConstructible are modelled by Nonempty/id fields of the requirement records; /5 is a relation between the trait's value functions on two environments rather than a model of hypothetical completion. |
| meta.type.synop | meta-02 | 0/0 | full | Heading with the <type_traits> synopsis (no numbered paragraphs); every class template/alias of the synopsis is listed in synopsisEntries with its subclause. |
| meta.help | meta-02 | 1/1 | full |  |
| meta.unary | meta-02 | 0/0 | heading | Section heading only: no numbered paragraphs. |
| meta.unary.general | meta-02 | 2/2 | full |  |
| meta.unary.cat | meta-02 | 3/3 | full | The category of class types (union vs class) and the kind of a member pointer are taken from TypeEnv and the member type; std::meta::info is treated as a fundamental type with category .reflection ([basic.fundamental]). |
| meta.unary.comp | meta-02 | 2/2 | full | The _v variable templates are the .value projections of the trait records; the composite traits agree with CppType.isObjectType/isScalar of CppStd.Core (isObject_agrees, isScalar_agrees). |
| meta.unary.prop | meta-02 | 10/10 | full | Expression well-formedness, noexcept and triviality are supplied by the Lang oracle (wf/noThrow/trivial on the unevaluated statements of Basic.lean); class facts (trivially copyable, standard-layout, empty via a depth-bounded recursion on bases, polymorphic, abstract, aggregate, structural, implicit lifetime, unique object representations, virtual/trivial destructor) are fields of ClassInfo in TypeEnv; T(-1) < T(0) for is_signed/is_unsigned is computed from Implementation and SignFacts; the /5 convention that declval<T>() is a trivial non-odr-use call is not modelled as an oracle property (see DeclvalConvention in Rel.lean for [meta.rel]/4). is_empty is defined with an explicit depth argument rather than by well-founded recursion on the base graph. |
| meta.unary.prop.query | meta-02 | 4/4 | full | alignof values of fundamental types and class alignments are oracle fields (Lang.alignOf, ClassInfo.alignment); rank and extent are computed from the type. |
| meta.rel | meta-02 | 6/6 | full | is_base_of/is_virtual_base_of search the base graph up to TypeEnv.depth; layout compatibility and pointer-interconvertibility are oracle fields; INVOKE well-formedness and the type of COND-RES are oracle queries; the /5 example is checked with #guard on a concrete environment. |
| meta.trans | meta-02 | 0/0 | heading | Section heading only: no numbered paragraphs. |
| meta.trans.general | meta-02 | 2/2 | full |  |
| meta.trans.cv | meta-02 | 1/1 | full |  |
| meta.trans.ref | meta-02 | 1/1 | full | Reference collapsing and the [defns.referenceable] guard are modelled by collapse/addRef in Transforms.lean. |
| meta.trans.sign | meta-02 | 1/1 | full | The signed/unsigned integer type of smallest rank with the same width is found by searching the standard integer types in rank order; extended integer types are handled through Fundamental.extSigned/extUnsigned. |
| meta.trans.arr | meta-02 | 3/3 | full |  |
| meta.trans.ptr | meta-02 | 1/1 | full |  |
| meta.trans.other | meta-02 | 8/8 | full | The type of `false ? declval<D1>() : declval<D2>()` and of COND-RES are oracle queries (Lang.typeOf); COMMON-REF uses a fuel bound of 2 (bullet 2 refers to bullet 1, bullet 4 to bullet 3); decay idempotence (used to show common_type yields decayed types) assumes the oracle produces no reference-to-reference types (Lang.normalTypes); basic_common_reference has no member type unless specialized; the /9 basic_common_reference specialization rules are not modelled beyond CommonTypeSpecialization for common_type. |
| meta.logical | meta-02 | 12/12 | full | Arguments are LogicalArg records whose ::value is a Thunk, which makes the short-circuiting requirement (/2, /8) a definitional property; 'public and unambiguous base' and 'member names not hidden' are captured as Prop fields. |
| meta.member | meta-02 | 5/5 | full | Pointer-interconvertibility of objects with the s.*m subobject and correspondence of members in a common initial sequence are oracle fields (Lang.ptrInterconvertibleMember, Lang.correspondingMembers); the /5 example's class facts are not instantiated as a concrete environment. |
| meta.const.eval | meta-02 | 6/6 | full | Lifetime, constant-subexpression and usability-in-constant-expressions facts are oracle fields of Lang; the /6 example is modelled with OptBool and checked with #guard on exampleLang. |
| meta.reflection | meta-02 | 0/0 | full | Section heading only (line 2654); the reflection subclause's content ([meta.syn] onwards) belongs to the next unit. |
| meta.syn | meta-03 | 5/5 | full |  |
| meta.string.literal | meta-03 | 1/1 | full |  |
| meta.define.static | meta-03 | 19/19 | full | The Mandates that depend on traits specified elsewhere (structural type, copy_constructible, is_constructible) are parameters of TypeProperties rather than proved from first principles; define_static_array's 'ranges::size(r) is a constant expression' is modelled by a Boolean argument. |
| meta.reflection.exception | meta-03 | 9/9 | full | Constructors are given as total functions producing the Exception record; the 'exits via an exception' of the Mandates of the 4-argument constructor is modelled as an Option/Except result rather than a Panicked precondition. |
| meta.reflection.operators | meta-03 | 5/5 | full |  |
| meta.reflection.names | meta-03 | 8/8 | full | display_string_of/u8display_string_of/source_location_of are implementation-defined and are given as MetaImpl parameters with the draft's recommended behaviour as documentation only. |
| meta.reflection.queries | meta-03 | 67/67 | full | Queries are total functions Program -> EvalContext -> Reflection -> Option α with none modelling 'throws meta::exception'. has_parent for entities with a language linkage other than C or C++ is implementation-defined (MetaImpl.hasParentOtherLinkage). |
| meta.reflection.scope | meta-03 | 16/16 | full |  |
| meta.reflection.access.context | meta-04 | 11/11 | full |  |
| meta.reflection.access.queries | meta-04 | 10/10 | full |  |
| meta.reflection.member.queries | meta-04 | 16/16 | full |  |
| meta.reflection.layout | meta-04 | 10/10 | full |  |
| meta.reflection.annotation | meta-04 | 6/6 | full |  |
| meta.reflection.extract | meta-04 | 12/12 | full | Extracted values are those carried by the reflection (Value payload); closure types are a trivially-empty Model predicate. |
| meta.reflection.substitute | meta-04 | 11/11 | full | can_substitute and substitute depend on Model.templateIdValid / instantiate (validity of Z<Args...> is delegated); TARG-SPLICE is an inductive description. |
| meta.reflection.result | meta-04 | 12/12 | full | reflect_constant depends on Model.templateIdValid for TCls<V>; suitability of objects/functions as constant template arguments is a Model predicate ([temp.arg.nontype]). |
| meta.reflection.define.aggregate | meta-04 | 11/11 | full | The injected class is represented by the list of member constructs; annotation suitability and identifier validity are Model predicates. |
| meta.reflection.traits | meta-04 | 13/13 | full | Trait values that depend on class definitions, overload resolution or the implementation (is_trivially_copyable, is_constructible, common_type, the smallest-rank choice of make_signed, type_order, ...) are parameters collected in TraitFacts and constrained by TraitConformance rather than computed from CppType; CppType carries no class-body or overload information. |
| ratio | meta-04 | 0/0 | full | [ratio] intro paragraph only: the library is modelled by the Ratio structure and its arithmetic; see subclause entries. |
| ratio.general | meta-04 | 2/2 | full | Paragraph 2 (R1/R2 must be ratio specializations) is captured structurally by taking Ratio arguments. |
| ratio.syn | meta-04 | 0/0 | full | ratio_equal and the other comparison class templates are given as Bool functions plus their _v variables; class-template boilerplate (derivation from bool_constant) is not modelled. |
| ratio.ratio | meta-04 | 2/2 | full | Representability is stated against a fixed 64-bit intmax_t. |
| ratio.arithmetic | meta-04 | 3/3 | full | Overflow (X, Y not representable) ill-formedness is stated as a predicate on the intermediate values; the implementation latitude of paragraph 2 is not modelled. |
| ratio.comparison | meta-04 | 1/1 | full |  |
| ratio.si | meta-04 | 1/1 | full |  |
| utilities | utilities-01 | 0/0 | heading | No numbered paragraphs; clause heading only. |
| utilities.general | utilities-01 | 1/1 | full |  |
| utility | utilities-01 | 0/0 | heading | No numbered paragraphs; heading only. |
| utility.syn | utilities-01 | 1/1 | full | Synopsis is data (names, kinds, overload counts, owning subclause) plus per-function Signature values in the owning subclauses; full template-parameter lists and the integer_sequence/in_place members owned by later subclauses are not expanded. |
| utility.swap | utilities-01 | 7/7 | full | Swappable-with ([swappable.requirements]) and the element swap used by swap_ranges are parameters; no complexity is stated by the draft. |
| utility.exchange | utilities-01 | 2/2 | full |  |
| forward | utilities-01 | 12/12 | full | Value categories and result types are modelled; object identity of the referred-to object is not (no object model in Core). |
| utility.as.const | utilities-01 | 1/1 | full |  |
| declval | utilities-01 | 4/4 | full | /4 example is modelled as a constraint on a parameterized explicit-convertibility query; odr-use is an input flag. |
| utility.intcmp | utilities-01 | 11/11 | full |  |
| utility.underlying | utilities-01 | 1/1 | full |  |
| utility.undefined | utilities-01 | 3/3 | full | Observable checkpoints/defined prefix ([intro.abstract]) are modelled locally for sequential executions only (no multi-threaded happens-before). |
| const.wrap.class | utilities-01 | 11/11 | full | Constant evaluation, INVOKE and subscripting are parameters (ConstEval, CwCallEnv); decltype(auto)/reference-ness of `value` and ADL note of /2 are not modelled; /1 is captured as a theorem about the operand model rather than about core constant expressions of [expr.const]. |
| pairs | utilities-01 | 0/0 | heading | No numbered paragraphs; heading only. |
| pairs.general | utilities-01 | 1/1 | full |  |
| pairs.pair | utilities-01 | 54/54 | full | /1 is modelled with Except-valued element-wise operations (state after a throwing second operation is not tracked); /2 constexpr-suitability and /3-/4 type properties are parameterized on Traits; pair-like/get on non-pair types and ranges::subrange / different-from are inputs. |
| pairs.spec | utilities-01 | 7/7 | full | boolean-testable and synth-three-way are parameters; comparison categories are modelled locally ([cmp.categories]). |
| pair.astuple | utilities-01 | 8/8 | full | References returned by get are modelled as member designators with get/set; the redundancy FIXME (ambiguity when T1 = T2) is not modelled. |
| pair.piecewise | utilities-01 | 1/1 | full |  |
| tuple | utilities-02 | 0/0 | full | No numbered paragraphs; the subclause is a container for the ones below. |
| tuple.general | utilities-02 | 2/2 | full | Paragraph 2 is a note (header availability of tuple_size/tuple_element); captured as SynopsisEntity.availableIn data. |
| tuple.syn | utilities-02 | 0/0 | full | No numbered paragraphs. Synopsis entities are modeled as data (SynopsisEntity) and as the signatures/specifications of the other labels; the tuple_size/tuple_element cv-forwarding declarations and get overload set are given as type-level functions rather than one declaration per overload. |
| tuple.like | utilities-02 | 1/1 | full |  |
| tuple.tuple | utilities-02 | 0/0 | full | No numbered paragraphs; container subclause. |
| tuple.tuple.general | utilities-02 | 2/2 | full |  |
| tuple.cnstr | utilities-02 | 33/33 | full | Type traits (is_constructible, is_convertible, reference_constructs_from_temporary, ...) and element initialization are parameters (Traits, Sem) because they are owned by [meta] and [dcl.init]; constexpr-ness of the defaulted copy/move constructors (/33) is a Boolean over a constexpr-suitability parameter. |
| tuple.assign | utilities-02 | 44/44 | full | The 44 paragraphs are specified generically over AssignOp (7 right-hand-side forms x const/non-const); element assignment and is_assignable are parameters. 'Returns: *this' is captured as the return type plus the post-state of *this, not as object identity. |
| tuple.swap | utilities-02 | 6/6 | full | Swappability ([swappable.requirements]) and the element-wise swap are parameters. |
| tuple.creation | utilities-02 | 9/9 | full |  |
| tuple.apply | utilities-02 | 3/3 | full | INVOKE ([func.require]) and direct-initialization of T are parameters. |
| tuple.helper | utilities-02 | 8/8 | full |  |
| tuple.elem | utilities-02 | 8/8 | full |  |
| tuple.rel | utilities-02 | 8/8 | full | boolean-testable validity of the element comparison and synth-three-way are parameters (Traits.eqComparable, Traits.synthThreeWayResult, and the element comparison function). ADL-only lookup (/4, /7) is recorded as a Boolean attribute, since name lookup is outside this unit. |
| tuple.common.ref | utilities-02 | 5/5 | full | common_reference_t/common_type_t of the element types are parameters ([meta.trans.other]). |
| tuple.traits | utilities-02 | 2/2 | full | Cpp17Allocator requirements are a parameter (Traits.meetsAllocator). |
| tuple.special | utilities-02 | 3/3 | full |  |
| optional | utilities-03 | 0/0 | full |  |
| optional.general | utilities-03 | 1/1 | full |  |
| optional.syn | utilities-03 | 0/0 | full |  |
| optional.optional | utilities-03 | 0/0 | full |  |
| optional.optional.general | utilities-03 | 3/3 | full |  |
| optional.ctor | utilities-03 | 37/37 | full | All paragraphs captured. Type traits, concepts and expression well-formedness owned by other clauses ([meta], [concepts], [cmp], [dcl.constexpr]) are parameters of Env. T's constructors are function parameters reporting result or exception. |
| optional.dtor | utilities-03 | 2/2 | full |  |
| optional.assign | utilities-03 | 40/40 | full | All paragraphs captured; T's constructors/assignments are parameters reporting result and post-states, which is how the 'exception safety guarantee of T' remarks are expressed. |
| optional.swap | utilities-03 | 6/6 | full | All paragraphs captured; the Cpp17Swappable precondition of /2 is an Env parameter (meetsSwappable). |
| optional.iterators | utilities-03 | 5/5 | full | All 5 paragraphs have content; the iterator concepts and container-iterator requirements of /1-/2 ([iterator.concept.contiguous], [random.access.iterators], [container.reqmts]) are owned by other clauses and appear as constrained fields of the implementation-defined IteratorType rather than being re-derived. |
| optional.observe | utilities-03 | 18/18 | full | All paragraphs captured; references/pointers to the contained value are identified with the contained value (no address model). |
| optional.monadic | utilities-03 | 18/18 | full | All paragraphs captured; invoke_result_t and well-formedness of the invented declaration are Env parameters. |
| optional.mod | utilities-03 | 2/2 | full |  |
| optional.optional.ref | utilities-03 | 0/0 | full |  |
| optional.optional.ref.general | utilities-03 | 3/3 | full |  |
| optional.ref.ctor | utilities-03 | 19/19 | full |  |
| optional.ref.assign | utilities-03 | 6/6 | full |  |
| optional.ref.swap | utilities-03 | 1/1 | full |  |
| optional.ref.iterators | utilities-03 | 6/6 | full | All paragraphs captured; iterator concept requirements appear as constrained fields of the implementation-defined type, as in [optional.iterators]. |
| optional.ref.observe | utilities-03 | 12/12 | full |  |
| optional.ref.monadic | utilities-03 | 9/9 | full |  |
| optional.ref.mod | utilities-03 | 2/2 | full |  |
| optional.ref.expos | utilities-03 | 1/1 | full |  |
| optional.nullopt | utilities-03 | 2/2 | full | Both paragraphs captured; the class properties of /2 are recorded as data (ClassShape) with the list-initialization consequence derived, not derived from a class model. |
| optional.bad.access | utilities-03 | 2/2 | full | Both paragraphs captured; the special member functions deferred to [exception] by the synopsis comment are not modelled. |
| optional.relops | utilities-03 | 20/20 | full | All paragraphs captured; well-formedness/convertibility to bool and core-constant-expression status of *x op *y are Env parameters. |
| optional.nullops | utilities-03 | 2/2 | full |  |
| optional.comp.with.t | utilities-03 | 25/25 | full | All paragraphs captured; expression well-formedness is an Env parameter as in [optional.relops]. |
| optional.specalg | utilities-03 | 6/6 | full |  |
| optional.hash | utilities-03 | 1/1 | full | Captured; enabledness of hash<remove_const_t<T>> ([unord.hash]) is an Env parameter. |
| variant | utilities-04 | 0/0 | full |  |
| variant.general | utilities-04 | 2/2 | full |  |
| variant.syn | utilities-04 | 0/0 | full |  |
| variant.variant | utilities-04 | 0/0 | full |  |
| variant.variant.general | utilities-04 | 5/5 | full | Storage layout (the contained value being nested within the variant object, no additional allocation) is not modeled beyond the abstract state. |
| variant.ctor | utilities-04 | 39/39 | full | Overload resolution, constructibility and the well-formedness of `Ti x[] = {std::forward<T>(t)}` are explicit parameters (Traits, FunCandidates) rather than derived from a model of the core language. |
| variant.dtor | utilities-04 | 2/2 | full |  |
| variant.assign | utilities-04 | 16/16 | full |  |
| variant.mod | utilities-04 | 18/18 | full |  |
| variant.status | utilities-04 | 3/3 | full |  |
| variant.swap | utilities-04 | 5/5 | full |  |
| variant.helper | utilities-04 | 5/5 | full |  |
| variant.get | utilities-04 | 13/13 | full |  |
| variant.relops | utilities-04 | 13/13 | full | The return type common_comparison_category_t<...> of operator<=> is not computed; results use a single four-valued comparison type. |
| variant.visit | utilities-04 | 13/13 | full | INVOKE/INVOKE<R> expression validity and type are parameters ([func.require] is outside this unit). |
| variant.monostate | utilities-04 | 1/1 | full |  |
| variant.monostate.relops | utilities-04 | 1/1 | full |  |
| variant.specalg | utilities-04 | 3/3 | full |  |
| variant.bad.access | utilities-04 | 2/2 | full |  |
| variant.hash | utilities-04 | 2/2 | full | Only enablement and the withdrawn noexcept guarantee are captured; hash values are not modeled. |
| any | utilities-04 | 0/0 | full |  |
| any.general | utilities-04 | 2/2 | full | Paragraph 2 is a note; it has no named declaration and is captured by an example check (5 held as int is not accessible as double or string). |
| any.synop | utilities-04 | 0/0 | full |  |
| any.bad.any.cast | utilities-04 | 2/2 | full |  |
| any.class | utilities-04 | 0/0 | full |  |
| any.class.general | utilities-04 | 3/3 | full | The recommendation to avoid dynamic allocation for small values is non-binding and only its normative restriction is a constraint. |
| any.cons | utilities-04 | 22/22 | full | Cpp17CopyConstructible conformance of VT is a parameter predicate; the moved-from state of `other` is left unconstrained. |
| any.assign | utilities-04 | 12/12 | full |  |
| any.modifiers | utilities-04 | 19/19 | full |  |
| any.observers | utilities-04 | 3/3 | full |  |
| any.nonmembers | utilities-04 | 11/11 | full | static_cast<T> of the contained object is a parameter function; reference identity (writing through any_cast<T&>) is modeled only as state replacement. |
| expected | utilities-04 | 0/0 | full |  |
| expected.general | utilities-04 | 1/1 | full |  |
| expected.syn | utilities-04 | 0/0 | full | Declarations of expected<T,E> and its void specialization are listed but specified outside this unit. |
| expected.unexpected | utilities-04 | 0/0 | full |  |
| expected.un.general | utilities-04 | 2/2 | full | Defaulted copy/move members are captured only by their deletedness condition. |
| expected.un.cons | utilities-04 | 9/9 | full |  |
| expected.un.obs | utilities-04 | 2/2 | full |  |
| expected.un.swap | utilities-04 | 4/4 | full |  |
| expected.un.eq | utilities-04 | 2/2 | full |  |
| expected.bad | utilities-04 | 5/5 | full |  |
| expected.bad.void | utilities-04 | 1/1 | full |  |
| expected.expected | utilities-05 | 0/0 | heading | Heading only: no numbered paragraphs; its content is the subclauses below. |
| expected.object.general | utilities-05 | 3/3 | full | All 3 paragraphs and the synopsis are captured. The synopsis is data (member name, parameter shape, qualifiers, explicit/noexcept/constexpr flags), not full C++ declarations; 'nested within' ([intro.object]) is modelled by the sum state plus the exposition-only representation and its invariant, not by an object/storage model. |
| expected.object.cons | utilities-05 | 47/47 | full | All paragraphs captured. Initializations ([dcl.init]) are parameters (computations in a monad), so 'direct-non-list-initializes' vs other initialization forms is not distinguished; type traits are fields of TypeEnv. |
| expected.object.dtor | utilities-05 | 2/2 | full |  |
| expected.object.assign | utilities-05 | 21/21 | full | All paragraphs captured. Returns '*this' is modelled as the returned new state; the state of *val*/*unex* after a throwing member assignment is whatever the supplied operation reports. emplace's construction is given as a value because its Constraints make it non-throwing. |
| expected.object.swap | utilities-05 | 5/5 | full | All paragraphs captured. In the exchange code, the handler path taken when a move that the selected branch assumes non-throwing does throw is modelled as 'no live member' rather than tracing the (ill-behaved) handler. |
| expected.object.obs | utilities-05 | 26/26 | full | All paragraphs captured. Pointer/reference identity is not modelled: operator-> returns the designated object, and the four ref-qualified overloads share one value-level function with the result types given separately; copy vs move of the error in value() is a parameter. |
| expected.object.monadic | utilities-05 | 32/32 | full | All paragraphs captured. invoke_result_t and well-formedness of 'U u(invoke(...))' are TypeEnv parameters; the lvalue/rvalue overload pairs share one value-level function and differ only at type level (ObjectRef). |
| expected.object.eq | utilities-05 | 6/6 | full | All paragraphs captured; the element comparisons '*x == *y' etc. are parameters, and their well-formedness is the TypeEnv field eqComparable. |
| expected.void | utilities-05 | 0/0 | heading | Heading only: no numbered paragraphs; its content is the subclauses below. |
| expected.void.general | utilities-05 | 3/3 | full | All 3 paragraphs and the synopsis are captured, with the same abstraction of the synopsis as for the primary template. |
| expected.void.cons | utilities-05 | 30/30 | full | All paragraphs captured; initializations are parameters as in [expected.object.cons]. |
| expected.void.dtor | utilities-05 | 2/2 | full |  |
| expected.void.assign | utilities-05 | 14/14 | full | All paragraphs captured; '*this' is the returned state. |
| expected.void.swap | utilities-05 | 5/5 | full |  |
| expected.void.obs | utilities-05 | 15/15 | full | All paragraphs captured; reference identity and copy-vs-move of the error are abstracted as in [expected.object.obs]. |
| expected.void.monadic | utilities-05 | 28/28 | full | All paragraphs captured; invoke_result_t and declaration well-formedness are TypeEnv parameters. |
| expected.void.eq | utilities-05 | 4/4 | full |  |
| bitset | utilities-06 | 0/0 | heading |  |
| bitset.syn | utilities-06 | 1/1 | full |  |
| template.bitset | utilities-06 | 0/0 | full |  |
| template.bitset.general | utilities-06 | 13/13 | full |  |
| bitset.cons | utilities-06 | 9/9 | full |  |
| bitset.members | utilities-06 | 50/50 | full |  |
| bitset.hash | utilities-06 | 1/1 | full |  |
| bitset.operators | utilities-06 | 8/8 | full |  |
| function.objects | utilities-06 | 0/0 | heading |  |
| function.objects.general | utilities-06 | 1/1 | full |  |
| functional.syn | utilities-06 | 2/2 | full |  |
| func.def | utilities-06 | 8/8 | full |  |
| func.require | utilities-06 | 8/8 | full |  |
| func.invoke | utilities-06 | 4/4 | full |  |
| refwrap | utilities-06 | 0/0 | full |  |
| refwrap.general | utilities-06 | 3/3 | full |  |
| refwrap.const | utilities-06 | 5/5 | full |  |
| refwrap.assign | utilities-06 | 1/1 | full |  |
| refwrap.access | utilities-06 | 2/2 | full |  |
| refwrap.invoke | utilities-06 | 2/2 | full |  |
| refwrap.comparisons | utilities-06 | 12/12 | full |  |
| refwrap.helpers | utilities-06 | 5/5 | full |  |
| refwrap.common.ref | utilities-06 | 0/0 | full |  |
| arithmetic.operations | utilities-06 | 0/0 | heading |  |
| arithmetic.operations.general | utilities-06 | 1/1 | full |  |
| arithmetic.operations.plus | utilities-06 | 2/2 | full |  |
| arithmetic.operations.minus | utilities-06 | 2/2 | full |  |
| arithmetic.operations.multiplies | utilities-06 | 2/2 | full |  |
| arithmetic.operations.divides | utilities-06 | 2/2 | full |  |
| arithmetic.operations.modulus | utilities-06 | 2/2 | full |  |
| arithmetic.operations.negate | utilities-06 | 2/2 | full |  |
| comparisons | utilities-06 | 0/0 | heading |  |
| comparisons.general | utilities-06 | 2/2 | full |  |
| comparisons.equal.to | utilities-06 | 2/2 | full |  |
| comparisons.not.equal.to | utilities-06 | 2/2 | full |  |
| comparisons.greater | utilities-06 | 2/2 | full |  |
| comparisons.less | utilities-06 | 2/2 | full |  |
| comparisons.greater.equal | utilities-06 | 2/2 | full |  |
| comparisons.less.equal | utilities-06 | 2/2 | full |  |
| comparisons.three.way | utilities-06 | 3/3 | full |  |
| range.cmp | utilities-06 | 14/14 | full |  |
| logical.operations | utilities-07 | 0/0 | full |  |
| logical.operations.general | utilities-07 | 1/1 | full |  |
| logical.operations.and | utilities-07 | 2/2 | full |  |
| logical.operations.or | utilities-07 | 2/2 | full |  |
| logical.operations.not | utilities-07 | 2/2 | full |  |
| bitwise.operations | utilities-07 | 0/0 | full |  |
| bitwise.operations.general | utilities-07 | 1/1 | full |  |
| bitwise.operations.and | utilities-07 | 2/2 | full |  |
| bitwise.operations.or | utilities-07 | 2/2 | full |  |
| bitwise.operations.xor | utilities-07 | 2/2 | full |  |
| bitwise.operations.not | utilities-07 | 2/2 | full |  |
| func.identity | utilities-07 | 1/1 | full |  |
| func.not.fn | utilities-07 | 8/8 | full |  |
| func.bind.partial | utilities-07 | 10/10 | full |  |
| func.bind | utilities-07 | 0/0 | full |  |
| func.bind.general | utilities-07 | 1/1 | full |  |
| func.bind.isbind | utilities-07 | 2/2 | full |  |
| func.bind.isplace | utilities-07 | 2/2 | full |  |
| func.bind.bind | utilities-07 | 8/8 | full |  |
| func.bind.place | utilities-07 | 4/4 | full |  |
| func.memfn | utilities-07 | 1/1 | full |  |
| func.wrap | utilities-07 | 0/0 | full |  |
| func.wrap.general | utilities-07 | 3/3 | full |  |
| func.wrap.badcall | utilities-07 | 2/2 | full |  |
| func.wrap.func | utilities-07 | 0/0 | full |  |
| func.wrap.func.general | utilities-07 | 3/3 | full |  |
| func.wrap.func.con | utilities-07 | 31/31 | full |  |
| func.wrap.func.mod | utilities-07 | 1/1 | full |  |
| func.wrap.func.cap | utilities-07 | 1/1 | full |  |
| func.wrap.func.inv | utilities-07 | 2/2 | full |  |
| func.wrap.func.targ | utilities-07 | 2/2 | full |  |
| func.wrap.func.nullptr | utilities-07 | 1/1 | full |  |
| func.wrap.func.alg | utilities-07 | 1/1 | full |  |
| func.wrap.move | utilities-07 | 0/0 | full |  |
| func.wrap.move.general | utilities-07 | 2/2 | full |  |
| func.wrap.move.class | utilities-07 | 2/2 | full |  |
| func.wrap.move.ctor | utilities-07 | 28/28 | full |  |
| func.wrap.move.inv | utilities-07 | 3/3 | full |  |
| func.wrap.move.util | utilities-07 | 3/3 | full |  |
| func.wrap.copy | utilities-07 | 0/0 | full |  |
| func.wrap.copy.general | utilities-07 | 2/2 | full |  |
| func.wrap.copy.class | utilities-07 | 2/2 | full |  |
| func.wrap.copy.ctor | utilities-07 | 32/32 | full |  |
| func.wrap.copy.inv | utilities-07 | 3/3 | full |  |
| func.wrap.copy.util | utilities-07 | 3/3 | full |  |
| func.wrap.ref | utilities-07 | 0/0 | full |  |
| func.wrap.ref.general | utilities-07 | 1/1 | full |  |
| func.wrap.ref.class | utilities-07 | 3/3 | full |  |
| func.wrap.ref.ctor | utilities-07 | 21/21 | full |  |
| func.wrap.ref.inv | utilities-07 | 1/1 | full |  |
| func.wrap.ref.deduct | utilities-07 | 6/6 | full |  |
| func.search | utilities-08 | 0/0 | full | Container subclause with no paragraphs of its own; its content is in the nested subclauses. |
| func.search.general | utilities-08 | 3/3 | full | /1 is modelled only as the enumeration of the three searcher kinds and their list-based search specification; the named requirements of /2 (Cpp17CopyConstructible etc., owned by [utility.arg.requirements], [iterator.requirements], [hash.requirements]) are names, not expanded. Iterators are abstracted to offsets into lists throughout [func.search]. |
| func.search.default | utilities-08 | 3/3 | full | Iterator ranges are modelled as lists and iterator pairs as offset pairs; exceptions (/2) are modelled as a set of permitted throw sources, not an exception-propagation semantics. |
| func.search.bm | utilities-08 | 8/8 | full | Correctness of the search (/6-7) and the complexity bound (/8) are proved for any safe shift and for the bad-character rule under the /2 hash-compatibility precondition; the run using the combined good-suffix rule is proved to meet the complexity bound and is checked against the specification on a corpus, but its safety is not proved in general. /1 names the value-type requirements without expanding them; bad_alloc (/4) is a permitted throw source only. |
| func.search.bmh | utilities-08 | 8/8 | full | Same abstractions as [func.search.bm] (lists for iterator ranges, named requirements unexpanded in /1, throw sources as a set in /4). |
| unord.hash | utilities-08 | 5/5 | full | In /5 the Cpp17Hash, Cpp17DefaultConstructible, Cpp17CopyAssignable, Cpp17Swappable and transparent-comparison requirements are recorded as boolean traits/named requirements rather than expanded; 'except as noted otherwise' in /3 is a per-specialization flag. /1 is captured through the container's `Hash` template argument (defaulted to hash<Key>) and the status/conformance of that default; the containers themselves are owned by [unord]. |
| bit | utilities-08 | 0/0 | full | Container subclause with no paragraphs of its own. |
| bit.general | utilities-08 | 1/1 | full | /1 is a scope sentence; it is captured as data (the header and the components it provides, each tied to its specifying subclause) plus a classification of the components by work (access/manipulate, derived from the synopsis return types) and operand (individual bits/bit sequences, derived from whether the specification speaks of the object representation). The draft does not assign components to its verbs 'access, manipulate and process', so that assignment is a reading of the draft, not normative content. |
| bit.syn | utilities-08 | 0/0 | full | No numbered paragraphs. The synopsis is captured as data (function list, noexcept/constexpr/freestanding flags, result types, constraints, enum endian); template parameter lists and exact C++ declarator syntax are not reproduced. |
| bit.cast | utilities-08 | 3/3 | full | Object and value representations are modelled as abstract bit lists with a caller-supplied layout of the result's scalar subobjects; the mapping from concrete C++ types to that layout ([basic.types.general]) and the 'constexpr-unknown representation' test are parameters. |
| bit.byteswap | utilities-08 | 4/4 | full |  |
| bit.pow.two | utilities-08 | 12/12 | full |  |
| bit.shift | utilities-08 | 5/5 | full |  |
| bit.rotate | utilities-08 | 7/7 | full | The algebraic identity that rotl by r and rotr by N-r agree as bit permutations is checked by examples only, not proved. |
| bit.count | utilities-08 | 11/11 | full |  |
| bit.permute | utilities-08 | 16/16 | full | The compress/expand mutual-inverse property is verified exhaustively only for a 5-digit type, not proved for all N. |
| bit.endian | utilities-08 | 2/2 | full | /1's observation that these are 'two common methods' is descriptive; the byte orders themselves and all of /2 are formalized. Scalar types are abstracted to (size in bytes, byte order). |
| stdbit.h.syn | utilities-08 | 3/3 | full | The ISO C 7.18 semantics are a parameter (IsoCStdbit.sem) as the draft delegates them; isoC23 is an informative transcription of ISO C, not derived from the draft. /3 ('otherwise same as the C header') is captured only through that parameter and the endian-macro constraints; the endian macro values are parameters. |
| containers | containers-01 | 0/0 | heading | Heading only; no numbered paragraphs in this subclause. |
| containers.general | containers-01 | 2/2 | full | /1 is formalized as the data it states: the Clause describes exactly the standard containers defined in [containers] (`clauseComponents`), each organizing a collection of information (`CState.collection`), and programs may (need not) use them (`UsesComponent`); the permissive 'may' is not a requirement on programs and has no further content. |
| container.requirements | containers-01 | 0/0 | heading | Heading only; no numbered paragraphs in this subclause. |
| container.requirements.pre | containers-01 | 3/3 | full | Complexity is modelled as a bound on an abstract count of element operations; allocator construct/destroy are abstract lifetime events, not a memory model. |
| container.requirements.general | containers-01 | 0/0 | heading | Heading only; no numbered paragraphs in this subclause. |
| container.intro.reqmts | containers-01 | 2/2 | full |  |
| container.reqmts | containers-01 | 69/69 | full | Container state is abstract (element list with identities, allocator, past-the-end tag); references and pointers are identified with element identities. Requirements delegated to other clauses (Cpp17 named requirements, iterator requirements, allocator_traits) are parameters of Env/TypeReqs/AllocTraits. Exception behaviour is modelled as outcome classes, not a throw mechanism. |
| container.rev.reqmts | containers-01 | 15/15 | full | reverse_iterator is modelled minimally (a base iterator, dereference as *--base) since [reverse.iterators] is outside this unit. |
| container.opt.reqmts | containers-01 | 5/5 | full | The constexpr-iterator condition of /1 is a Boolean parameter; three_way_comparable and synth-three-way-result are parameters. |
| container.alloc.reqmts | containers-01 | 32/32 | full | allocator_traits::construct/destroy well-formedness and resulting values are parameters (ConstructModel); the notes in /2 are reflected only in docstrings. |
| container.requirements.dataraces | containers-01 | 3/3 | full | 'Considered const' is a classification of member functions; the data-race definition of [intro.races] is approximated by same-element conflicting access. /3 is a note, captured as #guard checks. |
| sequence.reqmts | containers-01 | 128/128 | full | /3 is captured as data: `SeqOp` enumerates the expressions and `SeqOp.statedComplexity` is what the subclause states (only `clear` is linear); the complexity of the others is a `SequenceComplexity` function of the container extending it, and `Spec.Meets.of_sound` shows conformance then imposes no cost bound. /13 and /64 are modelled by a reserve-then-double reallocation policy (`reserveThenInsert`) shown to satisfy both recommendations and by a no-reserve policy shown to violate them. /70: the cost relation is instantiated by evaluation costs (`inducedStep`) and a capacity-doubling `push_back` model is proved to take amortized constant time (`doublingPushStep_amortized`). /2: `u` (`DeclaredObject`), `n` (`SizeTypeValue`) and `Args`/`args` (`ForwardingCall`, forwarding-reference deduction and `std::forward`) have their own declarations. Remaining approximation: insert/erase effects are stated on element values and iterator indices; per-container invalidation and element-identity preservation are left to the container subclauses. |
| container.node | containers-02 | 0/0 | full | The subclause has no numbered paragraphs of its own; its synopsis (the node-handle exposition-only class template) is modeled by the NodeHandle structure and its nested types. |
| container.node.overview | containers-02 | 4/4 | full | The table is formalized as data (nodeCompatTable) and as a decidable relation (CompatibleNodes); heterogeneous 'map/multimap' key constness (pair<const Key, T> vs pair<Key, T>) is modeled by a Boolean flag rather than by type-level constness. |
| container.node.cons | containers-02 | 5/5 | full |  |
| container.node.dtor | containers-02 | 1/1 | full | Deallocation is recorded as an event trace, not as an allocator call. |
| container.node.observers | containers-02 | 15/15 | full |  |
| container.node.modifiers | containers-02 | 2/2 | full |  |
| container.insert.return | containers-02 | 2/2 | full |  |
| associative.reqmts | containers-02 | 0/0 | heading | The subclause has no numbered paragraphs of its own; it introduces the two following subclauses. |
| associative.reqmts.general | containers-02 | 161/181 | partial | Partially captured: the per-expression 'Result: const_iterator if b is const X' typings are modeled by `Constness`/`LookupResult`; the heterogeneous `a_tran` overloads reuse the homogeneous algorithms on keys (`findTran`, `countTran`, `containsTran`, `lower_boundTran`, `upper_boundTran`, `equal_rangeTran`, `eraseKeyTran`, `extractKeyTran`) and the `ke`/`kl`/`ku`/`kx` partition conditions are stated in `partition_conditions`, but no separate heterogeneous comparison object is modeled. The complexity column of the summary table is proven as cost measures (comparisons of the comparison object, elements destroyed): binary search uses at most log2(size)+1 comparisons (`lower_boundC_spec`, `upper_boundC_spec`, `findC_spec`, `countC_spec`, `containsC_spec`, `equal_rangeC_spec`); `erase(k)` log2(size)+count(k)+1 comparisons and count(k)+1 destructions (`eraseKeyC_spec`); `erase(q1, q2)` log2(size)+1 comparisons and N destructions (`eraseIteratorsC_spec`); `clear` N destructions (`clearC_spec`); `insert(t)` log2(size)+3 comparisons (`insertC_spec`); `insert(p, t)` at most 4 comparisons when the hint is correct (`insertHintC_spec`); `insert(i, j)` and `merge` at most N*(log2(size+N)+3) comparisons (`insertRangeC_spec`, `mergeC_spec`). Preservation of key order and of the container invariant under `erase(k)`, `erase(q1, q2)`, `extract(k)`, `extract(q)` and `merge` is proven (`eraseKey_valid`, `eraseIterators_valid`, `extractKey_valid`, `extractPos_valid`, `merge_valid`), and `merge` keeps the relative order of the elements left in `a2` (`merge_keep_relativeOrder`). Not captured: the allocator-related Mandates/Constraints of each expression (allocator-aware container requirements live outside this unit); in-place construction from `args` (modeled as a function argument); the 'linear if sorted' bound of the range constructors and of assignment (the modeled range insertion always performs a search, so only the N*log(size+N) bound is proven); 'amortized constant' is proven as a constant per-operation bound on comparisons, not as an amortized analysis over a sequence of operations. |
| associative.reqmts.except | containers-02 | 3/3 | full | Exceptions are modeled as exception specifications and a no-effect predicate rather than as an exception monad. |
| unord.req | containers-03 | 0/0 | full | The subclause is a section heading with no numbered paragraphs; the unordered associative container kinds and abstract state it introduces are formalized under unord.req.general. |
| unord.req.general | containers-03 | 246/246 | full |  |
| unord.req.except | containers-03 | 4/4 | full |  |
| sequences | containers-03 | 0/0 | full | Section heading only; the sequence container headers are listed under sequences.general. |
| sequences.general | containers-03 | 2/2 | full |  |
| array.syn | containers-03 | 0/0 | full | Synopsis only (no numbered paragraphs): every declared entity (array, operator==, operator<=>, swap, to_array overloads, tuple_size, tuple_element, get overloads) has a modelling declaration listed here; the get overloads are modelled by one get' with the four reference qualifiers collapsed. |
| array | containers-03 | 0/0 | full | Class-template heading only; the class is formalized under array.overview. |
| array.overview | containers-03 | 5/5 | full | reverse_iterator types are modelled as positions (Nat) with only the reversed range listed; the 'contiguous container' property is represented by the element list (data()). |
| array.cons | containers-03 | 2/2 | full |  |
| array.members | containers-03 | 5/5 | full |  |
| array.special | containers-03 | 3/3 | full | noexcept(noexcept(x.swap(y))) is captured through the noexcept specification of array::swap (swapNoexcept). |
| array.zero | containers-03 | 3/3 | full |  |
| array.creation | containers-03 | 6/6 | full | remove_cv_t<T> is a type parameter T' rather than derived from a cv-qualified CppType. |
| array.tuple | containers-03 | 3/3 | full |  |
| deque.syn | containers-03 | 0/0 | full | Synopsis only (no numbered paragraphs); the declarations are modelled with light semantics (erase/erase_if/swap/operator==/operator<=> and the pmr alias), the full deque requirements belong to [deque] outside this unit. The polymorphic_allocator/memory_resource are minimal stand-ins. |
| deque | containers-04 | 0/0 | full | The class synopsis is captured as the signatures of the member specifications listed under deque.overview, deque.cons, deque.capacity, deque.modifiers and deque.erasure; the `iterator`/`const_iterator` types are modelled as indices (DequeIterator). |
| deque.overview | containers-04 | 3/3 | full |  |
| deque.cons | containers-04 | 12/12 | full |  |
| deque.capacity | containers-04 | 8/8 | full |  |
| deque.modifiers | containers-04 | 6/6 | full |  |
| deque.erasure | containers-04 | 2/2 | full |  |
| forward.list.syn | containers-04 | 0/0 | full | Synopsis captured as the signatures of the member specifications under forward.list.overview ... forward.list.erasure. |
| forward.list | containers-04 | 0/0 | full | Class synopsis captured by the member specifications of the following subclauses. |
| forward.list.overview | containers-04 | 5/5 | full |  |
| forward.list.cons | containers-04 | 12/12 | full |  |
| forward.list.iter | containers-04 | 3/3 | full |  |
| forward.list.access | containers-04 | 1/1 | full |  |
| forward.list.modifiers | containers-04 | 38/38 | full |  |
| forward.list.ops | containers-04 | 33/33 | full |  |
| forward.list.erasure | containers-04 | 2/2 | full |  |
| hive.syn | containers-04 | 0/0 | full | Synopsis captured by the member specifications under hive.overview ... hive.erasure; `hive_limits` and the static capacity-limit functions are formalized (HiveLimits, isWithinHardLimits, blockCapacityHardLimits, blockCapacityDefaultLimits). |
| hive | containers-04 | 0/0 | full | Class synopsis captured by the member specifications of the following subclauses. |
| hive.overview | containers-04 | 7/7 | full |  |
| hive.cons | containers-04 | 31/31 | full |  |
| hive.capacity | containers-04 | 27/27 | full |  |
| hive.modifiers | containers-04 | 19/19 | full |  |
| hive.operations | containers-04 | 19/19 | full |  |
| hive.erasure | containers-04 | 2/2 | full |  |
| list.syn | containers-04 | 0/0 | full | The class template `list` itself is specified in [list] (unit containers-05); here only the synopsis entities are formalized: the element type/allocator parameters, operator==, operator<=> (lexicographic synth-three-way comparison with a correctness theorem), swap, erase, erase_if and pmr::list. |
| list | containers-05 | 0/0 | heading | The \rSec2[label]{Class template list} heading carries no numbered paragraph; its content is the synopsis of [list.overview]/4 and the members of the nested subclauses, captured there. |
| list.overview | containers-05 | 4/4 | full |  |
| list.cons | containers-05 | 12/12 | full |  |
| list.capacity | containers-05 | 4/4 | full |  |
| list.modifiers | containers-05 | 5/5 | full |  |
| list.ops | containers-05 | 34/35 | partial | The non-normative examples in the splice/merge remarks are not formalized as separate declarations. |
| list.erasure | containers-05 | 2/2 | full |  |
| vector.syn | containers-05 | 0/0 | full | Heading and synopsis only (no \pnum); captured by VectorMember, VectorNonMember, VectorBoolMember. |
| vector | containers-05 | 0/0 | full | Heading only; the \pnum paragraphs live in the nested subclauses. |
| vector.overview | containers-05 | 4/4 | full |  |
| vector.cons | containers-05 | 13/13 | full | The deduction guides are modelled abstractly (vectorDeducedElemType, vectorOfRange_deduced); the \tcode{constexpr} of the guides is carried only as a spec clause. |
| vector.capacity | containers-05 | 19/19 | full |  |
| vector.data | containers-05 | 2/2 | full |  |
| vector.modifiers | containers-05 | 6/6 | full |  |
| vector.erasure | containers-05 | 2/2 | full |  |
| vector.bool | containers-05 | 0/0 | full | Heading only. |
| vector.bool.pspc | containers-05 | 14/14 | full |  |
| vector.bool.fmt | containers-05 | 2/2 | full | The formatter's parse and format functions are modelled by the string-valued formatRange; the exact formatting of ranges (fill, separator) is a parameter. |
| inplace.vector.syn | containers-05 | 0/0 | full | Heading and synopsis only; captured by InplaceVectorMember and InplaceVectorNonMember. |
| inplace.vector | containers-05 | 0/0 | full | Heading only. |
| inplace.vector.overview | containers-05 | 5/5 | full |  |
| inplace.vector.cons | containers-05 | 11/11 | full |  |
| inplace.vector.capacity | containers-05 | 10/10 | full |  |
| inplace.vector.data | containers-05 | 2/2 | full |  |
| inplace.vector.modifiers | containers-05 | 23/23 | full |  |
| inplace.vector.erasure | containers-05 | 2/2 | full |  |
| associative | containers-06 | 0/0 | heading | Section heading only: no paragraphs of its own; the content is in the subclauses below. |
| associative.general | containers-06 | 2/2 | full |  |
| associative.map.syn | containers-06 | 0/0 | full | Synopsis captured as declaration records (name, kind, template parameter count, constexpr/noexcept); the signatures' types are not modelled. |
| map | containers-06 | 0/0 | heading | Section heading only. |
| map.overview | containers-06 | 3/3 | full | Paragraph 1: unique keys (MapOverview.uniqueKeys), fast retrieval (MapOverview.fastRetrieval, proved by fastRetrieval_wf). Paragraph 2: container / reversible / allocator-aware / associative requirements (map_meetsRequirements, restated in MapOverview.paragraph2); the a_uniq / a_eq split of the [associative.reqmts] table is data (assocTableOps, Header.provides_map, providedExprs_uniq) and the model is proved to have the a_uniq insert semantics (MapState.a_uniq_insert); key_type Key and value_type pair<const Key, T> (map_keyType_valueType); the 'descriptions only for operations not in the tables or with additional semantic information' scope is the partition Header.synopsis_partition / Header.describedHere. Paragraph 3: constexpr iterator requirements modelled per operation (IteratorOp, Iterator, MeetsConstexprIteratorRequirements) with the bidirectional iterator laws and the class's two iterator types proved to meet them (Header.iterators_meet_constexpr, MapOverview.paragraph3); the synopsis is the mapMembers / Header.membersOf list and value_compare is MapOverview.value_compare. |
| map.cons | containers-06 | 6/6 | full | Complexity paragraphs proved as comparison counts: N·(log₂N+1) in general (insertRangeCost_le) and linear, i.e. appending the sorted range, when the range is sorted (insertRange_of_sorted, range_sorted_append). Copy/move constructors and `map(comp, alloc)` are modelled by MapConstructor.build. |
| map.access | containers-06 | 16/16 | full | All paragraphs captured: operator[] = try_emplace(x).first->second (opSubscript_eq_tryEmplace, including the K&& overload via a convertible key, opSubscriptH), at/lookup returns and throws (homogeneous and heterogeneous), the logarithmic Complexity as a bound on the number of comparisons (atCost_le), and the Constraints/Expects of the K overloads as the HeteroKey witness and MapTypes.heteroOverloadConstraint. Move-only overloads (&&) share the model of the const overloads. |
| map.modifiers | containers-06 | 31/31 | full | Effects/Returns of every overload are proved; the Complexity paragraphs are proved as comparison counts (insert_complexity: one binary search, logarithmic; try_emplace/insert_or_assign are "the same as emplace"); the Constraints/Mandates/Preconditions on template arguments (transparent comparator, not convertible to an iterator, is_constructible/is_assignable, EmplaceConstructible) are restated as trait predicates (MapTypes.heteroOverloadConstraint, heteroMandate, insertPConstraint, insertOrAssignMandate, emplaceConstructibleFrom) rather than as type-level requirements. The node-handle ownership of insert(node_type&&)/extract is modelled by Option-valued handles only. |
| map.erasure | containers-06 | 1/1 | full |  |
| multimap | containers-06 | 0/0 | heading | Section heading only. |
| multimap.overview | containers-06 | 3/3 | full | Paragraph 1: equivalent keys (MultimapOverview.insertMulti_spec). Paragraph 2: the four requirement sets (multimap_meetsRequirements, restated in MultiMapOverview.paragraph2); the a_eq operations are provided and the a_uniq ones are not (Header.provides_multimap, providedExprs_eq), with the always-insert semantics proved in the model (MultiMapState.a_eq_insert); key_type Key and value_type pair<const Key, T> (multimap_keyType_valueType); the scope sentence is Header.synopsis_partition. Paragraph 3: constexpr iterator requirements (Header.iterators_meet_constexpr, MultiMapOverview.paragraph3). |
| multimap.cons | containers-06 | 6/6 | full | Complexity: the sorted-range case is proved (range_sorted_append: the range constructor appends a non-decreasing range, linear); the general N log N bound is the same binary-search count as for map (MapConstructor.range_cost). |
| multimap.modifiers | containers-06 | 2/2 | full |  |
| multimap.erasure | containers-06 | 1/1 | full |  |
| associative.set.syn | containers-06 | 0/0 | full | Synopsis captured as declaration records; signatures not modelled. |
| set | containers-06 | 0/0 | heading | Section heading only. |
| set.overview | containers-06 | 3/3 | full | Paragraph 1: unique keys (SetOverview.uniqueKeys) and fast retrieval (SetOverview.fastRetrieval). Paragraph 2: the four requirement sets (set_meetsRequirements, restated in SetOverview.paragraph2); a_uniq operations provided and a_eq ones not (Header.provides_set, providedExprs_uniq), with the unique-key insert semantics proved (SetState.a_uniq_insert); key_type and value_type both Key (set_keyType_valueType); the scope sentence is Header.synopsis_partition. Paragraph 3: constexpr iterator requirements, both iterator types being constant iterators (Header.iterators_constant, SetOverview.paragraph3). |
| set.cons | containers-06 | 6/6 | full | Complexity proved as comparison counts: N·(log₂N+1) (SetConstructor.range_cost) and linear when the range is sorted (range_sorted_append). |
| set.erasure | containers-06 | 1/1 | full |  |
| set.modifiers | containers-06 | 5/5 | full | All paragraphs captured; Complexity (logarithmic) is proved as a comparison count (insert_complexity). |
| multiset | containers-06 | 0/0 | heading | Section heading only. |
| multiset.overview | containers-06 | 3/3 | full | Paragraph 1: equivalent keys (MultisetOverview.insertMulti_spec). Paragraph 2: the four requirement sets (multiset_meetsRequirements, restated in MultisetOverview.paragraph2); a_eq operations provided and a_uniq ones not (Header.provides_multiset, providedExprs_eq), with the always-insert semantics proved (SetState.a_eq_insert); key_type and value_type both Key (multiset_keyType_valueType); the scope sentence is Header.synopsis_partition. Paragraph 3: constexpr iterator requirements, both iterator types being constant iterators (MultisetOverview.paragraph3). |
| multiset.cons | containers-06 | 6/6 | full | Complexity: sorted-range case proved (range_sorted_append); general bound is the binary-search count of SetConstructor.range_cost. |
| multiset.erasure | containers-06 | 1/1 | full |  |
| unord | containers-07 | 0/0 | full |  |
| unord.general | containers-07 | 2/2 | full |  |
| unord.map.syn | containers-07 | 0/0 | full |  |
| unord.map | containers-07 | 0/0 | full |  |
| unord.map.overview | containers-07 | 5/5 | full | Modelling notes (all paragraphs counted): /3 is captured as the rows of the [container.reqmts], [container.alloc.reqmts] and [unord.req] tables, the row(s) each synopsis declaration corresponds to, and the checks that every operation described in this subclause is either absent from every table or (range constructors) carries the additional semantic information stated in [X.cnstr]/3; the requirement tables themselves are owned by other units. |
| unord.map.cnstr | containers-07 | 4/4 | full | Modelling notes (all paragraphs counted): the range/initializer-list sources are abstracted to a List of elements; allocator-extended copy/move constructors are specified in [unord.req], not here. |
| unord.map.elem | containers-07 | 14/14 | full | Modelling notes: references are modelled by the mapped value (Option T / Except Exn T); the default-constructed mapped value of operator[] is a parameter; the /8 and /12 precondition (find(k) well-formed with well-defined behaviour) is a predicate parameter of the spec. |
| unord.map.modifiers | containers-07 | 33/33 | full | Modelling notes: the Args... pack / M&& argument is abstracted to the mapped value it constructs; the hint iterator does not affect the abstract result; EmplaceConstructible and is_assignable_v are Prop/Bool parameters of the specs; 'the same as emplace' complexities are recorded as average constant / worst linear from [unord.req]. |
| unord.map.erasure | containers-07 | 1/1 | full |  |
| unord.multimap | containers-07 | 0/0 | full |  |
| unord.multimap.overview | containers-07 | 5/5 | full | Modelling notes (all paragraphs counted): /3 is captured as the rows of the [container.reqmts], [container.alloc.reqmts] and [unord.req] tables, the row(s) each synopsis declaration corresponds to, and the checks that every operation described in this subclause is either absent from every table or (range constructors) carries the additional semantic information stated in [X.cnstr]/3; the requirement tables themselves are owned by other units. |
| unord.multimap.cnstr | containers-07 | 4/4 | full |  |
| unord.multimap.modifiers | containers-07 | 4/4 | full |  |
| unord.multimap.erasure | containers-07 | 1/1 | full |  |
| unord.set.syn | containers-07 | 0/0 | full |  |
| unord.set | containers-07 | 0/0 | full |  |
| unord.set.overview | containers-07 | 5/5 | full | Modelling notes (all paragraphs counted): /3 is captured as the rows of the [container.reqmts], [container.alloc.reqmts] and [unord.req] tables, the row(s) each synopsis declaration corresponds to, and the checks that every operation described in this subclause is either absent from every table or (range constructors) carries the additional semantic information stated in [X.cnstr]/3; the requirement tables themselves are owned by other units. |
| unord.set.cnstr | containers-07 | 4/4 | full |  |
| unord.set.erasure | containers-07 | 1/1 | full |  |
| unord.set.modifiers | containers-07 | 5/5 | full |  |
| unord.multiset | containers-07 | 0/0 | full |  |
| unord.multiset.overview | containers-07 | 5/5 | full | Modelling notes (all paragraphs counted): /3 is captured as the rows of the [container.reqmts], [container.alloc.reqmts] and [unord.req] tables, the row(s) each synopsis declaration corresponds to, and the checks that every operation described in this subclause is either absent from every table or (range constructors) carries the additional semantic information stated in [X.cnstr]/3; the requirement tables themselves are owned by other units. |
| unord.multiset.cnstr | containers-07 | 4/4 | full |  |
| unord.multiset.erasure | containers-07 | 1/1 | full |  |
| container.adaptors | containers-07 | 0/0 | full |  |
| container.adaptors.general | containers-07 | 8/8 | full | Modelling notes: 'qualifies as an input iterator / allocator' and uses_allocator_v are Bool inputs (owned by [container.reqmts], [allocator.uses.trait]); /5 is stated relative to a parameter giving the underlying containers' invalidation behaviour. |
| queue.syn | containers-07 | 0/0 | full | No \pnum; the synopsis is captured as declaration data. Semantics of queue/priority_queue members are in [queue]/[priority.queue], outside this unit. |
| queue | containers-08 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| queue.defn | containers-08 | 1/1 | full | The synopsis is captured as data (MemberDecl synopsis); template-parameter semantics (sequence container requirements, allocator uses-allocator construction) are abstract parameters of SeqContainer, not derived from a C++ type system. |
| queue.cons | containers-08 | 4/4 | full | Constructors are modelled over an abstract sequence container; the requirement that the underlying container is sequence-container-like and the exception-safety guarantees (container construction semantics) are not modelled. |
| queue.cons.alloc | containers-08 | 8/8 | full | Allocator-extended constructors are modelled as participating iff uses_allocator_v is true (allocCtor returns none otherwise); the uses-allocator construction of the underlying container itself is an opaque parameter. |
| queue.mod | containers-08 | 1/1 | full |  |
| queue.ops | containers-08 | 7/7 | full | Operators are total functions on abstract values; comparison of the underlying containers is a parameter. |
| queue.special | containers-08 | 2/2 | full | Complexity is not modelled. |
| priority.queue | containers-08 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| priqueue.overview | containers-08 | 1/1 | full | The heap property is formalised with a heap model over lists (Heap.IsHeap) with a strict weak order parameter instead of a C++ heap implementation; complexity and iterator requirements are not modelled. |
| priqueue.cons | containers-08 | 8/8 | full | Constructors are modelled as make_heap/push_heap over a list representation (makeHeap); container/iterator requirements are parameters. |
| priqueue.cons.alloc | containers-08 | 13/13 | full | As for the non-allocator constructors; uses-allocator participation is modelled by allocCtor. |
| priqueue.members | containers-08 | 6/6 | full | push/pop/top/swap are specified through the heap invariants (push_isHeap, pop_isHeap, top_max) rather than operational container code; complexity is not modelled. |
| priqueue.special | containers-08 | 2/2 | full | Complexity is not modelled. |
| stack.syn | containers-08 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| stack | containers-08 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| stack.general | containers-08 | 1/1 | full | The requirement that the container meets sequence-container requirements with back/push_back/pop_back is a parameter (SeqContainer laws). |
| stack.defn | containers-08 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| stack.cons | containers-08 | 4/4 | full | See queue.cons. |
| stack.cons.alloc | containers-08 | 8/8 | full | See queue.cons.alloc. |
| stack.mod | containers-08 | 1/1 | full |  |
| stack.ops | containers-08 | 7/7 | full | See queue.ops. |
| stack.special | containers-08 | 2/2 | full | Complexity is not modelled. |
| flat.map.syn | containers-08 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| flat.map | containers-08 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| flat.map.overview | containers-08 | 11/11 | full | Formalised (CppStd/Containers/Part08/FlatMapOverview.lean): unique keys (/1, StrictSorted.unique_keys); the iterator requirements (/1, /11) as a RandomAccessIterator/InputIterator structure of operations and laws with the offset-iterator instance (flatMapRandomAccess, flatMapInput, FlatIter.*), and the constexpr iterator requirements (ConstexprIterator, flatMapConstexprIterator, meetsConstexprIteratorReqs); the requirement sets and their three exceptions (/2, meetsReq, noNodeHandleDecls, not_preservesIteratorsOnInsert, insertCost_linear, eraseCost_linear, emplaceHint_eq_emplace); the a_uniq/a_eq split (/3, keyType_valueType and the synopsis guards of FlatMap.lean); which operations are described here (/4, aUniqOps, additionalSemanticsOps, describedHere, describedHere_all); the invariants (/5, Inv); restoration of the invariants on exceptions (/6, Outcome, Restores, Restores2, emplaceOutcome, emplace_inv, moveCtor and its theorems, including the note that restoration may empty the map); the constraints on the underlying container types (/7, ContainerFacts, usable, vector/deque/vector<bool>); ill-formedness (/8, typesWellFormed); undefined behaviour for mismatched container sizes (/9, twoContainerCtorBehavior) and for unsorted or non-unique inputs passed with sorted_unique_t (/10, nonDecreasing, noEquivAdj, increasing, increasing_iff, nonDecreasing_noEquiv_iff, sortedUniqueOk, sortedUniqueBehavior and its theorems). Not modelled: the 'fast retrieval' wording of /1 (no logarithmic-cost search is modelled; the complexity is stated only as the linear bound of /2 for insertion/erasure); the full text of the requirement sets named in /2 (container, reversible, optional, associative) is owned by other subclauses and enters only as the data of meetsReq; the moved-from state of the move constructor after a normal exit (/6) is a parameter. |
| flat.map.defn | containers-08 | 1/1 | full | The synopsis is captured as data (MemberDecl synopsis); the exposition-only containers struct is modelled as parallel key/value lists with iterators as offsets. |
| flat.map.cons | containers-08 | 4/4 | full | Constructors are modelled as sort-then-unique (sortUnique) of the element sequence; requires a strict weak order (StrictWeakOrder comp) for the sortedness theorem. |
| flat.map.cons.alloc | containers-08 | 6/6 | full | Allocator constructors participate iff uses_allocator_v holds for both containers (allocCtor, usesAllocator). |
| flat.map.capacity | containers-08 | 2/2 | full | max_size is min of two parameters. |
| flat.map.access | containers-08 | 16/16 | full | front/back, begin/end iterator invalidation and the iterator typedefs are modelled only as offsets (begin, endPos); the requirements on iterators being random access are not modelled. The transparent overloads (at(K&&), lookup(K&&), operator[](K&&)) are modelled as constrained Option-valued operations agreeing with the ordinary overloads when the converted key has the same find result. |
| flat.map.modifiers | containers-08 | 38/38 | full | Single-element operations are specified as functions on the key/value lists, including the Returns clauses (the iterator returned by emplace/try_emplace/insert_or_assign points to the element with an equivalent key), the Effects clauses (try_emplace leaves the map unchanged, insert_or_assign assigns), the transparent try_emplace/insert_or_assign overloads, swap of the comparison objects (swapAll) and extract (empties the map, returns the containers). Not modelled: the notes/examples, the complexity/exception-safety guarantees; move-only insertion is identified with copy insertion. |
| flat.map.erasure | containers-08 | 5/5 | full | erase_if is modelled as filtering the pairs (eraseIf) with the count theorem, the preservation of the invariants (eraseIf_inv, stable) and the exact number of predicate applications (eraseIfCount: c.size()); the requirement that pred is an invocable predicate type and the complexity are not modelled. |
| flat.multimap | containers-09 | 0/0 | heading | Heading only; the class template is modelled by FlatMultiMapState / FlatKeys from CppStd.Containers.Part09.Flat (CppStd/Containers/Part09/Flat.lean). |
| flat.multimap.overview | containers-09 | 11/11 | full | AdaptorRequirements (container/reversible/optional/associative requirements minus node handles, iterator invalidation and single-element complexity), supportsEquivalentKeys (a_eq), isAllocatorAware, FlatMultiMapInvariants (same number of keys/values, sorted keys, value/key pairing, exception guarantee), underlying_container_requirements (sequence container, random access iterators, noexcept size/max_size), ValueTypeMatches, SameSizes (UB on differing sizes), RequiresSorted (UB for unsorted sorted_equivalent_t/sorted_unique_t), iterators_are_constexpr; the 'pair<Key, T> value_type' paragraph is captured by FlatMultiMapTypes.value_type. |
| flat.multimap.defn | containers-09 | 1/1 | full | Member typedefs (FlatMultiMapTypes) and value_comp() semantics (valueComp_apply', valueComp_swo: a strict weak order). |
| flat.multimap.cons | containers-09 | 4/4 | full | flatMultiMapCtor (initialize from containers and sort with value_comp: invariant flatMultiMapCtor_invariant, length, cost linear when sorted (flatMultiMapCtor_cost_sorted) and N log N otherwise (flatMultiMapCtor_nlogN)); flatMultiMapCtorSorted for sorted_equivalent_t: no sorting, constant cost (flatMultiMapCtorSorted_cost) and the invariants hold for sorted input (flatMultiMapCtorSorted_invariant). |
| flat.multimap.cons.alloc | containers-09 | 6/6 | full | UsesAllocator / allocCtorEnabled (the uses_allocator_v<key_container_type, Alloc> && uses_allocator_v<mapped_container_type, Alloc> constraint); flatMultiMapCtorAlloc equivalent to the non-allocator constructor (alloc_ctor_equivalent, alloc_ctor_invariant) with the same complexity (alloc_ctor_cost_sorted); flatMultiMapCtorSortedAlloc for sorted_equivalent_t (alloc_ctorSorted_equivalent, constant cost alloc_ctorSorted_cost). The remaining iterator-range/from_range/initializer-list overloads are modelled by flatMultiMapCtorRange / flatSetCtorRange / flatMultiSetCtorRange with allocator variants equal to them (paragraph 6); the default, copy and move constructors are outside the list-based model. |
| flat.multimap.erasure | containers-09 | 5/5 | full | flatMultiMapEraseIf (erases elements e with pred(e), returns the count: flatMultiMapEraseIf_count / count', exactly size() predicate applications (flatMultiMapEraseIf_cost via eraseIf_cost_exact), stable (eraseIf_eq_filter), invariants preserved (flatMultiMapEraseIf_invariant, eraseIf_invariants_restored)). |
| flat.set.syn | containers-09 | 0/0 | full | Synopsis operations enumerated as FlatSetOps (size, begin, end, find, count, contains, lower_bound, upper_bound, equal_range, key_comp, erase_if), instantiated as flatSetOps. |
| flat.set | containers-09 | 0/0 | heading | Heading only; modelled by FlatKeys. |
| flat.set.overview | containers-09 | 10/10 | full | All ten paragraphs captured. (1) RandomAccessLaws/offsetOps_laws, at most one of each key (setInvariant_count_le_one), logarithmic find; (2) AdaptorTraits/MeetsAdaptorReqs including the non-allocator-aware note, linear single-element insert/erase including the hinted insert (FlatKeys.insertHint, insertHint_eq_insert, insertHint_linear); (3) a_uniq not a_eq (UniqueKeyInterface, flatSet_providesAUniq), key_type == value_type == Key (flatSetTypes_key_value); (4) the index of described operations with reasons (DescriptionReason, flatSetDescribedOps, DescriptionIndex, flatSet_descriptionIndex); (5) SetInvariant; (6) InvariantRestoration for every modelled member and the move constructor emptying the source (FlatKeys.moveCtor); (7) usable containers; (8) valueTypeRequirement: ill-formed unless Key is KeyContainer::value_type; (9) sortedUniqueBehavior: undefined unless the sorted_unique_t range is sorted and unique (SortedUniquePrecondition, sortedUniquePrecondition_iff); (10) constexpr iterators. Aggregated by FlatSetOverviewSpec/flatSetOverviewSpec (the older FlatSetOverview is kept). |
| flat.set.defn | containers-09 | 0/0 | full | FlatSetTypes (member typedefs) and value_comp() (valueComp_apply'). |
| flat.set.cons | containers-09 | 2/2 | full | flatSetCtor: sorts and erases all but the first of each group of equivalent elements (flatSetCtor_invariant gives SetInvariant), linear when sorted (flatSetCtor_cost_sorted) and N log N otherwise (flatSetCtor_nlogN). The sorted_unique_t constructor is flatSetCtor applied to an already sorted container. |
| flat.set.cons.alloc | containers-09 | 6/6 | full | flatSetCtorAlloc equivalent to flat_set(cont) (flatSetCtorAlloc_equivalent, invariant, same cost flatSetCtorAlloc_cost); flatSetCtorSortedAlloc for sorted_unique_t: linear (flatSetCtorSortedAlloc_linear), SetInvariant preserved (flatSetCtorSortedAlloc_invariant). The remaining iterator-range/from_range/initializer-list overloads are modelled by flatMultiMapCtorRange / flatSetCtorRange / flatMultiSetCtorRange with allocator variants equal to them (paragraph 6); the default, copy and move constructors are outside the list-based model. |
| flat.set.modifiers | containers-09 | 19/19 | full | insert(K&&): TransparentInsert constraints (is_transparent denotes a type, constructible value_type), expects find(x)==find(u) (insertTransparent_expects via EquivHetero), effects (insert_present_unchanged, insert_not_present_sortedLt), returns (insert_return, insertTransparent_return); insert(first,last): effects (insertRange_mem, insertRange_cover), complexity N + M log M (insertRange_nplusmlogm), remarks: intermediate container holds N+M elements (insertRange_intermediate); insert(sorted_unique_t): equivalent when sorted (insertRangeSorted_eq_insertRange), linear (insertRangeSorted_linear); insert_range: same operation on the range, size bound (insertRangeSorted_size_le); swap (swap_spec, swap_involution); extract (extract_spec); replace (replace_spec, replace_invariant). The 'linear in N after the operation' wording is captured as linear in N + M. |
| flat.set.erasure | containers-09 | 5/5 | full | erase_if via FlatKeys.eraseKey / FlatSetOps.erase_if: erases exactly the elements satisfying pred, returns the count (eraseKey_spec, eraseKey_count_eq), exactly size() applications (eraseIf_cost_exact), stable, invariant preserved (eraseKey_sorted), linear cost (eraseKey_linear). |
| flat.multiset | containers-09 | 0/0 | heading | Heading only; modelled by FlatKeys with MultiSetInvariant. |
| flat.multiset.overview | containers-09 | 10/10 | full | All ten paragraphs captured. (1) equivalent keys kept with fast retrieval, count = multiplicity (EquivalentKeyInterface, insertMulti_count, count_spec'); (2) AdaptorTraits/MeetsAdaptorReqs with the non-allocator-aware note and linear single-element insert (insertMulti_linear); (3) a_eq not a_uniq (flatMultiSet_providesAEq), key_type == value_type == Key; (4) index of described operations with reasons (flatMultiSetDescribedOps, flatMultiSet_descriptionIndex); (5) MultiSetInvariant; (6) MultiSetInvariantRestoration for every modelled member and the move constructor; (7) usable containers; (8) valueTypeRequirement; (9) sortedEquivalentBehavior: undefined unless the sorted_equivalent_t range is sorted; (10) constexpr iterators. Aggregated by FlatMultiSetOverviewSpec/flatMultiSetOverviewSpec (the older FlatMultiSetOverview is kept). |
| flat.multiset.defn | containers-09 | 0/0 | full | FlatSetTypes (member typedefs of flat_multiset) and value_comp(). |
| flat.multiset.cons | containers-09 | 2/2 | full | flatMultiSetCtor: sorts with respect to compare keeping duplicates (flatMultiSetCtor_invariant: MultiSetInvariant), N log N (flatMultiSetCtor_nlogN). |
| flat.multiset.cons.alloc | containers-09 | 6/6 | full | flatMultiSetCtorAlloc equivalent to flat_multiset(cont) (flatMultiSetCtorAlloc_equivalent, invariant); flatMultiSetCtorSortedAlloc for sorted_equivalent_t: constant cost (flatMultiSetCtorSortedAlloc_cost), invariant for sorted input. The remaining iterator-range/from_range/initializer-list overloads are modelled by flatMultiMapCtorRange / flatSetCtorRange / flatMultiSetCtorRange with allocator variants equal to them (paragraph 6); the default, copy and move constructors are outside the list-based model. |
| flat.multiset.modifiers | containers-09 | 18/18 | full | All eighteen paragraphs captured. emplace: constraints EmplaceConstructible, effects upper_bound then insert (emplaceMulti_effect), returns an iterator to the inserted element (emplaceMulti_returns), adds a copy (emplaceMulti_count). insert(first,last): effects append/sort new range/merge (insertRangeMulti_asIf, insertAtEnd_foldl), each key's count is the sum of counts (insertRangeMulti_count), size N+M (insertRangeMulti_length), complexity N + M log M (insertRangeMulti_nplusmlogm), remarks 'may allocate memory' via an explicit capacity model (Storage, mergeRequiresBuffer, mergeAllocates_full, mergeNoAllocation, insertRangeMulti_intermediate). insert(sorted_equivalent_t): equivalent for sorted input (insertRangeSortedMulti_eq_insertRangeMulti), linear in N after the operation (insertRangeSortedMulti_linearInAfter). insert_range / insert_range(sorted_equivalent_t): the same operations on the range. swap: swap_spec and the noexcept condition (swapExitsViaException, swap_noexcept_iff). extract: extract_spec, extract_ensures. replace: sortedness as the only precondition (FlatKeys.replaceMulti, replaceMulti_spec). |
| flat.multiset.erasure | containers-09 | 5/5 | full | erase_if: FlatKeys.eraseKey with eraseKey_spec (exactly the elements satisfying pred are erased), eraseKey_count_eq (returns the number erased), exactly size() predicate applications (eraseIf_cost_exact), stable, MultiSetInvariant preserved (eraseKey_sorted), linear (eraseKey_linear). |
| container.adaptors.format | containers-09 | 3/3 | full | AdaptorFormatter: the formatter specializations for queue, priority_queue and stack (paragraph 1), parse equivalent to the underlying formatter's parse (paragraph 2, parse_spec / adaptorFormatter_parse), format equivalent to formatting the underlying container r.c (paragraph 3, format_spec / adaptorFormatter_format). |
| views | containers-09 | 0/0 | heading | Heading only. |
| views.general | containers-09 | 2/2 | full | viewsHeaders (the headers <span> and <mdspan>), headerDefines (what each header defines: span_header_defines_span, mdspan_header_defines_mdspan), dynamic_extent available through both headers (dynamic_extent_both_headers). |
| views.contiguous | containers-10 | 0/0 | full | Section heading only (no numbered paragraphs); the contiguous-access vocabulary it introduces is modeled by the span abstraction state. |
| span.syn | containers-10 | 0/0 | full | Header synopsis (no numbered paragraphs): every entity declared in it is given a signature in Span.lean. |
| views.span | containers-10 | 0/0 | full | Class synopsis and member-type table (no numbered paragraphs); the implementation-defined `span::iterator` is a parameter of the model (recorded as an oracle field). |
| span.overview | containers-10 | 6/6 | full |  |
| span.cons | containers-10 | 27/27 | full |  |
| span.deduct | containers-10 | 2/2 | full |  |
| span.sub | containers-10 | 16/16 | full |  |
| span.obs | containers-10 | 3/3 | full |  |
| span.elem | containers-10 | 12/12 | full |  |
| span.iterators | containers-10 | 6/6 | full |  |
| span.objectrep | containers-10 | 4/4 | full | `sizeof(ElementType)` is an oracle function `Lang.sizeof`. |
| views.multidim | containers-10 | 0/0 | full | Section heading only (no numbered paragraphs). |
| mdspan.overview | containers-10 | 3/3 | full | The general Cartesian index space is modeled with lower bounds 0 (the only case `extents` produces); `IndexSpace.interval` records the half-open intervals. |
| mdspan.syn | containers-10 | 0/0 | full | Header synopsis (no numbered paragraphs). The entries `default_accessor`, `aligned_accessor` and `mdspan` itself are specified in later units (outside this range) and are not declared here. |
| mdspan.extents | containers-10 | 0/0 | full | Class synopsis only (no numbered paragraphs). |
| mdspan.extents.overview | containers-10 | 4/4 | full |  |
| mdspan.extents.expo | containers-10 | 9/9 | full |  |
| mdspan.extents.cons | containers-10 | 13/13 | full | `is_convertible_v`/`is_constructible_v` between extents types are parameters of `Extents.consOther*` (the draft delegates them to the core language). |
| mdspan.extents.obs | containers-10 | 4/4 | full |  |
| mdspan.extents.cmp | containers-10 | 1/1 | full |  |
| mdspan.extents.dextents | containers-10 | 1/1 | full |  |
| mdspan.extents.dims | containers-10 | 1/1 | full |  |
| mdspan.layout | containers-10 | 0/0 | full | Section heading only (no numbered paragraphs). |
| mdspan.layout.general | containers-10 | 2/2 | full | The synopsis's `layout_stride::mapping` and the padded mappings get state structures only; their full specifications ([mdspan.layout.stride], [mdspan.layout.leftpadded], [mdspan.layout.rightpadded]) are outside this unit. |
| mdspan.layout.reqmts | containers-10 | 28/28 | full |  |
| mdspan.layout.policy.reqmts | containers-10 | 1/1 | full | `layout_stride` and the padded policies are not proved to meet the requirements (their mappings are specified in later units). |
| mdspan.layout.policy.overview | containers-10 | 1/1 | full |  |
| mdspan.layout.left | containers-10 | 0/0 | full | Class synopsis only (no numbered paragraphs). |
| mdspan.layout.left.overview | containers-10 | 4/4 | full |  |
| mdspan.layout.left.cons | containers-10 | 16/16 | full |  |
| mdspan.layout.left.obs | containers-10 | 9/9 | full |  |
| mdspan.layout.right | containers-10 | 0/0 | full | Class synopsis only (no numbered paragraphs). |
| mdspan.layout.right.overview | containers-10 | 4/4 | full |  |
| mdspan.layout.right.cons | containers-10 | 16/16 | full |  |
| mdspan.layout.right.obs | containers-10 | 9/9 | full |  |
| mdspan.layout.stride | containers-11 | 0/0 | heading |  |
| mdspan.layout.stride.overview | containers-11 | 4/4 | full |  |
| mdspan.layout.stride.expo | containers-11 | 4/4 | full |  |
| mdspan.layout.stride.cons | containers-11 | 9/9 | full | The 'meets the layout mapping requirements' part of /7 ([mdspan.layout.reqmts], owned by another unit) is a Prop parameter of ConvCtorPre rather than a local definition. |
| mdspan.layout.stride.obs | containers-11 | 9/9 | full |  |
| mdspan.layout.leftpad | containers-11 | 0/0 | full | No paragraphs; the class template is specified generically with layout_right_padded over Padded.Side. |
| mdspan.layout.leftpad.overview | containers-11 | 5/5 | full |  |
| mdspan.layout.leftpad.expo | containers-11 | 2/2 | full | /2 is recommended practice (do not store stride-1 when static-padding-stride is static); captured only as the soundness theorem for the constructor from extents, not for every constructor. |
| mdspan.layout.leftpad.cons | containers-11 | 23/23 | full |  |
| mdspan.layout.leftpad.obs | containers-11 | 11/11 | full |  |
| mdspan.layout.rightpad | containers-11 | 0/0 | full | No paragraphs; the class template is specified generically with layout_left_padded over Padded.Side. |
| mdspan.layout.rightpad.overview | containers-11 | 5/5 | full |  |
| mdspan.layout.rightpad.expo | containers-11 | 2/2 | full | /2 is recommended practice (do not store stride-rm2 when static-padding-stride is static); captured only as the soundness theorem for the constructor from extents, not for every constructor. |
| mdspan.layout.rightpad.cons | containers-11 | 23/23 | full |  |
| mdspan.layout.rightpad.obs | containers-11 | 11/11 | full |  |
| mdspan.accessor | containers-11 | 0/0 | heading |  |
| mdspan.accessor.general | containers-11 | 3/3 | full | /3 only introduces notation (A, a, p, n, i, j); it is reflected in the parameters of AccessorPolicy. |
| mdspan.accessor.reqmts | containers-11 | 11/11 | full | The concepts copyable/common_reference_with/constructible_from and the is_nothrow_* traits (owned by [concepts], [meta]) appear as Boolean inputs. /7 and /11 are captured by ExprOp.EqualityPreserving/ExprOp.Stable over the [concepts.equality]/1-3 vocabulary (OpEq, ptrEq, Store), proved for default_accessor and aligned_accessor with pointer equality (address equality) as the handle equality, on handles of a Store (distinct arrays do not overlap, [basic.stc]/1); for an arbitrary accessor policy they are stated as properties of the model, not proved. |
| mdspan.accessor.default | containers-11 | 0/0 | heading |  |
| mdspan.accessor.default.overview | containers-11 | 4/4 | full |  |
| mdspan.accessor.default.members | containers-11 | 3/3 | full |  |
| mdspan.accessor.aligned | containers-11 | 0/0 | heading |  |
| mdspan.accessor.aligned.overview | containers-11 | 6/6 | full | /6 (example) is covered only by #guard checks of the is_sufficiently_aligned dispatch condition, not by a model of mdspan or the compute functions. |
| mdspan.accessor.aligned.members | containers-11 | 10/10 | full |  |
| mdspan.mdspan | containers-12 | 0/0 | full | Section heading only; its content is the subclauses below. |
| mdspan.mdspan.overview | containers-12 | 5/5 | full | Trivial copyability ([/5]) is modeled structurally: a type is `TriviallyCopyable` when its four special members equal a given bytewise copy of its object representation, and the `mdspan` instance is derived member-wise from the instances for `accessor_type`, `mapping_type` and `data_handle_type`. Since the model is a value model, no type has a non-trivial copy, so the negation of /5 (a specialization that is not trivially copyable) cannot be exhibited. Abstract classes are supplied to the `ElementType` mandate through a `ClassFacts` record (not part of CppStd.Core). |
| mdspan.mdspan.cons | containers-12 | 24/24 | full | The deduction guides are formalized at the level of template-argument deduction (`deduce` maps the argument forms of the nine guides to the deduced `ElementType`, `Extents`, `LayoutPolicy` and `AccessorPolicy`, with their `requires` clauses); overload resolution among the constructors is not modeled. The `std::span`/`std::array` argument forms are modeled by `IndexPack.kind` and `is_convertible_v<OtherIndexTypes, index_type>` by representability in the index type, as the model has no library `span`/`array` types. |
| mdspan.mdspan.members | containers-12 | 16/16 | full | The exception type thrown by at() (out_of_range) is modelled as an Option-valued partiality rather than a C++ exception object. |
| mdspan.sub | containers-12 | 0/0 | heading | Section heading only; its content is the subclauses below. |
| mdspan.sub.overview | containers-12 | 9/9 | full | Integral-constant-like modelling and convertibility to index_type are represented by the two CanonicalIndex constructors (constant wrapper vs dynamic value) rather than by a concept. |
| mdspan.sub.range.slices | containers-12 | 3/3 | full |  |
| mdspan.sub.map.result | containers-12 | 3/3 | full |  |
| mdspan.sub.helpers | containers-12 | 12/12 | full | `canonical-slice-range` (called by `canonical-slice` for ranges) is modeled by the `canonicalRangeSlice` of Sub.lean; representability preconditions are stated on normalized canonical indices (those built from `cw`/`dyn`), the only ones the model constructs. |
| mdspan.sub.canonical | containers-12 | 4/4 | full |  |
| mdspan.sub.extents | containers-12 | 6/6 | full |  |
| mdspan.sub.map | containers-12 | 0/0 | heading | Section heading only. |
| mdspan.sub.map.sliceable | containers-12 | 7/7 | full | The requirement that the result type be a specialization of submdspan_mapping_result holds by construction in the model; the note about argument-dependent lookup is non-normative. No concrete layout is proved to satisfy all sliceable requirements (resultReqs for every slice pack is left as a field). |
| mdspan.sub.map.common | containers-12 | 8/8 | full |  |
| mdspan.sub.map.left | containers-12 | 1/1 | full |  |
| mdspan.sub.map.right | containers-12 | 1/1 | full |  |
| mdspan.sub.map.stride | containers-12 | 1/1 | full |  |
| mdspan.sub.map.leftpad | containers-12 | 1/1 | full |  |
| mdspan.sub.map.rightpad | containers-12 | 1/1 | full |  |
| mdspan.sub.sub | containers-12 | 8/8 | full | The zero_surface example is checked on a 3 x 4 x 5 row-major grid (several examples). |
| mdspan.copy | containers-12 | 6/6 | full | The ExecutionPolicy overloads are the same algorithms with an execution policy parameter, which has no observable effect in the model and is not formalized separately. |
| iterators | iterators-01 | 0/0 | heading | Clause heading only: no paragraphs, tables or entities of its own within the range (its content is the two subclauses below). |
| iterators.general | iterators-01 | 2/2 | full | Paragraph 1 is a descriptive scope statement; it is captured only as the enumeration of the kinds of sequence iterated over and the subclauses that describe them. The summary table's header column is modelled with the usual blank-cell-continues-above reading. |
| iterator.synopsis | iterators-01 | 0/0 | full | No numbered paragraphs. All 152 declarations and the 3 #includes of the synopsis are recorded as structured data (kind, template parameters with constraints and defaults, requires-clauses, parameters, return types, noexcept, namespace, freestanding/exposition-only marks, cross-reference). Semantics are given only for entities the synopsis itself defines: with-reference/can-reference/dereferenceable, iter_reference_t, iter_rvalue_reference_t, iter_common_reference_t, indirect_result_t, projected_value_t, the iterator tag hierarchy, disable_sized_sentinel_for and its two specializations, the three common_type specializations for basic_const_iterator, make_const_iterator/make_const_sentinel, and default template arguments; these rest on parameters (DerefEnv, TraitEnv, CommonEnv, ExprOracle) for facts owned by other subclauses (expression typing, concept satisfaction, common_reference_t, invoke_result_t, common_type). Entities marked 'see below' (concepts, traits, customization point objects, adaptor classes, iterator operations) are declared but not specified: their specifications are in later subclauses outside this line range. The inline constexpr objects default_sentinel and unreachable_sentinel are recorded as declarations only. The types and expressions of declarations are a small local syntax, not the full C++ type system. |
| iterator.requirements | iterators-02 | 0/0 | heading | None. |
| iterator.requirements.general | iterators-02 | 17/17 | full | None. |
| iterator.assoc.types | iterators-02 | 0/0 | heading | None. |
| incrementable.traits | iterators-02 | 3/3 | full | None. |
| readable.traits | iterators-02 | 5/5 | full | None. |
| iterator.traits | iterators-02 | 6/6 | full | None. |
| iterator.cust | iterators-02 | 0/0 | heading | None. |
| iterator.cust.move | iterators-02 | 2/2 | full | None. |
| iterator.cust.swap | iterators-02 | 4/4 | full | None. |
| iterator.concepts | iterators-02 | 0/0 | heading | None. |
| iterator.concepts.general | iterators-02 | 2/2 | full | None. |
| iterator.concept.readable | iterators-02 | 2/2 | full | None. |
| iterator.concept.writable | iterators-02 | 6/6 | full | None. |
| iterator.concept.winc | iterators-02 | 15/15 | full | None. |
| iterator.concept.inc | iterators-02 | 3/3 | full | None. |
| iterator.concept.iterator | iterators-02 | 2/2 | full | None. |
| iterator.concept.sentinel | iterators-02 | 3/3 | full | None. |
| iterator.concept.sizedsentinel | iterators-02 | 5/5 | full | None. |
| iterator.concept.input | iterators-02 | 1/1 | full | None. |
| iterator.concept.output | iterators-02 | 3/3 | full | None. |
| iterator.concept.forward | iterators-02 | 5/5 | full | None. |
| iterator.concept.bidir | iterators-02 | 3/3 | full | None. |
| iterator.concept.random.access | iterators-02 | 2/2 | full | None. |
| iterator.concept.contiguous | iterators-02 | 2/2 | full | None. |
| iterator.cpp17 | iterators-02 | 0/0 | heading | None. |
| iterator.cpp17.general | iterators-02 | 1/1 | full | None. |
| iterator.iterators | iterators-02 | 2/2 | full | None. |
| input.iterators | iterators-02 | 3/3 | full | None. |
| output.iterators | iterators-02 | 2/2 | full | None. |
| forward.iterators | iterators-02 | 6/6 | full | None. |
| bidirectional.iterators | iterators-02 | 2/2 | full | None. |
| random.access.iterators | iterators-02 | 1/1 | full | None. |
| indirectcallable | iterators-02 | 0/0 | heading | None. |
| indirectcallable.general | iterators-02 | 1/1 | full | None. |
| indirectcallable.traits | iterators-02 | 1/1 | full | None. |
| indirectcallable.indirectinvocable | iterators-02 | 1/1 | full | None. |
| projected | iterators-02 | 1/1 | full | None. |
| alg.req | iterators-02 | 0/0 | full | None. |
| alg.req.general | iterators-02 | 2/2 | full | None. |
| alg.req.ind.move | iterators-02 | 3/3 | full | None. |
| alg.req.ind.copy | iterators-02 | 3/3 | full | None. |
| alg.req.ind.swap | iterators-02 | 1/1 | full | None. |
| alg.req.ind.cmp | iterators-02 | 1/1 | full | None. |
| alg.req.permutable | iterators-02 | 1/1 | full | None. |
| alg.req.mergeable | iterators-02 | 1/1 | full | None. |
| alg.req.sortable | iterators-02 | 1/1 | full | None. |
| iterator.primitives | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| iterator.primitives.general | iterators-03 | 1/1 | full |  |
| std.iterator.tags | iterators-03 | 3/3 | full |  |
| iterator.operations | iterators-03 | 7/7 | full |  |
| range.iter.ops | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| range.iter.ops.general | iterators-03 | 2/2 | full |  |
| range.iter.op.advance | iterators-03 | 7/7 | full |  |
| range.iter.op.distance | iterators-03 | 4/4 | full |  |
| range.iter.op.next | iterators-03 | 4/4 | full |  |
| range.iter.op.prev | iterators-03 | 3/3 | full |  |
| predef.iterators | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| reverse.iterators | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| reverse.iterators.general | iterators-03 | 1/1 | full |  |
| reverse.iterator | iterators-03 | 2/2 | full | constexpr-ness of members is not modeled. |
| reverse.iter.requirements | iterators-03 | 2/2 | full |  |
| reverse.iter.cons | iterators-03 | 7/7 | full |  |
| reverse.iter.conv | iterators-03 | 1/1 | full |  |
| reverse.iter.elem | iterators-03 | 3/3 | full | The unspecified return type of operator[] is modeled as the underlying subscript's result type. |
| reverse.iter.nav | iterators-03 | 12/12 | full |  |
| reverse.iter.cmp | iterators-03 | 14/14 | full |  |
| reverse.iter.nonmember | iterators-03 | 7/7 | full |  |
| insert.iterators | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| insert.iterators.general | iterators-03 | 2/2 | full |  |
| back.insert.iterator | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| back.insert.iter.general | iterators-03 | 0/0 | full | Subclause has no numbered paragraph; the synopsis is modeled by BackInsertIterator and insertMemberTypes. |
| back.insert.iter.ops | iterators-03 | 7/7 | full |  |
| back.inserter | iterators-03 | 1/1 | full |  |
| front.insert.iterator | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| front.insert.iter.general | iterators-03 | 0/0 | full | Subclause has no numbered paragraph; the synopsis is modeled by FrontInsertIterator and insertMemberTypes. |
| front.insert.iter.ops | iterators-03 | 7/7 | full |  |
| front.inserter | iterators-03 | 1/1 | full |  |
| insert.iterator | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| insert.iter.general | iterators-03 | 0/0 | full | Subclause has no numbered paragraph; the synopsis is modeled by InsertIterator and insertMemberTypes. |
| insert.iter.ops | iterators-03 | 7/7 | full |  |
| inserter | iterators-03 | 1/1 | full |  |
| const.iterators | iterators-03 | 0/0 | heading | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| const.iterators.general | iterators-03 | 2/2 | full |  |
| const.iterators.alias | iterators-03 | 2/2 | full |  |
| const.iterators.iterator | iterators-03 | 1/1 | full | constexpr-ness of members is not modeled; member constraints are given as separate Boolean constraint definitions. |
| const.iterators.types | iterators-03 | 2/2 | full |  |
| const.iterators.ops | iterators-03 | 26/26 | full |  |
| move.iterators | iterators-04 | 0/0 | heading |  |
| move.iterators.general | iterators-04 | 2/2 | full | Paragraph 2 (example) is rendered only as a range check on integer positions, not as the vector<string> move/copy program. |
| move.iterator | iterators-04 | 2/2 | full |  |
| move.iter.requirements | iterators-04 | 1/1 | full |  |
| move.iter.cons | iterators-04 | 6/6 | full |  |
| move.iter.op.conv | iterators-04 | 2/2 | full |  |
| move.iter.elem | iterators-04 | 2/2 | full |  |
| move.iter.nav | iterators-04 | 11/11 | full |  |
| move.iter.op.comp | iterators-04 | 11/11 | full |  |
| move.iter.nonmember | iterators-04 | 6/6 | full |  |
| move.sentinel | iterators-04 | 2/2 | full |  |
| move.sent.ops | iterators-04 | 5/5 | full |  |
| iterators.common | iterators-04 | 0/0 | heading |  |
| common.iterator | iterators-04 | 3/3 | full |  |
| common.iter.types | iterators-04 | 2/2 | full |  |
| common.iter.const | iterators-04 | 7/7 | full |  |
| common.iter.access | iterators-04 | 5/5 | full |  |
| common.iter.nav | iterators-04 | 5/5 | full |  |
| common.iter.cmp | iterators-04 | 6/6 | full |  |
| common.iter.cust | iterators-04 | 4/4 | full |  |
| default.sentinel | iterators-04 | 1/1 | full |  |
| iterators.counted | iterators-04 | 0/0 | heading |  |
| counted.iterator | iterators-04 | 3/3 | full | Paragraph 2 (example) is rendered as the counted_range instance for n = 10; ranges::copy itself is not modelled. |
| counted.iter.const | iterators-04 | 5/5 | full |  |
| counted.iter.access | iterators-04 | 3/3 | full |  |
| counted.iter.elem | iterators-04 | 5/5 | full |  |
| counted.iter.nav | iterators-04 | 16/16 | full |  |
| counted.iter.cmp | iterators-04 | 6/6 | full |  |
| counted.iter.cust | iterators-04 | 4/4 | full |  |
| unreachable.sentinel | iterators-04 | 2/2 | full | Paragraph 2 (example) is rendered with a local bounded linear search standing in for find. |
| stream.iterators | iterators-04 | 0/0 | full |  |
| stream.iterators.general | iterators-04 | 1/1 | full | The single paragraph is introductory; its example is the toyPartialSum #guard over a toy stream model. |
| istream.iterator | iterators-04 | 0/0 | heading |  |
| istream.iterator.general | iterators-04 | 2/2 | full |  |
| istream.iterator.cons | iterators-04 | 7/7 | full | Constant-expression and triviality remarks (paragraphs 3, 6, 7) are captured as functions of boolean facts about T supplied as parameters. |
| istream.iterator.ops | iterators-04 | 9/9 | full |  |
| ostream.iterator | iterators-04 | 0/0 | heading |  |
| ostream.iterator.general | iterators-04 | 1/1 | full |  |
| ostream.iterator.cons.des | iterators-04 | 2/2 | full |  |
| ostream.iterator.ops | iterators-04 | 3/3 | full |  |
| istreambuf.iterator | iterators-04 | 0/0 | heading |  |
| istreambuf.iterator.general | iterators-04 | 2/2 | full | 'It is impossible to assign a character via an input iterator' is reflected only by the absence of an assignment operation. |
| istreambuf.iterator.proxy | iterators-04 | 1/1 | full |  |
| istreambuf.iterator.cons | iterators-04 | 5/5 | full |  |
| istreambuf.iterator.ops | iterators-04 | 7/7 | full |  |
| ostreambuf.iterator | iterators-04 | 0/0 | heading |  |
| ostreambuf.iterator.general | iterators-04 | 1/1 | full |  |
| ostreambuf.iter.cons | iterators-04 | 4/4 | full |  |
| ostreambuf.iter.ops | iterators-04 | 5/5 | full |  |
| iterator.range | iterators-05 | 23/23 | full | All 23 paragraphs have Lean content. Simplifications: constexpr-ness of the templates is not modelled; class types are described abstractly by which member calls are valid (result type, value, noexcept) rather than derived from class definitions; common_type/make_signed in ssize (/18) are modelled only for signed/unsigned integer and bool size types via a TypeEnv parameter (character and enumeration size types are left to the parameter); array overloads are modelled for lvalue arrays only; reverse_iterator and initializer_list are minimal local models. |
| ranges | ranges-01 | 0/0 | heading |  |
| ranges.general | ranges-01 | 2/2 | full |  |
| ranges.syn | ranges-01 | 2/2 | full | Both numbered paragraphs are formalized. Of the synopsis, the entities specified in this unit (customization point objects, range concepts, associated type aliases, maybe-const, possibly-const-range, enable_borrowed_range specializations) are modelled; the declarations of view_interface, subrange, dangling, elements_of, ranges::to, the view classes and views:: adaptor objects, tuple_size/tuple_element specializations and from_range_t are specified in later subclauses owned by other units and have no declarations here. |
| range.access | ranges-01 | 0/0 | heading |  |
| range.access.general | ranges-01 | 2/2 | full |  |
| range.access.begin | ranges-01 | 4/4 | full |  |
| range.access.end | ranges-01 | 4/4 | full |  |
| range.access.cbegin | ranges-01 | 2/2 | full |  |
| range.access.cend | ranges-01 | 2/2 | full |  |
| range.access.rbegin | ranges-01 | 4/4 | full |  |
| range.access.rend | ranges-01 | 3/4 | partial | /4 (note) is proved by rend_sentinelFor_rbegin for every resolution of ranges::rend by a member or ADL candidate (filtered by sentinel_for<S, decltype(ranges::rbegin(E))>) and for the case where ranges::rbegin(E) is make_reverse_iterator(ranges::end(E)); the one case the draft's bullets leave uncovered, ranges::rbegin(E) found by a member or ADL candidate while ranges::rend(E) falls back to make_reverse_iterator(ranges::begin(E)), is closed only under the hypothesis RbeginNoCandidate (rend_sentinelFor_rbegin_of_noCandidate), since nothing in the bullets relates the two types otherwise. |
| range.access.crbegin | ranges-01 | 2/2 | full |  |
| range.access.crend | ranges-01 | 2/2 | full |  |
| range.prim.size | ranges-01 | 4/4 | full |  |
| range.prim.ssize | ranges-01 | 2/2 | full |  |
| range.prim.size.hint | ranges-01 | 2/2 | full |  |
| range.prim.empty | ranges-01 | 4/4 | full |  |
| range.prim.data | ranges-01 | 4/4 | full |  |
| range.prim.cdata | ranges-01 | 2/2 | full | The /2 note is proved for the as-const-pointer result type (pointer to const); that the pointee is an object type is not proved separately. |
| range.req | ranges-01 | 0/0 | heading |  |
| range.req.general | ranges-01 | 3/3 | full | The /1 sentence on the purpose of the library has no formal content. |
| range.range | ranges-01 | 7/7 | full | Iterator validity after end of lifetime in /4 is an abstract predicate parameter; the /7 example is formalized with an abstract subrange object storing its iterator and sentinel by value, together with the synopsis's enable_borrowed_range specialization. |
| range.approximately.sized | ranges-01 | 2/2 | full |  |
| range.sized | ranges-01 | 4/4 | full |  |
| range.view | ranges-01 | 7/7 | full | The /3 note is derived (movedFrom_destruction_constant) under the explicit state assumption ViewCostsMovedFrom.movedFromStateCopied: objects moved from a moved-from object of an object that contained M elements cost at least destroyMovedFrom M each to destroy; without such an assumption the cost model does not track moved-from states (quadraticDestructionCosts shows 2.3 alone is the operative bound). The shared_ptr and generator examples of /4 are checked as cost models, not as class definitions. |
| range.refinements | ranges-01 | 8/8 | full | The /4 example (standard containers model common_range) is not expressed; containers are outside this unit. |
| range.utility | ranges-02 | 0/0 | heading | Synopsis only (no normative paragraphs); the declared entities are modelled in the modules for the nested subclauses. |
| range.utility.general | ranges-02 | 1/1 | full |  |
| range.utility.helpers | ranges-02 | 1/1 | full |  |
| view.interface | ranges-02 | 0/0 | heading | Synopsis only; the class template is modelled in the modules for view.interface.general and view.interface.members. |
| view.interface.general | ranges-02 | 2/2 | full |  |
| view.interface.members | ranges-02 | 6/6 | full |  |
| range.subrange | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.subrange.general, range.subrange.ctor and range.subrange.access. |
| range.subrange.general | ranges-02 | 1/1 | full |  |
| range.subrange.ctor | ranges-02 | 7/7 | full |  |
| range.subrange.access | ranges-02 | 10/10 | full |  |
| range.dangling | ranges-02 | 3/3 | full |  |
| range.elementsof | ranges-02 | 0/0 | full | Synopsis plus example (no normative paragraphs); the deduction guide and the yield semantics of the example are modelled. |
| range.utility.conv | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.utility.conv.general, range.utility.conv.to and range.utility.conv.adaptors. |
| range.utility.conv.general | ranges-02 | 5/5 | full |  |
| range.utility.conv.to | ranges-02 | 5/5 | full |  |
| range.utility.conv.adaptors | ranges-02 | 2/2 | full |  |
| range.factories | ranges-02 | 0/0 | heading | Synopsis only; the factories are modelled in the modules for range.factories.general through range.istream.iterator. |
| range.factories.general | ranges-02 | 2/2 | full |  |
| range.empty | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.empty.overview and range.empty.view. |
| range.empty.overview | ranges-02 | 2/2 | full |  |
| range.empty.view | ranges-02 | 0/0 | full | Synopsis only (no normative paragraphs); all six static members are modelled. |
| range.single | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.single.overview and range.single.view. |
| range.single.overview | ranges-02 | 3/3 | full |  |
| range.single.view | ranges-02 | 8/8 | full |  |
| range.iota | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.iota.overview through range.iota.sentinel. |
| range.iota.overview | ranges-02 | 4/4 | full |  |
| range.iota.view | ranges-02 | 17/17 | full |  |
| range.iota.iterator | ranges-02 | 21/21 | full |  |
| range.iota.sentinel | ranges-02 | 4/4 | full |  |
| range.repeat | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.repeat.overview through range.repeat.iterator. |
| range.repeat.overview | ranges-02 | 3/3 | full |  |
| range.repeat.view | ranges-02 | 9/9 | full |  |
| range.repeat.iterator | ranges-02 | 17/17 | full |  |
| range.istream | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.istream.overview through range.istream.iterator. |
| range.istream.overview | ranges-02 | 3/3 | full | The example is modelled with a list of values in place of a real `basic_istream`. |
| range.istream.view | ranges-02 | 2/2 | full |  |
| range.istream.iterator | ranges-02 | 5/5 | full |  |
| range.adaptors | ranges-02 | 0/0 | heading | Synopsis only; modelled in the modules for range.adaptors.general and range.adaptor.object. |
| range.adaptors.general | ranges-02 | 4/4 | full |  |
| range.adaptor.object | ranges-02 | 8/8 | full |  |
| range.move.wrap | ranges-02 | 2/2 | full |  |
| range.nonprop.cache | ranges-03 | 2/2 | full | constexpr-ness and the exact overload set of the special members are not modeled; the cache is modeled as an optional value with the stated differences from optional. |
| range.adaptor.helpers | ranges-03 | 0/0 | full | No numbered paragraphs. Synopsis-only helpers; tuple-transform/tuple-for-each are modeled on a heterogeneous tuple with a type-polymorphic function, perfect forwarding and noexcept are not modeled. |
| range.all | ranges-03 | 0/0 | full | No numbered paragraphs. Lists the shared range/iterator model (IterTag, RangeType, ViewType, Rng, Outcome) that the whole unit is built on. |
| range.all.general | ranges-03 | 2/2 | full | all_t alias and the noexcept/constraint propagation of expression-equivalence are captured only through the case selection. |
| range.ref.view | ranges-03 | 3/3 | full | The FUN overload-resolution test of /2 is taken as two Boolean inputs (convertibility, viability of the rvalue overload) rather than derived from an overload-resolution model; enable_borrowed_range and deduction guide are not modeled. |
| range.owning.view | ranges-03 | 2/2 | full | noexcept specifications not modeled. |
| range.as.rvalue | ranges-03 | 0/0 | heading | No numbered paragraphs.  |
| range.as.rvalue.overview | ranges-03 | 3/3 | full | The example's side effect on the moved-from strings is not modeled (only the form selection and reference kinds). |
| range.as.rvalue.view | ranges-03 | 1/1 | full | move_iterator/move_sentinel are minimal local wrappers; their own semantics belong to [move.iterators]. |
| range.filter | ranges-03 | 0/0 | heading | No numbered paragraphs.  |
| range.filter.overview | ranges-03 | 3/3 | full | range adaptor object (pipe syntax, [range.adaptor.object]) is outside this unit; only the call form is modeled. |
| range.filter.view | ranges-03 | 7/7 | full | The amortized-constant-time remark (/5) is modeled as the caching behavior and its invariant, not as a cost bound. |
| range.filter.iterator | ranges-03 | 15/15 | full | /1 is a note (modeled as a behavior classifier). noexcept specifications of iter_move/iter_swap, and the value_type/difference_type/reference type computations, are not modeled; iter_move/iter_swap delegate to parameters. operator-- is specified as a relation plus a fuel-bounded executable loop. |
| range.filter.sentinel | ranges-03 | 4/4 | full |  |
| range.transform | ranges-03 | 0/0 | heading | No numbered paragraphs.  |
| range.transform.overview | ranges-03 | 3/3 | full | range adaptor object pipe syntax is outside this unit. |
| range.transform.view | ranges-03 | 7/7 | full | Const-qualification of the function object (invoking const F&) is represented only by the constraint inputs. |
| range.transform.iterator | ranges-03 | 20/20 | full | noexcept specification of operator* and the difference_type alias are not modeled; value_type is parameterized by remove_cvref and the invoke result type. |
| range.transform.sentinel | ranges-03 | 6/6 | full | Iterator-minus-sentinel is a parameter since the local iterator model only carries sentinel-minus-iterator. |
| range.take | ranges-03 | 0/0 | heading | No numbered paragraphs.  |
| range.take.overview | ranges-03 | 3/3 | full | Evaluation-order side conditions ('indeterminately sequenced', 'evaluated only once') are recorded in docstrings only; element semantics of the forms is given for bounded arguments (plus the unbounded repeat case by its value and count); the result types U are identified by the form constructors. |
| range.take.view | ranges-03 | 2/2 | full | Integer conversions (static_cast between size and difference types) are assumed value-preserving; the element-sequence theorem is proved for the counted_iterator representation, not separately for the sized random-access iterator pair. |
| range.take.sentinel | ranges-03 | 4/4 | full | counted_iterator is a minimal local structure ([iterators.counted]). |
| range.take.while | ranges-03 | 0/0 | heading | No numbered paragraphs.  |
| range.take.while.overview | ranges-03 | 3/3 | full | The istream example is modeled on a list; the 'prints 6' observation is modeled as the element after the one consumed by the failed predicate test. |
| range.take.while.view | ranges-03 | 2/2 | full |  |
| range.take.while.sentinel | ranges-03 | 3/3 | full | The Pred pointer is modeled as an optional predicate (null = none), not as an address. |
| range.drop | ranges-03 | 0/0 | heading | No numbered paragraphs.  |
| range.drop.overview | ranges-03 | 3/3 | full | Evaluation-order side conditions are recorded in docstrings only; element semantics of the forms is given for bounded arguments. |
| range.drop.view | ranges-03 | 4/4 | full | The amortized-constant-time remark (/4) is modeled as caching and its invariant, not as a cost bound; integer conversions assumed value-preserving. |
| range.drop.while | ranges-03 | 0/0 | heading | No numbered paragraphs.  |
| range.drop.while.overview | ranges-03 | 3/3 | full | range adaptor object pipe syntax is outside this unit. |
| range.drop.while.view | ranges-03 | 5/5 | full | The amortized-constant-time remark (/5) is modeled as caching and its invariant, not as a cost bound. |
| range.join | ranges-04 | 0/0 | heading | No numbered paragraphs (heading only). |
| range.join.overview | ranges-04 | 3/3 | full |  |
| range.join.view | ranges-04 | 1/1 | full | The view_interface base class and constexpr/explicit specifiers are not modeled. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.iterator | ranges-04 | 17/17 | full | Ranges are finite lists and iterators are positions, so single-pass invalidation of input iterators is not modeled; operator-> returns the inner position. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.sentinel | ranges-04 | 3/3 | full |  |
| range.join.with | ranges-04 | 0/0 | heading | No numbered paragraphs (heading only). |
| range.join.with.overview | ranges-04 | 3/3 | full | Agreement of the iterator model with the reference semantics (JoinWith.spec) is checked on examples in all four configurations, not proved in general. |
| range.join.with.view | ranges-04 | 2/2 | full | The view_interface base class and the concatable concept's definition ([range.concat.view]) are parameters, not modeled. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.with.iterator | ranges-04 | 16/16 | full | Ranges are finite lists and iterators are positions; common_reference_t conversions in operator*/iter_move are identity in the single-element-type model. Decrementing begin() with a non-empty pattern follows the 'equivalent to' code literally (it yields a pattern position) rather than being classified undefined. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.with.sentinel | ranges-04 | 3/3 | full |  |
| range.lazy.split | ranges-04 | 0/0 | heading | No numbered paragraphs (heading only). |
| range.lazy.split.overview | ranges-04 | 3/3 | full | Agreement with the reference semantics (splitSpec) is checked on examples in every permitted configuration, not proved in general. |
| range.lazy.split.view | ranges-04 | 2/2 | full | require-constant is modeled by an optional static size; the view_interface base class is not modeled. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.lazy.split.outer | ranges-04 | 8/8 | full | Ranges are finite lists and iterators are positions; the search loop takes an explicit iteration bound (end - current). |
| range.lazy.split.outer.value | ranges-04 | 3/3 | full | The view_interface<value_type> base and the noexcept on end() are not modeled. |
| range.lazy.split.inner | ranges-04 | 8/8 | full | The noexcept-specifications of iter_move and iter_swap are not modeled; matchLoop = isPrefixOf is proved assuming == is symmetric. |
| range.split | ranges-04 | 0/0 | heading | No numbered paragraphs (heading only). |
| range.split.overview | ranges-04 | 3/3 | full | Agreement with the reference semantics (splitSpec) and the split/join_with round trip are checked on examples, not proved in general. |
| range.split.view | ranges-04 | 5/5 | full | The amortized-constant-time remark (/4) is captured as the caching behavior of begin() (second call reads the cache), not as a cost model. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.split.iterator | ranges-04 | 5/5 | full |  |
| range.split.sentinel | ranges-04 | 2/2 | full |  |
| range.concat | ranges-05 | 0/0 | full | shared model module CppStd/Ranges/Part05/Model.lean (range concepts, ViewType, Under, Pack) backing the whole unit; the sec2 paragraph itself has no text |
| range.concat.overview | ranges-05 | 2/2 | full |  |
| range.concat.view | ranges-05 | 9/9 | full |  |
| range.concat.iterator | ranges-05 | 43/43 | full | iterator() = default ([range.concat.iterator]/8) is modeled only as the default-constructed state of it_ (parent_ = nullptr has no counterpart in the model); the '= default' postfix operator--(int) and the difference_type/value_type typedefs of the synopsis (/1) are not separately modeled |
| range.counted | ranges-05 | 2/2 | full |  |
| range.common | ranges-05 | 0/0 | heading |  |
| range.common.overview | ranges-05 | 4/4 | full |  |
| range.common.view | ranges-05 | 1/1 | full | const overloads of begin/end share the model of the non-const ones |
| range.reverse | ranges-05 | 0/0 | heading |  |
| range.reverse.overview | ranges-05 | 3/3 | full |  |
| range.reverse.view | ranges-05 | 5/5 | full |  |
| range.as.const | ranges-05 | 0/0 | heading |  |
| range.as.const.overview | ranges-05 | 3/3 | full | the optional/span/ref_view branches are modeled as adaptor kinds without per-branch element reasoning |
| range.as.const.view | ranges-05 | 1/1 | full |  |
| range.elements | ranges-05 | 0/0 | heading |  |
| range.elements.overview | ranges-05 | 4/4 | full |  |
| range.elements.view | ranges-05 | 1/1 | full |  |
| range.elements.iterator | ranges-05 | 22/22 | full |  |
| range.elements.sentinel | ranges-05 | 6/6 | full |  |
| range.enumerate | ranges-05 | 0/0 | heading |  |
| range.enumerate.overview | ranges-05 | 2/2 | full |  |
| range.enumerate.view | ranges-05 | 1/1 | full |  |
| range.enumerate.iterator | ranges-05 | 17/17 | full |  |
| range.enumerate.sentinel | ranges-05 | 6/6 | full |  |
| range.zip | ranges-06 | 0/0 | heading | Section heading only; it has no paragraphs of its own. |
| range.zip.overview | ranges-06 | 2/2 | full |  |
| range.zip.view | ranges-06 | 3/3 | full | size(): the cast to make-unsigned-like-t<common_type_t<...>> is not modeled (sizes are naturals). Concepts on the constituent views are abstracted as Boolean trait records rather than derived from C++ types. |
| range.zip.iterator | ranges-06 | 22/22 | full | Exception specifications are captured as Boolean functions of the constituent traits; difference_type conversions are not modeled (differences are integers). |
| range.zip.sentinel | ranges-06 | 6/6 | full | Return type D (common_type of the difference types) of paragraph 4 is not modeled; differences are integers. |
| range.zip.transform | ranges-06 | 0/0 | heading | Section heading only; it has no paragraphs of its own. |
| range.zip.transform.overview | ranges-06 | 3/3 | full |  |
| range.zip.transform.view | ranges-06 | 1/1 | full | movable-box<F> is modeled by the function it holds; its assignment/emptiness behavior ([range.move.wrap]) is not modeled. |
| range.zip.transform.iterator | ranges-06 | 16/16 | full | The parent pointer is modeled by the function reached through it; invoke result types are abstracted to a Boolean 'is a reference'. |
| range.zip.transform.sentinel | ranges-06 | 4/4 | full |  |
| range.adjacent | ranges-06 | 0/0 | heading | Section heading only; it has no paragraphs of its own. |
| range.adjacent.overview | ranges-06 | 3/3 | full |  |
| range.adjacent.view | ranges-06 | 3/3 | full | size()/reserve_hint(): the casts between ST, CT = common_type_t<ST, size_t> and to-unsigned-like are not modeled (sizes are naturals). |
| range.adjacent.iterator | ranges-06 | 33/33 | full | Paragraphs 13 and 16 ('has well-defined behavior') are expressed through a per-range 'advanceable' predicate supplied by the range model. Exception specifications are Boolean functions of the base traits. |
| range.adjacent.sentinel | ranges-06 | 5/5 | full |  |
| range.adjacent.transform | ranges-06 | 0/0 | heading | Section heading only; it has no paragraphs of its own. |
| range.adjacent.transform.overview | ranges-06 | 3/3 | full | The indeterminate sequencing of E and F in paragraph 2 is recorded as the list of permitted evaluation orders, not tied to an evaluation semantics. |
| range.adjacent.transform.view | ranges-06 | 1/1 | full | movable-box<F> is modeled by the function it holds. |
| range.adjacent.transform.iterator | ranges-06 | 15/15 | full | The parent pointer is modeled by the function reached through it; invoke result types are abstracted to a Boolean 'is a reference'. |
| range.adjacent.transform.sentinel | ranges-06 | 4/4 | full |  |
| range.chunk | ranges-07 | 0/0 | heading |  |
| range.chunk.overview | ranges-07 | 2/2 | full |  |
| range.chunk.view.input | ranges-07 | 6/6 | full | Type-level synopsis details that the List/position model does not represent are not captured: constexpr/explicit specifiers, the member typedefs value_type/difference_type as C++ types, and the view_interface base. |
| range.chunk.outer.iter | ranges-07 | 9/9 | full |  |
| range.chunk.outer.value | ranges-07 | 5/5 | full |  |
| range.chunk.inner.iter | ranges-07 | 12/12 | full |  |
| range.chunk.view.fwd | ranges-07 | 4/4 | full | Type-level synopsis details that the List/position model does not represent are not captured: constexpr/explicit specifiers, the member typedefs value_type/difference_type as C++ types, and the view_interface base. |
| range.chunk.fwd.iter | ranges-07 | 25/25 | full |  |
| range.slide | ranges-07 | 0/0 | heading |  |
| range.slide.overview | ranges-07 | 2/2 | full |  |
| range.slide.view | ranges-07 | 10/10 | full | Type-level synopsis details that the List/position model does not represent are not captured: constexpr/explicit specifiers, the member typedefs value_type/difference_type as C++ types, and the view_interface base. |
| range.slide.iterator | ranges-07 | 28/28 | full | /2 (singular value after an exception) is modelled only abstractly: underlying iterators are integer positions that cannot throw, so the exceptional exit is an explicit Boolean parameter of runMutating rather than derived from the underlying operations. |
| range.slide.sentinel | ranges-07 | 5/5 | full |  |
| range.chunk.by | ranges-07 | 0/0 | heading |  |
| range.chunk.by.overview | ranges-07 | 2/2 | full |  |
| range.chunk.by.view | ranges-07 | 10/10 | full | Type-level synopsis details that the List/position model does not represent are not captured: constexpr/explicit specifiers, the member typedefs value_type/difference_type as C++ types, and the view_interface base. movable-box is modelled as Option without its assignment semantics ([range.move.wrap]). |
| range.chunk.by.iter | ranges-07 | 9/9 | full | parent_ is an address; operations take the pointee view explicitly rather than through a heap model. |
| range.stride | ranges-08 | 0/0 | full |  |
| range.stride.overview | ranges-08 | 3/3 | full |  |
| range.stride.view | ranges-08 | 5/5 | full |  |
| range.stride.iterator | ranges-08 | 27/27 | full |  |
| range.cartesian | ranges-08 | 0/0 | full |  |
| range.cartesian.overview | ranges-08 | 3/3 | full |  |
| range.cartesian.view | ranges-08 | 11/11 | full |  |
| range.cartesian.iterator | ranges-08 | 35/35 | full | /19 (Complexity: constant) is now proved in general: addAssignConstant_eq_addAssign shows that the closed-form evaluation (decodeOrdinal of ordinal + x) equals the /15 definition (next/prev applied /x/ times) for every reachable iterator and every x satisfying the /16 precondition; the executable model is the list-of-offsets abstraction. /13: the void and iterator-returning overloads of operator++(int) are formalized (postIncVoid, postIncIter) and proved to share Effects but to be distinguished by their results (postInc_overloads_distinguished). Tuple heterogeneity: the heterogeneous tuple current_ is formalized as TupleT over per-range iterator types with the offset identification (OffsetType), and nextHT_offsets proves that next<N>() on heterogeneous tuples agrees with the homogeneous nextAt on offsets; prev<N>, distance-from and the other members are still only stated on the offsets abstraction (lifting them to TupleT is mechanical but not yet done). |
| range.cache.latest | ranges-08 | 0/0 | full |  |
| range.cache.latest.overview | ranges-08 | 2/2 | full |  |
| range.cache.latest.view | ranges-08 | 5/5 | full |  |
| range.cache.latest.iterator | ranges-08 | 8/8 | full |  |
| range.cache.latest.sentinel | ranges-08 | 5/5 | full |  |
| range.as.input | ranges-08 | 0/0 | heading |  |
| range.as.input.overview | ranges-08 | 2/2 | full |  |
| range.as.input.view | ranges-08 | 6/6 | full |  |
| range.as.input.iterator | ranges-08 | 11/11 | full |  |
| coro.generator | ranges-09 | 0/0 | full | Heading only (no numbered paragraphs); the declarations listed are the shared abstract machine (coroutine states, active stacks, resumption) used by the subclauses below. Coroutine bodies are modeled as state machines and resumption is fuel-bounded; the language-level coroutine transformation of [dcl.fct.def.coroutine] is assumed, not derived. |
| coroutine.generator.overview | ranges-09 | 2/2 | full | views::take is modeled directly as a bounded iteration loop rather than through a formalization of [range.take]. |
| generator.syn | ranges-09 | 0/0 | full |  |
| coro.generator.class | ranges-09 | 4/4 | full | The derivation of paragraph 3 takes the concept definitions owned by [range.view], [range.refinements], [iterator.concepts] and [concepts.object] as parameters (ConceptEnv), and the type-level facts read off the synopses of generator and its iterator (input_or_output_iterator, sentinel, movable) as hypotheses (GeneratorFacts); the common_reference_with judgment of the implementation stays a parameter (TypeEnv.commonReferenceWith) unless it agrees with [meta.trans.other] (AgreesWithMetaTransOther), whose rules are computed only for reference types and object types with one unqualified type (CommonRef). |
| coro.generator.members | ranges-09 | 12/12 | full | noexcept specifications are not modeled beyond the operations being total and non-throwing in the model. |
| coro.generator.promise | ranges-09 | 22/22 | full | The unspecified awaitable types are modeled by their effects on the machine, not as types with await_ready/await_suspend/await_resume members. Paragraphs 9, 12 and 14 (yield-expression has type void) are captured only as a type-valued function over the overload set. In paragraph 11 the except_ consulted by await_resume is taken to be that of the nested generator's promise. operator new/delete (17-22) are specified on a separate abstract heap and are not threaded through the coroutine machine; allocator behavior is a parameter. |
| coro.generator.iterator | ranges-09 | 10/10 | full | static_cast<reference> is a parameter of deref; the generator object x of the preconditions is identified by its active stack. |
| algorithms | algorithms-01 | 0/0 | heading | Clause heading only; no numbered paragraphs. |
| algorithms.general | algorithms-01 | 2/2 | full | /1 and /2 are captured as data: the Clause's components are the subclauses of the summary table, each available through its block's header; an algorithmic operation is modeled as a fold over a sequence that is either a container's elements or another sequence (iterator range). The algorithms themselves are formalized in their own units. |
| algorithms.requirements | algorithms-01 | 15/15 | full | All 15 paragraphs have content, with abstractions: /2 models only the function-template vs algorithm-function-object classification, not the full [alg.func.obj] rules; /6-/7 model the predicate call on (const-qualified) dereferenced iterators through an abstract call/boolean-testable interface rather than C++ expression semantics; /8's reference_wrapper remark is a note and is not modeled; /11's `b - a` is specified relationally and computed with a fuel-bounded search. |
| algorithms.parallel | algorithms-01 | 0/0 | heading | Subclause heading only; its content is in the nested subclauses. |
| algorithms.parallel.defns | algorithms-01 | 5/5 | full | /1 is captured as data (the components of [algorithms.parallel], 'in parallel' = an execution leaving the calling thread, with theorems linking it to the policies; an operation on a split sequence). In /3 the required iterator operations are derived from the category implied by the template parameter name; the element/invocable operations still depend on each algorithm's specification. In /5 'specified to synchronize' is derived from a synchronization specification relation (SyncSpec); the facts of that relation are the draft's text in other clauses and are data (stdSyncSpec). |
| algorithms.parallel.user | algorithms-01 | 1/1 | full |  |
| algorithms.parallel.exec | algorithms-01 | 10/10 | full | Executions are modeled abstractly as invocations with thread ids and time intervals; 'unordered fashion' and 'unspecified threads' are captured as the absence of constraints. Forward progress guarantees of [intro.progress] are an enumeration, not a scheduler model; /9 is a predicate on a finite trace of the invoking thread. Deadlock in the notes is illustrated by examples only. |
| algorithms.parallel.exceptions | algorithms-01 | 2/2 | full | Availability of temporary memory is an input; when both the /1 and /2 conditions arise the model lists both prescribed exits without ordering them. |
| algorithms.parallel.overloads | algorithms-01 | 4/4 | full | /2's identity of semantics is stated over an abstract argument/result relation; 'unless otherwise specified' is an explicit override parameter. /3 complexity uses functions of a single input size. |
| execpol | algorithms-01 | 0/0 | heading | Subclause heading only; its content is in the nested subclauses. |
| execpol.general | algorithms-01 | 1/1 | full | 'Declared in header <execution>' is not separately modeled; the note on additional policies is modeled by ExecutionPolicy.implDefined. |
| execpol.type | algorithms-01 | 3/3 | full | UnaryTypeTrait is modeled minimally (base characteristic only), not the full [meta.rqmts] requirements. |
| execpol.seq | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.par | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.parunseq | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.unseq | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.objects | algorithms-01 | 1/1 | full | Initializers are unspecified in the draft and not modeled. |
| algorithm.syn | algorithms-02 | 0/0 | full | The subclause has no numbered paragraphs; it is one code block (the <algorithm> synopsis, lines 804-4199). All 644 declarations in it (1 include, 9 class templates, 35 alias templates, 3 exposition-only concepts, 1 exposition-only class, 595 function templates) are modelled as structured signature data with namespace, owning subclause and freestanding annotation, together with the meaning of the freestanding annotations, execution-policy overload classification and a name-resolution/arity check. Not captured: the semantics of each algorithm (Preconditions/Effects/Returns/Complexity), which the draft gives in the later subclauses the synopsis points to, not in this range; the definitions of concepts and templates from other headers, represented only as name/arity/owner tables; 'see below' types are a marker, not resolved; the template parameters at draft line 3111 are separated by a comma the draft omits; the range overload of ranges::search_n at line 1610 is recorded as written (it names an undeclared I) and is the single declaration the scope check rejects. |
| algorithms.results | algorithms-03 | 1/1 | full |  |
| alg.nonmodifying | algorithms-03 | 0/0 | heading | Heading only ([alg.nonmodifying] has no numbered paragraphs); the shared model of the synopsis (overloads, iterator categories, the "Let E be" expressions, positions) is in Common, Scan and Scan2. |
| alg.all.of | algorithms-03 | 3/3 | full |  |
| alg.any.of | algorithms-03 | 3/3 | full |  |
| alg.none.of | algorithms-03 | 3/3 | full |  |
| alg.contains | algorithms-03 | 4/4 | full |  |
| alg.foreach | algorithms-03 | 38/38 | full |  |
| alg.find | algorithms-03 | 3/3 | full |  |
| alg.find.last | algorithms-03 | 3/3 | full |  |
| alg.find.end | algorithms-03 | 3/3 | full |  |
| alg.find.first.of | algorithms-03 | 4/4 | full |  |
| alg.adjacent.find | algorithms-03 | 3/3 | full |  |
| alg.count | algorithms-03 | 3/3 | full |  |
| alg.mismatch | algorithms-03 | 5/5 | full |  |
| alg.equal | algorithms-03 | 3/3 | full |  |
| alg.is.permutation | algorithms-03 | 7/7 | full |  |
| alg.search | algorithms-03 | 12/12 | full | The "with a searcher" overload (/11–12) is modelled as the same search function; the complexity of search is stated as N * (N2 - N + 1) applications only for the non-empty-pattern case. |
| alg.starts.with | algorithms-03 | 2/2 | full |  |
| alg.ends.with | algorithms-03 | 8/8 | full |  |
| alg.fold | algorithms-03 | 11/11 | full | The exposition-only concepts indirectly-binary-left/right-foldable (type-level constraints on F) are not stated as declarations: the model fixes the type of the folded function, so the constraint is carried by the type. |
| alg.modifying.operations | algorithms-04 | 0/0 | heading | Introductory heading only; no numbered paragraphs or declarations. |
| alg.copy | algorithms-04 | 30/30 | full | All five overloads (copy, copy with execution policy, copy_n, copy_if, copy_backward) with Preconditions, Effects, Returns and Complexity; parallel/non-overlap precondition modelled as a capacity bound. [alg.copy]/10 Size mandate captured. |
| alg.move | algorithms-04 | 17/17 | full | move, move with execution policy and move_backward as copy with a move Assign; Preconditions, Effects, Returns, Complexity. |
| alg.swap | algorithms-04 | 7/7 | full | swap_ranges and iter_swap with Preconditions, Effects (elementwise), Returns and Complexity; [alg.swap]/7 ValueSwappable precondition noted. |
| alg.transform | algorithms-04 | 6/6 | full | Unary and binary transform (all six overloads) with Definitions, Preconditions, Effects, Returns, Complexity and Remarks (in-place). |
| alg.replace | algorithms-04 | 12/12 | full | replace, replace_if, replace_copy, replace_copy_if and the ranges overloads: Effects (elementwise), Returns, Complexity, Mandates, Remarks. |
| alg.fill | algorithms-04 | 5/5 | full | fill and fill_n: Definitions (N), Mandates, Effects, Returns, Complexity. |
| alg.generate | algorithms-04 | 6/6 | full | generate and generate_n: Definitions, Mandates, Effects, Returns, Complexity; the Remarks paragraph on stateful generators is only noted. |
| alg.remove | algorithms-04 | 15/15 | full | remove, remove_if, remove_copy, remove_copy_if: stable Effects (Subsequence), Returns, Complexity, Remarks. |
| alg.unique | algorithms-04 | 12/12 | full | unique and unique_copy: Effects against the original predecessor, stable (Subsequence), Returns, Complexity, Remarks. |
| alg.reverse | algorithms-04 | 14/14 | full | reverse and reverse_copy (both overload sets): Effects, Returns, Complexity, Preconditions; the swap count (last-first)/2 stated. |
| alg.rotate | algorithms-04 | 18/18 | full | rotate and rotate_copy for all overloads: Effects (elementwise, with % (last-first)), Returns, Complexity bound, Preconditions. |
| alg.random.sample | algorithms-04 | 6/6 | full | sample: Mandates, Preconditions, Effects (stable subsequence of size min(n, last-first)), Returns, Complexity; equal probability modelled as equal seed counts over a finite uniform random source. |
| alg.random.shuffle | algorithms-04 | 5/5 | full | shuffle: Preconditions, Effects (permutation with equal probability via equal seed counts), Returns, Complexity; (last-first)-1 swaps stated as a spec field. |
| alg.shift | algorithms-04 | 8/8 | full | shift_left and shift_right: Preconditions, Effects (elementwise), Returns, Complexity. |
| alg.sorting | algorithms-04 | 0/0 | heading | Heading only; content is in [alg.sorting.general] and later units. |
| alg.sorting.general | algorithms-04 | 8/8 | full | Compare, operator< defaults, strict weak ordering (irreflexive, comp and equiv transitive) with the noted consequences (equiv is an equivalence relation, comp respects equiv, trichotomy), sorted with respect to comp/proj, partitioned with respect to pred/proj. |
| alg.sort | algorithms-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| sort | algorithms-05 | 5/5 | full | All five paragraphs are formalized: the result is a sorted permutation (/3, /4) and the model meets the O(N log N) comparison bound (/5): sortCount_le proves at most 3 N log2 N comparisons for the merge sort, which is BigO of the recorded bound. |
| stable.sort | algorithms-05 | 6/6 | full | All six paragraphs are formalized: sorted permutation, stable (sort_stable, /6 Remarks Stable), returns last and the N log2 N comparison bound with enough extra memory (sortCount_le, the model is a merge sort). The in-place fallback bound N log2^2 N of /5 (not enough memory) is not formalized. |
| partial.sort | algorithms-05 | 7/7 | full |  |
| partial.sort.copy | algorithms-05 | 7/7 | full |  |
| is.sorted | algorithms-05 | 9/9 | full |  |
| alg.nth.element | algorithms-05 | 7/7 | full |  |
| alg.binary.search | algorithms-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| alg.binary.search.general | algorithms-05 | 1/1 | full |  |
| lower.bound | algorithms-05 | 4/4 | full |  |
| upper.bound | algorithms-05 | 4/4 | full |  |
| equal.range | algorithms-05 | 4/4 | full |  |
| binary.search | algorithms-05 | 4/4 | full |  |
| alg.partitions | algorithms-05 | 26/26 | full |  |
| alg.merge | algorithms-05 | 14/14 | full |  |
| alg.set.operations | algorithms-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| alg.set.operations.general | algorithms-05 | 1/1 | full |  |
| includes | algorithms-05 | 4/4 | full |  |
| set.union | algorithms-05 | 6/6 | full |  |
| set.intersection | algorithms-05 | 6/6 | full |  |
| set.difference | algorithms-05 | 6/6 | full |  |
| set.symmetric.difference | algorithms-05 | 6/6 | full |  |
| alg.heap.operations | algorithms-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| alg.heap.operations.general | algorithms-05 | 3/3 | full |  |
| push.heap | algorithms-05 | 5/5 | full | All five paragraphs are formalized: the result is a heap containing the new element (pushHeapAlgorithm_heap), the permutation, length, returns and the log2(last - first) comparison bound (pushHeapCount_le). |
| pop.heap | algorithms-05 | 5/5 | full | All five paragraphs are formalized: the swap and that [first, last - 1) is a heap (popHeap_heap), returns, and the draft's comparison bound 2 log(last - first) (popHeapAlgorithm_count_log2). |
| make.heap | algorithms-05 | 5/5 | full |  |
| sort.heap | algorithms-05 | 5/5 | full | All five paragraphs are formalized: the result is a sorted permutation of the heap (sortHeap_sorted, sortHeapAux_sorted), returns, and the draft's comparison bound 2N log N (sortHeapAlgorithm_count_log2). |
| is.heap | algorithms-05 | 9/9 | full |  |
| alg.min.max | algorithms-06 | 32/32 | full |  |
| alg.clamp | algorithms-06 | 5/5 | full |  |
| alg.lex.comparison | algorithms-06 | 5/5 | full |  |
| alg.three.way | algorithms-06 | 5/5 | full |  |
| alg.permutation.generators | algorithms-06 | 10/10 | full |  |
| numeric.ops.overview | algorithms-06 | 0/0 | heading |  |
| numeric.ops | algorithms-06 | 0/0 | heading | Section heading only. |
| numeric.ops.general | algorithms-06 | 1/1 | full |  |
| numerics.defns | algorithms-06 | 2/2 | full |  |
| accumulate | algorithms-06 | 2/2 | full | [] |
| reduce | algorithms-06 | 9/9 | full | Mandates (convertibility of binary_op results to T) and Expects paragraphs (MoveConstructible, non-modification) are not modelled as type constraints. |
| inner.product | algorithms-06 | 2/2 | full | Expects paragraph is not modelled. |
| transform.reduce | algorithms-06 | 11/11 | full | Mandates/Expects (convertibility, MoveConstructible, non-modification) and the Remarks on order of evaluation/unspecified are not modelled; only Effects (for all four overloads) are. |
| partial.sum | algorithms-06 | 6/6 | full | Expects (T MoveConstructible) not modelled. |
| exclusive.scan | algorithms-06 | 9/9 | full |  |
| inclusive.scan | algorithms-06 | 10/10 | full |  |
| transform.exclusive.scan | algorithms-06 | 7/7 | full |  |
| transform.inclusive.scan | algorithms-06 | 8/8 | full |  |
| adjacent.difference | algorithms-06 | 8/8 | full |  |
| numeric.iota | algorithms-06 | 4/4 | full |  |
| numeric.ops.gcd | algorithms-06 | 4/4 | full | /4 Throws: Nothing is not modelled (no exception model). |
| numeric.ops.lcm | algorithms-06 | 4/4 | full | /4 Throws: Nothing is not modelled (no exception model). |
| numeric.ops.midpoint | algorithms-06 | 7/7 | full | The floating-point remark "at most one inexact operation" is not modelled (no floating-point model); no-overflow is captured by the unbounded Int definition and `midpoint_mem_interval_*`. |
| numeric.sat | algorithms-06 | 0/0 | heading |  |
| numeric.sat.func | algorithms-06 | 11/11 | full |  |
| numeric.sat.cast | algorithms-06 | 2/2 | full |  |
| specialized.algorithms | algorithms-07 | 0/0 | full | No numbered paragraphs; the subclause is the union of its children. The names it declares are the Entity enumeration. |
| specialized.algorithms.general | algorithms-07 | 4/4 | full | Storage is an abstract finite list of cells, one per non-array object; potentially-overlapping subobjects of the note in /3 are not modelled (only whole-cell lifetime replacement). constexpr-ness is not modelled. |
| special.mem.concepts | algorithms-07 | 12/12 | full | The standard iterator/range concepts (input_iterator, sentinel_for, range, ...) are owned by [iterator.concepts]/[range.req] and appear as Prop fields of the model structures, not as definitions. The notes /5, /7, /9 are covered only by analogy with the theorem for /3. |
| uninitialized.construct.default | algorithms-07 | 4/4 | full | Iterators are cell indices into one abstract memory; the requires-clauses (default_initializable etc.) are not checked, the element type's initialization behaviour is the ElemType parameter. ExecutionPolicy overloads are not distinguished from the sequential ones. |
| uninitialized.construct.value | algorithms-07 | 4/4 | full | Same abstractions as [uninitialized.construct.default]. |
| uninitialized.copy | algorithms-07 | 10/10 | full | Source and destination live in the same abstract memory of one element type (no converting construction from a different source type); requires-clauses (constructible_from) are not checked; ExecutionPolicy overloads are not distinguished. |
| uninitialized.move | algorithms-07 | 10/10 | full | Same abstractions as [uninitialized.copy]. ranges::iter_move is modelled as deref-move (customized iter_move is not). The notes /5 and /10 (moved-from state left after an exception) are shown by #guard examples, not a general theorem. |
| uninitialized.fill | algorithms-07 | 4/4 | full | Same abstractions as [uninitialized.construct.default]; construction from x is the element type's copy operation. |
| specialized.construct | algorithms-07 | 3/3 | full | Well-formedness of the placement new-expression ([expr.new], [dcl.init]) is a Bool parameter, and the outcome of the direct-initialization is a parameter of constructAt. constexpr evaluation is not modelled. |
| specialized.destroy | algorithms-07 | 5/5 | full | Destructors are assumed not to throw and have no effect other than ending the lifetime; the destructible / nothrow-input-iterator requires-clauses are not checked; ExecutionPolicy overloads are not distinguished. |
| alg.rand | algorithms-07 | 0/0 | full | No numbered paragraphs. |
| alg.rand.general | algorithms-07 | 1/1 | full |  |
| alg.rand.generate | algorithms-07 | 8/8 | full | output_range, uniform_random_bit_generator and invocable are Prop parameters (owned by other subclauses). Whether the member generate_random expressions are well-formed is modelled by presence of the member; the bound on N in the span bullet is not constrained. Exceptions from the generator are not modelled. |
| alg.c.library | algorithms-07 | 4/4 | full | The C semantics delegated by /3 (ISO C 7.24.6) are an approximation written from the C library description: typed lists stand in for void*/nmemb/size byte arrays, and the result pointer is an element index. Behaviour of C's bsearch/qsort on inputs violating C's own requirements (unpartitioned array, inconsistent comparison) is not classified as undefined. The trivially-copyable property of /2 is a Bool parameter. |
| strings | strings-01 | 0/0 | heading | Clause heading only ([strings], line 2): no numbered paragraphs; its content is the subclauses below. |
| strings.general | strings-01 | 2/2 | full | /1 is `CharLike`/`IsCharacter` (the element-type domain) and `ClauseComponent` (a component denotes a sequence of its char-like element type), instantiated for `basic_string_view` and `basic_string`; /2 is the summary table [strings.summary] as data with its header rows. |
| char.traits | strings-01 | 0/0 | heading | Subclause heading only ([char.traits], line 28): no numbered paragraphs. |
| char.traits.general | strings-01 | 3/3 | full | /1: `char_traits<charT>` is a class template whose five specializations meet the traits requirements (`CharTraitsSpecialization`, `specializations_meet_requirements`). /2: the string, string view and iostream templates take their semantics from the members of `traits` (`TraitsConsumer`, the typedef-name and member-function name lists, `TraitsExpr.name` and the fact that the names are exactly the names of the traits expressions, `TraitsReq` as the semantics). /3: `(C, X)` is passed as `(charT, traits)` (`TraitsPair`); the program is ill-formed if `X::char_type` is not `C` (`TraitsPair.requirement`), and a pair generates a `basic_string_view` specialization iff it is well-formed (`viewSpecialization_exists`). The iostream templates of [input.output] are only named, since they are specified outside this unit. |
| char.traits.require | strings-01 | 2/2 | full | Table [char.traits.req] is captured row by row as the fields of `TraitsReq` (with the iff-forms of compare/find/length proved as separate theorems), /1 (no exception exits) as `noException`, /2 (copy/move precondition) as `CopyPrecond`. The expressions are an inductive `TraitsExpr` rather than real C++ expressions; `state_type` requirements are in `StateTypeReq` ([char.traits.typedefs]). |
| char.traits.typedefs | strings-01 | 2/2 | full | /1's typedef table is the `Traits` structure; /2 (the four expressions on `state_type`) is `StateTypeReq`. `int_type` representing `char_type` values plus `eof()` ([char.traits.typedefs]/1 for int_type) is `IntTypeRepresents`. |
| char.traits.specializations | strings-01 | 0/0 | heading | Subclause heading only ([char.traits.specializations], line 247): no numbered paragraphs. |
| char.traits.specializations.general | strings-01 | 1/1 | full | /1 (five specializations defined in <string>, freestanding, comparison_category strong_ordering) is fully captured; the 'freestanding' property is only recorded in the <string> synopsis data of [string.syn]. |
| char.traits.specializations.char | strings-01 | 3/3 | full | The implementation-defined `X::length` and `EOF` are parameters of `CharTraitsChar` with the Table [char.traits.req] row as a field; eq/lt/assign on code units, to_char_type/to_int_type, eq_int_type and not_eof are executable and their requirements proved (`charTraits_char_req`). The sizes of `int` and `EOF`'s value are `Implementation`/`EOF` parameters. |
| char.traits.specializations.char8.t | strings-01 | 2/2 | full | Captured as for char; 'EOF is not a valid UTF-8 code unit' is proved relative to the list of UTF-8 code unit values (`Utf8CodeUnits`). |
| char.traits.specializations.char16.t | strings-01 | 2/2 | full | Captured as for char; 'EOF is not a UTF-16 code unit' is proved relative to `Utf16CodeUnits` (the surrogate range is excluded by the draft's list of code units). |
| char.traits.specializations.char32.t | strings-01 | 2/2 | full | Captured as for char; 'EOF is not a Unicode code point' is proved relative to `UnicodeCodePoint`. |
| char.traits.specializations.wchar.t | strings-01 | 2/2 | full | Captured as for char; the value of WEOF and the width of wchar_t are `Implementation`/`EOF` parameters. |
| string.view | strings-01 | 0/0 | heading | Subclause heading only ([string.view], line 517): no numbered paragraphs. |
| string.view.general | strings-01 | 2/2 | full | /1 (view of a constant contiguous sequence of char-like objects, first element at position zero) and /2 (implicit conversion from `const charT*` etc., used by non-template functions taking `basic_string_view`) are both captured. |
| string.view.synop | strings-01 | 1/1 | full | The synopsis is data (kinds, names, owning subclauses); the typedef-names for the five character types are proved to be the expected specializations. The paragraph itself (/1: the synopsis listing) has no other normative content; `ranges::enable_view`/`enable_borrowed_range` variables are listed only. |
| string.view.template | strings-01 | 0/0 | full | Heading only; the class template's members are specified in the subclauses below. The exposition-only members `size_`/`data_` of the class definition are the `StringView` structure. |
| string.view.template.general | strings-01 | 5/5 | full | /1 (traits requirements), /2 (invalidation of pointers into the range), /3 (O(1) complexity), /4 (structural, trivially copyable via Lang oracles), /5 (template-argument-equivalence) are captured; invalidation is modelled as a relation on memory changes, not on a C++ object model. |
| string.view.cons | strings-01 | 14/14 | full | Paragraphs /1–/14 are formalized: ensures of the default constructor, preconditions (valid ranges, discharged in the address model), effects, throws and complexity of the four constructors plus the deleted `nullptr_t` constructor and copy assignment; the Constraints bullets (contiguous_iterator, sized_sentinel_for, ranges concepts, convertibility) are `Lang`-style predicates in `IteratorPair`/`RangeSource`, and for the `(R&&)` constructor also the evaluated `RangeConstraints` on the C++ types. /11 (`d`, an lvalue of type `remove_cvref_t<R>`) is `RangeSource.d` and `removeCvref`: the constraints of /12 that mention `d` are stated on `remove_cvref_t<R>`. |
| string.view.deduct | strings-01 | 2/2 | full | Both deduction guides are captured with their constraints as `Lang` oracles. |
| string.view.iterators | strings-01 | 6/6 | full | /1 (const_iterator requirements) and /2 (container iterator requirements) are predicates over `Lang` oracles; /3-/6 (begin/cbegin, end/cend, rbegin/crend, rend/crend) are executable with their returns proved, including the `addressof(*begin()) == data_` clause when non-empty. |
| string.view.capacity | strings-01 | 3/3 | full | `max_size()` is an implementation parameter (`MaxSizeValid`); size, length and empty are executable. |
| string.view.access | strings-01 | 13/13 | full | All 13 paragraphs: hard preconditions as predicates (/1, /6, /9), returns of operator[], at, front, back and data (/2, /4, /7, /10, /12), throws-nothing (/3, /8, /11) and at's out_of_range (/5); the note /13 (data() need not be null-terminated) is captured as the existence of a view whose buffer is not terminated by charT(). |
| string.view.modifiers | strings-01 | 5/5 | full | All 5 paragraphs: hard preconditions (n <= size()) as predicates, effects of remove_prefix/remove_suffix as the resulting (data_, size_) with element theorems, and swap exchanging the two values (involutive). |
| string.view.ops | strings-01 | 28/28 | full | All 28 paragraphs: copy (rlen, valid-range precondition, effects via traits::copy, returns rlen, throws out_of_range, O(rlen)); substr (rlen, effects, returns, throws); compare and its five overloads (rlen, effects via traits::compare, the result table, O(rlen)); starts_with/ends_with/contains for the view, charT and const charT* overloads, each with an iff-characterization in terms of traits::eq (under the hypothesis that traits::compare is pointwise traits::eq). |
| string.view.find | strings-01 | 20/20 | full | All 20 paragraphs: /1 complexity O(size()*str.size()) is a cost function with a proved bound on the number of predicate evaluations for the forward searches; /2 (the const charT*, (const charT*, n) and charT overloads of the six operations are the view overloads) is captured by `findF` and its three overload lemmas; for each of find, rfind, find_first_of, find_last_of, find_first_not_of and find_last_not_of the draft's definition of xpos, its determination and its return (xpos or npos) are proved as iff specifications of the executable operation. |
| string.view.comparison | strings-01 | 5/5 | full | The six operators are defined through `compare`; operator<=> (/6–/8) uses `traits::comparison_category` when it denotes a comparison category type (a `Lang` oracle), otherwise `weak_ordering`; the note on `type_identity_t` is not normative. `static_cast<R>` is modelled by the three-valued `Ordering`. |
| string.view.io | strings-01 | 2/2 | full | The formatted output requirements ([ostream.formatted.reqmts]) are parameters (`Padding`, `OutputStream.sputn`); the inserter is captured as forming `seq`, padding, inserting `max(width, size)` characters and resetting `width(0)`. |
| string.view.hash | strings-01 | 1/1 | full | 'The specialization is enabled' ([unord.hash]) is modelled by the `ViewHash` structure (the hash function object for a specialization); the note that the hash equals that of the corresponding string is stated for hash functions determined by the element sequence. |
| string.view.literals | strings-01 | 5/5 | full | The five `operator""sv` literals are captured as the `(str, len)` constructor; the 'using namespace string_view_literals' remark of the synopsis is not modelled. |
| string.classes | strings-01 | 0/0 | heading | Subclause heading only ([string.classes], line 1772): no numbered paragraphs. |
| string.classes.general | strings-01 | 1/1 | full | Fully captured. |
| string.syn | strings-01 | 0/0 | full | Heading only as a paragraph count; the synopsis itself is transcribed as data (declaration kinds, names, owning subclauses, freestanding markers), not as signatures of the later units' specifications. |
| basic.string | strings-01 | 0/0 | heading | Subclause heading only ([basic.string], line 2012): no numbered paragraphs; the class definition members belong to later units. |
| basic.string.general | strings-01 | 5/5 | full | /1 (sequence of char-like objects, first at position zero) and /2 (contiguous container) are captured by the `BasicString` structure with `Lang` oracles; /3 (valid range, null terminator, size() <= capacity(), undefined behaviour on modifying the terminator) is `StringInvariants` and the `NullTerminatorModificationIsUb` oracle; /4 (size_type of a deduction guide is that of the deduced type) and /5 (iterator/const_iterator are constexpr iterators) are captured as `StringDeductionGuide` and `BasicStringIteratorTypes`. |
| string.require | strings-01 | 4/4 | full | /1 (length_error), /2 (no other effect on throw), /3 (allocator use, ill-formedness) and /4 (invalidation) are captured; allocator facts are `Lang` oracles. |
| string.cons | strings-02 | 36/36 | full | All 36 paragraphs have content. Approximations: allocator-thrown exceptions (bad_alloc) and element-wise construction via allocator_traits are not modeled; iterator-pair and range constructors take the already-traversed character sequence; deduction guides are captured only through their Constraints. |
| string.iterators | strings-02 | 4/4 | full | Iterators are modeled as distances from begin(); iterator category/type aliases are not modeled. |
| string.capacity | strings-02 | 20/20 | full | All 20 paragraphs have content. Paragraph 11 (recommended practice) is formalized in CppStd/Strings/Part02/Overwrite.lean on a model of the object's physical storage (Layout): 'p into internal storage' (IntoStorage) is shown feasible and to meet the /7 requirements on p, the in-place strategy (inPlace) is shown to yield exactly the abstract resize_and_overwrite value, to keep the capacity/storage (no allocation) when n <= capacity(), to need a larger storage otherwise, and restoring *(p + r) to charT() is shown necessary for the data()[size()] == charT() invariant. Copy counts are expressed only through p being the storage prefix (no byte-level cost model). |
| string.access | strings-02 | 10/10 | full |  |
| string.modifiers | strings-02 | 0/0 | heading | Heading only; no paragraphs. |
| string.op.append | strings-02 | 6/6 | full |  |
| string.append | strings-02 | 18/18 | full | Iterator-pair/range arguments are taken as the already-traversed character sequence. |
| string.assign | strings-02 | 17/17 | full | Iterator-pair/range arguments are taken as the already-traversed character sequence. |
| string.insert | strings-02 | 28/28 | full | When both the out_of_range and length_error conditions hold the draft gives no order; the model reports out_of_range. |
| string.erase | strings-02 | 14/14 | full |  |
| string.replace | strings-02 | 26/26 | full |  |
| string.copy | strings-02 | 1/1 | full |  |
| string.swap | strings-02 | 4/4 | full | Paragraph 4 (constant time) is recorded as a complexity-class tag only; no cost model. |
| string.ops | strings-02 | 0/0 | heading | Heading only; no paragraphs. |
| string.accessors | strings-02 | 4/4 | full | Paragraph 2 (constant time) is recorded as a complexity-class tag only; pointer identity (to_address(begin())) is modeled as the pointed-to character sequence. |
| string.find | strings-02 | 4/4 | full |  |
| string.substr | strings-02 | 3/3 | full |  |
| string.compare | strings-02 | 13/13 | full | The int result is modeled by its sign (Ordering). |
| string.starts.with | strings-02 | 1/1 | full |  |
| string.ends.with | strings-02 | 1/1 | full |  |
| string.contains | strings-02 | 1/1 | full |  |
| string.nonmembers | strings-03 | 0/0 | full | Section heading only: no numbered paragraphs. The shared model used by all subclauses (basic_string as a character sequence with the member functions invoked by this subclause, char_traits-based compare/viewCompare proved a strict total order, StdException) is declared in CppStd.Strings.Part03.Basic. |
| string.op.plus | strings-03 | 14/14 | full |  |
| string.cmp | strings-03 | 1/1 | full | The 'seebelow' return type (traits::comparison_category, weakly-ordered categories) is an abstract ComparisonCategory structure rather than a model of [cmp.categories]; the constexpr/noexcept annotations are data in cmpSignatures. |
| string.special | strings-03 | 1/1 | full | The noexcept condition depends on allocator_traits propagate_on_container_swap / is_always_equal, which are inputs (SwapAllocatorTraits) rather than derived from an allocator model. |
| string.io | strings-03 | 10/10 | full | Streams are modelled by the remaining input, width() and eofbit/failbit; the sentry object is a Boolean, isspace/traits::eq/is.widen are parameters, and the formatted/unformatted input function requirements owned by [istream] are not derived. gcount() being unaffected is not modelled. |
| string.erasure | strings-03 | 2/2 | full |  |
| string.conversions | strings-03 | 14/14 | full | strtoX/wcstoX are parameters (COutcome); format("{}", val) is the abstract Formattable.format. The overloads are data tables; no C++ overload resolution is modelled. |
| basic.string.hash | strings-03 | 1/1 | full | The hash specializations are data (the five string types); hash<SV>() is an abstract HashFn. |
| basic.string.literals | strings-03 | 6/6 | full |  |
| c.strings | strings-03 | 0/0 | full | Section heading only ([c.strings] Null-terminated sequence utilities): no numbered paragraphs of its own; its content is the synopsis of [cstring.syn], formalized in the next entry. |
| cstring.syn | strings-03 | 4/4 | full | The synopsis is a data table (names, freestanding marks, 'see [library.c]' annotations); signatures are not modelled as types. Signal-safety, implicit object creation and data-race freedom are predicates/structures, not derived from [support.signal] or [intro.object]. |
| text | text-01 | 0/0 | heading | Clause heading only; no numbered paragraphs. |
| text.general | text-01 | 0/0 | full | Table text.summary is transcribed as `textLibrarySummary` (each row names a library entity); the paragraph text is a summary table with no numbered paragraphs. |
| charconv | text-01 | 0/0 | heading | Subclause heading only. |
| charconv.syn | text-01 | 3/3 | full | The synopsis is captured as the signatures of the modelled functions; the declaration forms (char*, const char*) are implicit in the List Char inputs. |
| charconv.to.chars | text-01 | 14/14 | full | The shortest round-trip representation (/2) is modelled as an implementation-chosen precision satisfying the round-trip property (shortestPrecision?); the printf-style conversions are parameterized by RoundingMode/ConversionSpecifier for the implementation-defined rounding rather than derived from printf; the /3 specifier table is `ConversionSpecifier`. |
| charconv.from.chars | text-01 | 7/7 | full | The pattern grammar of the 'C' locale subject sequence is encoded in the scanners scanInt/scanFloat and their lemmas (sign, leading zeros, '0x'/'0X' prefix, exponent rules per format); loc.errc values invalid_argument and result_out_of_range are the two failure outcomes. |
| localization | text-01 | 0/0 | heading | Clause heading only. |
| localization.general | text-01 | 2/2 | full |  |
| locale.syn | text-01 | 1/1 | full |  |
| locales | text-01 | 0/0 | heading | Subclause heading only. |
| locale | text-01 | 0/0 | full | Class heading: the synopsis members are the signatures modelled in the [locale.general]..[locale.statics] entries. |
| locale.general | text-01 | 9/9 | full | /3 (the iostream `operator<<` example) is modelled as insertDate: sentry, `use_facet<time_put<charT>>(s.getloc())`, `put(s, s, s.fill(), &tmbuf, 'x')` with the stream implicitly converted to an `ostreambuf_iterator` (footnote), and `setstate(badbit)` with its `ios_base::failure` condition; the `ostreamtype&` argument of `put` is reduced to the stream's fill character and locale name, and `Date::extract` to the `tm` it produces. |
| locale.types | text-01 | 0/0 | heading | Heading only; its content is [locale.category] below. |
| locale.category | text-01 | 6/6 | full | The exposition-only mask values are fixed as the draft's values (0x010..0x200, all = 0x3F0); 'category is a bitmask type' is modelled by bor/band and their laws. |
| locale.facet | text-01 | 5/5 | full | The protected `facet(size_t refs = 0)` constructor is represented by the FacetCtor specification of its argument; the deleted copy constructor and copy assignment (LocaleFacetMembers) are ill-formed to use, and the /1 footnote (complete list of requirements) is isFacet_congr. |
| locale.id | text-01 | 2/2 | full | The /2 note is modelled as the strategy initializeId/installId over zero-initialized id cells (fresh `Nat` ids assigned on first installation, stable afterwards); the facet's static `id` member is identified with its facet type in the rest of the model (FacetId = FacetType). |
| locale.cons | text-01 | 17/17 | full | The const string& constructors (/5, /10) coincide with the const char* constructors in the model since both take a String; 'a copy of other' (copy constructor) is structure equality of the record; noexcept is not modelled. |
| locale.members | text-01 | 7/7 | full | The text_encoding object returned by encoding() is an opaque result type β supplied as a parameter (the encoding scheme is implementation-defined). |
| locale.operators | text-01 | 5/5 | full | `std::sort` is modelled as insertion sort (sortedness, membership and size are proved); that `compare` is a total order (CollateTotalOrder, required of collate facets by [facet.collate.members], outside this unit) is a hypothesis of the comparator-predicate theorem. |
| locale.statics | text-01 | 6/6 | full | The call setlocale(LC_ALL, name) and the data-race note are recorded as the implementation-defined C-locale effect (globalCEvent), not executed. |
| locale.global.templates | text-01 | 5/5 | full |  |
| locale.convenience | text-01 | 0/0 | heading | Heading only. |
| classification | text-01 | 1/1 | full |  |
| conversions.character | text-01 | 2/2 | full |  |
| locale.categories | text-01 | 0/0 | heading | Heading only. |
| locale.categories.general | text-01 | 3/3 | full | /3 (unspecified whether one virtual function calls another) has no observable content; it is captured as the interchangeability of facets with equal member results. |
| category.ctype | text-01 | 0/0 | heading | Heading only. |
| category.ctype.general | text-01 | 1/1 | full | The mask constants are fixed to the exposition values of the draft (space 0x0001 .. blank 0x1000, alnum/graph as ors). |
| locale.ctype | text-01 | 0/0 | heading | Heading only. |
| locale.ctype.general | text-01 | 2/2 | full |  |
| locale.ctype.members | text-01 | 7/7 | full | Members forward to the virtual functions (members_forward); the 'low'/'high' pointer-form is modelled on lists. |
| locale.ctype.virtuals | text-01 | 14/14 | full | The implementation-defined classic tables are parameters (Tables); the /14 remark that the C locale is the classic table is captured by CtypeChar.classicTable. |
| locale.ctype.byname | text-01 | 0/0 | full | Heading plus a synopsis with no numbered paragraphs: the byname class is modelled as a conforming ctype parameterized by the named locale's semantics. |
| facet.ctype.special | text-01 | 0/0 | heading | Heading only. |
| facet.ctype.special.general | text-01 | 1/1 | full |  |
| facet.ctype.char.dtor | text-01 | 1/1 | full |  |
| facet.ctype.char.members | text-01 | 12/12 | full |  |
| facet.ctype.char.statics | text-01 | 1/1 | full |  |
| facet.ctype.char.virtuals | text-01 | 1/1 | full |  |
| locale.codecvt | text-01 | 0/0 | heading | Heading only. |
| locale.codecvt.general | text-01 | 3/3 | full | The internT/externT/stateT parameters are fixed to char/wchar_t kinds and mbstate_t (Unit); other specializations are parameters of the generic Codecvt structure. |
| locale.codecvt.members | text-01 | 7/7 | full |  |
| locale.codecvt.virtuals | text-01 | 15/15 | full | The out/in/unshift semantics are specified as the Conforms structure relating the virtual functions through the result table [locale.codecvt.inout] (ok, the third result, error/noconv with consumed/produced/state); the filebuf paragraph (/15) is the `filebuf` field. |
| locale.codecvt.byname | text-01 | 0/0 | full | Heading plus synopsis without numbered paragraphs. |
| category.numeric | text-02 | 0/0 | heading | Subclause title only: no numbered paragraphs in the range. |
| category.numeric.general | text-02 | 3/3 | full | The stream buffer, the sentry and setstate are minimal models of [istream.formatted.reqmts]/1 and [ostream.formatted.reqmts]/1 (owned by other subclauses); the exception thrown by setstate is a Bool, not an exception value; num_put's result has no failed() in this model, so insertErr is constant false. |
| locale.num.get | text-02 | 0/0 | heading | Class synopsis: captured by the structure NumGet ([locale.num.get.general]/1). |
| locale.num.get.general | text-02 | 1/1 | full |  |
| facet.num.get.members | text-02 | 1/1 | full |  |
| facet.num.get.virtuals | text-02 | 9/9 | full | The grammar recognisers (isIntval etc.) are executable but the equivalence of stage 2 with the grammar is not proven. |
| locale.nm.put | text-02 | 0/0 | heading | Class synopsis: captured by the structure NumPut ([locale.nm.put.general]/1). |
| locale.nm.put.general | text-02 | 1/1 | full |  |
| facet.num.put.members | text-02 | 1/1 | full |  |
| facet.num.put.virtuals | text-02 | 6/6 | full | Stage 2's grouping is checked by #guard (insertThousands_c_no_grouping proved); the general grouping theorem and the printf float conversions are parameterised by Cprintf. |
| facet.numpunct | text-02 | 0/0 | heading | Synopses: captured by Numpunct, numpunct_byname. |
| locale.numpunct | text-02 | 0/0 | heading | Synopses: captured by Numpunct. |
| locale.numpunct.general | text-02 | 2/2 | full |  |
| facet.numpunct.members | text-02 | 4/4 | full |  |
| facet.numpunct.virtuals | text-02 | 6/6 | full | The explicit specializations' values are given as numpunctChar; the 'C' locale truth values are implementation-defined parameters of Numpunct. |
| locale.numpunct.byname | text-02 | 0/0 | full |  |
| category.collate | text-02 | 0/0 | heading | Subclause title only. |
| locale.collate | text-02 | 0/0 | heading | Synopses: captured by Collate. |
| locale.collate.general | text-02 | 2/2 | full |  |
| locale.collate.members | text-02 | 3/3 | full |  |
| locale.collate.virtuals | text-02 | 4/4 | full | Only the char specializations' comparison order (Char.toNat) is given as executable content; transform is axiomatised by transform_consistent/hash_consistent. |
| locale.collate.byname | text-02 | 0/0 | full |  |
| category.time | text-02 | 0/0 | heading | Subclause title only. |
| category.time.general | text-02 | 1/1 | full | Captured by the signatures: members take the ios_base, iostate and fill arguments and a ctype. |
| locale.time.get | text-02 | 0/0 | heading | Synopses: captured by TimeGet. |
| locale.time.get.general | text-02 | 2/2 | full |  |
| locale.time.get.members | text-02 | 10/10 | full |  |
| locale.time.get.virtuals | text-02 | 15/15 | full | The reference reads the strptime directives of refSpecs; the remaining POSIX directives (%U, %W, %u, %V, %g, %G, %z, %Z, %s, %k, %l, %P) and the case-insensitive comparison means (lower-casing) are the implementation's choice and not modeled; the 'unspecified' of /13 (update vs overwrite) is resolved by the reference updating members; do_get_time reads the literal ':' separators of "%H:%M:%S". |
| locale.time.get.byname | text-02 | 0/0 | full |  |
| locale.time.put | text-02 | 0/0 | heading | Synopses: captured by TimePut. |
| locale.time.put.general | text-02 | 0/0 | heading | No numbered paragraphs. |
| locale.time.put.members | text-02 | 4/4 | full |  |
| locale.time.put.virtuals | text-02 | 3/3 | full | The strftime conversion specifiers themselves are an explicit parameter (StrftimeSpec) since they are defined by the C standard. |
| locale.time.put.byname | text-02 | 0/0 | full |  |
| category.monetary | text-02 | 0/0 | heading | Subclause title only. |
| category.monetary.general | text-02 | 2/2 | full |  |
| locale.money.get | text-02 | 0/0 | heading | Synopses: captured by MoneyGet. |
| locale.money.get.general | text-02 | 0/0 | heading | No numbered paragraphs. |
| locale.money.get.members | text-02 | 1/1 | full |  |
| locale.money.get.virtuals | text-02 | 5/5 | full | The optional symbol rule 'consumed only if other characters are needed to complete the format' is approximated by consuming the pending symbol at the end of the parse. |
| locale.money.put | text-02 | 0/0 | heading | Synopses: captured by MoneyPut. |
| locale.money.put.general | text-02 | 0/0 | heading | No numbered paragraphs. |
| locale.money.put.members | text-02 | 1/1 | full |  |
| locale.money.put.virtuals | text-02 | 3/3 | full | sprintf("%.0Lf") is modeled by the decimal digits of the integer units; non-integral long double values are not modeled. |
| locale.moneypunct | text-02 | 0/0 | heading | Synopses: captured by Moneypunct. |
| locale.moneypunct.general | text-02 | 4/4 | full |  |
| locale.moneypunct.members | text-02 | 1/1 | full |  |
| locale.moneypunct.virtuals | text-02 | 7/7 | full | Values of the required specializations other than the patterns are implementation-defined and are fields of Moneypunct. |
| locale.moneypunct.byname | text-02 | 0/0 | full |  |
| category.messages | text-02 | 0/0 | heading | Subclause title only. |
| category.messages.general | text-02 | 1/1 | full |  |
| locale.messages | text-02 | 0/0 | heading | Synopses: captured by Messages. |
| locale.messages.general | text-02 | 1/1 | full |  |
| locale.messages.members | text-02 | 3/3 | full |  |
| locale.messages.virtuals | text-02 | 8/8 | full | The mappings from name to catalog and from (set, msgid) to message are explicit parameters. |
| locale.messages.byname | text-02 | 0/0 | full |  |
| c.locales | text-03 | 0/0 | full | The subclause heading only; its content is [clocale.syn] and [clocale.data.races], both formalized. |
| clocale.syn | text-03 | 1/1 | full | The synopsis's signatures (setlocale, localeconv, the LC_* macros) are parameters of the LocaleH structure, since the C standard defines them; the C++ draft only adds the data-race table. |
| clocale.data.races | text-03 | 1/1 | full |  |
| text.encoding | text-03 | 0/0 | heading | Heading only; content is in the text.encoding.* subclauses below. |
| text.encoding.syn | text-03 | 0/0 | full | The synopsis entities (text_encoding, hash<text_encoding>) are the ones specified in [text.encoding.class] and [text.encoding.hash]. |
| text.encoding.class | text-03 | 0/0 | full | Heading only; the class is specified in its subclauses below. |
| text.encoding.overview | text-03 | 2/2 | full |  |
| text.encoding.general | text-03 | 7/7 | full | What an encoding scheme or a registered encoding is (IANA) is a parameter (Registry); the draft's conditions on it are fields and predicates. |
| text.encoding.members | text-03 | 19/19 | full | The 'environment' is a parameter (EnvironmentImpl) constrained by the draft; `name()` as a view of `name_ntbs()` and the allocator/template parameters are modeled only through their content. |
| text.encoding.cmp | text-03 | 3/3 | full |  |
| text.encoding.aliases | text-03 | 3/3 | full |  |
| text.encoding.id | text-03 | 0/0 | full |  |
| text.encoding.hash | text-03 | 1/1 | full |  |
| format | text-03 | 0/0 | heading | Heading only; content is in the format.* subclauses below. |
| format.syn | text-03 | 1/1 | full | Entities of the synopsis specified outside this unit (basic_format_parse_context, basic_format_context, basic_format_args, formatter, formattable, range_format, format_kind) are minimal signature-level local definitions; the formatter requirements and range formatting are not in this unit. |
| format.string | text-03 | 0/0 | heading | Heading only; content is in [format.string.general] and [format.string.std]. |
| format.string.general | text-03 | 5/5 | full |  |
| format.string.std | text-03 | 25/25 | full | Floating-point conversion is delegated to to_chars ([charconv.to.chars], outside this unit) as the FormatImpl.floatToChars parameter, but its contract is now stated (FloatToCharsContract: scientific/fixed vs general presentation, precision default 6 for e/f and none for g) and the presentation types of Table [format.type.float] are computed through floatPresentationCall/floatTypeCall; the East Asian width of characters is still a parameter (eastAsianWide) of codePointWidth, with the field-width results holding for every such width and for every grapheme-cluster model (GraphemeClusters). |
| format.err.report | text-03 | 1/1 | full |  |
| format.fmt.string | text-03 | 3/3 | full | charT and the variadic Args are modeled by the list of argument kinds; the 'not a core constant expression' rule is the noncomputable partial constructor basicFormatString?. |
| format.functions | text-03 | 28/28 | full | The 'Out models output_iterator' constraint is modeled by ModelsOutputIterator (SatisfiesOutputIterator of [iterator.concept.output] plus the *i++ = t identity), instantiated by a growable buffer, and the BasicFormatter precondition by MeetsBasicFormatter with the standard formatter as the instance; the parse-context positions are positions in the format string, and the top-level composition of parseStdFormatSpec (its remainder being a suffix of the input) is only proven per component parser and for concrete cases. |
| format.formatter | text-04 | 0/0 | full | Section heading only; its synopsis declarations (formatter primary template, disabled, and specializations) are formalized under formatter.requirements / format.formatter.spec via FormatterRepository in Formatter.lean. |
| formatter.requirements | text-04 | 3/3 | full | BasicFormatter (parse/format expressions, Table formatter.basic) and Formatter (const-correctness) are modeled over abstract argument types; the C++-concept machinery (DefaultConstructible etc.) is stated as explicit structure fields. |
| format.formatter.locking | text-04 | 1/1 | full | enable_nonlocking_formatter_optimization is modeled as a Boolean/Prop flag on the formatter repository; the exact set of specializations is an implementation parameter. |
| format.formattable | text-04 | 2/2 | full | formattable is a relation over (T, charT, R) with the remove_reference_t decomposition; the fact that enable_nonlocking_formatter_optimization disables formattable is stated via the formatter flag. |
| format.formatter.spec | text-04 | 8/8 | full | Grammar (format-spec, fill-and-align, width, precision, L option, type) and the optional interpretations: width/precision as nested replacement fields or constant expressions are parameters (Width/Precision with isStatic/ids); L-dependent interpretation (n/p) is modelled via the charT/locale parameter. |
| format.string.escaped | text-04 | 3/3 | full | All string/char escaping rules and the examples are verified (#guard s1-s9); UTF-8 decoding is the draft's algorithm with fuel; implementation-defined encoding assumptions (that \ is not part of a divergent encoding) are stated as hypotheses. |
| format.parse.ctx | text-04 | 17/17 | full | begin()/end() members, the constructor note (any call on a fresh context is not a core constant expression, derived from the three remarks collected in CoreConstRules), and the check_dynamic_spec mandates/remarks are formalized; the 'core constant expression' predicate is a parameter (IsCoreConst), not derived from [expr.const]. |
| format.context | text-04 | 9/9 | full | /5 is formalized as the recommended uniform contiguous-storage interface (ContiguousContainer/UniformAppend, shown satisfiable); the formatter<S> example is formalized (parse of {digit} with check_arg_id, visit-based width extraction, padded output verified by #guard). Note: the draft's comment says the result is "xxxxxxxx42", but the specification as written (fill 'x', presentation type x) yields "xxxxxxxx2a"; the formalization follows the specification. |
| format.range | text-04 | 0/0 | full | Section heading only; the range-format-spec grammar is formalized under format.range.formatter. |
| format.range.fmtkind | text-04 | 3/3 | full | range_format kinds (sequence/map/set/string/debug_string/path-like) with the classification theorems (map/set implications, path-like excludes others). |
| format.range.formatter | text-04 | 12/12 | full | The range-format-spec grammar is a verified parser (parseRangeSpec: position within the input, never produces n or an underlying spec with s/?s); format returns an iterator past the output, characterized for a non-failing element formatter. |
| format.range.fmtdef | text-04 | 4/4 | full |  |
| format.range.fmtmap | text-04 | 4/4 | full |  |
| format.range.fmtset | text-04 | 3/3 | full |  |
| format.range.fmtstr | text-04 | 4/4 | full |  |
| format.arguments | text-04 | 0/0 | full | Section heading only. |
| format.arg | text-04 | 14/14 | full | visit/visit<R> are characterized on value_; the handle constructor (TD/TQ selection, mandates, the stored lambda as HandleFormat.ofFormatter) and handle::format are formalized; the pointer-to-member note is captured by constructsHandle/constructsViaHandle. |
| format.arg.store | text-04 | 4/4 | full |  |
| format.args | text-04 | 4/4 | full |  |
| format.tuple | text-04 | 11/11 | full | The tuple-format-spec grammar is a verified parser (parseTupleSpec, position within the input, tuple-fill validity); parse also yields the iterator past the spec; format returns an iterator past the output (shown to succeed when the element formatters do). |
| format.error | text-04 | 3/3 | full |  |
| re | text-04 | 0/0 | full | Clause heading only; the synopsis listing (re.summary) is data. |
| re.general | text-04 | 3/3 | full | /1-/2 are descriptive prose (components list captured as data); /3 (ECMA-262) is captured as a constant. |
| re.req | text-04 | 33/33 | full | The requirements table is a structure with a law per paragraph (length, translate, transform, lookup_collatename, lookup_classname incl. or-combination/case-independence/no-case matching, isctype, value with I in {8,10,16}, imbue/getloc); /33 is proved for a model traits over char. The ECMA-262-specific values of /22-/32 (e.g. the exact class names) are parameters of the Collation record rather than enumerated. |
| re.syn | text-05 | 0/0 | full | No \pnum. Alias declarations and the class/operator signatures of this unit are modeled; the declarations of regex_match, regex_search, regex_replace, regex_iterator and regex_token_iterator belong to later subclauses ([re.alg], [re.iter]) outside this unit and are not declared here. |
| re.const | text-05 | 0/0 | heading | Parent subclause with no text of its own; content is in its children. |
| re.const.general | text-05 | 1/1 | full |  |
| re.synopt | text-05 | 1/1 | full | The grammars themselves (ECMA-262, POSIX BRE/ERE, awk, grep, egrep) are named, not defined; their effects on matching are parameters of the engine. |
| re.matchflag | text-05 | 1/1 | full | Flag effects are modeled as predicates/functions over candidate matches; the matching algorithm they constrain is in [re.alg], outside this unit. |
| re.err | text-05 | 1/1 | full |  |
| re.badexp | text-05 | 3/3 | full |  |
| re.traits | text-05 | 18/18 | full | The locale facets (ctype, collate) and the implementation's class-name/collating-name tables are explicit parameters with the draft's constraints as fields; /7's typeid-based check for the standard collate_byname facet is a Boolean parameter of the facet model. |
| re.regex | text-05 | 0/0 | heading | Parent subclause with no text of its own; content is in its children. |
| re.regex.general | text-05 | 3/3 | full | The internal representation and the grammar-specific conversion ([re.grammar]) are parameters (RegexEngine). |
| re.regex.construct | text-05 | 18/18 | full | Validity of a regular expression is delegated to the engine parameter; the moved-from state is an unspecified parameter. |
| re.regex.assign | text-05 | 15/15 | full |  |
| re.regex.operations | text-05 | 2/2 | full |  |
| re.regex.locale | text-05 | 2/2 | full |  |
| re.regex.swap | text-05 | 3/3 | full |  |
| re.regex.nonmemb | text-05 | 1/1 | full |  |
| re.submatch | text-05 | 0/0 | heading | Parent subclause with no text of its own; content is in its children. |
| re.submatch.general | text-05 | 1/1 | full |  |
| re.submatch.members | text-05 | 10/10 | full | /8 (Cpp17Swappable) and /10 (is_nothrow_swappable_v) are carried as Boolean properties of the iterator type supplied by the caller, since iterator types are modeled only as positions in a sequence. |
| re.submatch.op | text-05 | 10/10 | full | The int returned by compare is represented by its sign; ostream insertion is parameterized by the stream's string inserter (formatting/width from [string.io] not modeled). |
| re.results | text-05 | 0/0 | heading | Parent subclause with no text of its own; content is in its children. |
| re.results.general | text-05 | 4/4 | full |  |
| re.results.const | text-05 | 10/10 | full | Moved-from state is an unspecified parameter. |
| re.results.state | text-05 | 1/1 | full |  |
| re.results.size | text-05 | 3/3 | full | How regex_match/regex_search establish the state is in [re.alg]; modeled here by the constructors ofMatch/ofNoMatch. |
| re.results.acc | text-05 | 14/14 | full | const_iterator (implementation-defined) is modeled as an index. |
| re.results.form | text-05 | 10/10 | full | The ECMA-262 15.5.4.11 and POSIX sed replacement rules are transcribed as executable functions; references beyond the last sub-expression (implementation-defined/undefined there) are a parameter. Output iterators are modeled as the list of characters written. |
| re.results.all | text-05 | 1/1 | full |  |
| re.results.swap | text-05 | 4/4 | full |  |
| re.results.nonmember | text-05 | 1/1 | full | 'returns true only if' is read as 'if and only if'. |
| re.alg | text-06 | 0/0 | heading | Heading only (no numbered paragraphs); its content is the subclauses re.except, re.alg.match, re.alg.search, re.alg.replace. |
| re.except | text-06 | 1/1 | full |  |
| re.alg.match | text-06 | 8/8 | full | Paragraph 1 is modelled as a concept requirement (`IterOps` syntactic requirements, `ModelsBidirectionalIterator` semantic requirements, `bidirectionalIteratorRequirement` as an ill-formed-if-unmet requirement); the character sequence `[first, last)` is the list read by repeated `++` (`toSeq`), which for the position iterators into a list is the list itself, so the iterator form equals the list form. The `Allocator` template argument does not affect matching and is not modelled; the finite state machine remains the `Matcher` oracle, but it now has a concrete instance `altMatcher` with which the example of /3 is checked. The unspecified effect on `m` when returning false (/3) is only constrained by ready/size/empty as the draft states. |
| re.alg.search | text-06 | 8/8 | full | Paragraph 1 is modelled as a concept requirement (`IterOps` + `ModelsBidirectionalIterator`, with the position iterators into a list as the instance); the sequence is `toSeq first last` and the engine is the `Matcher` oracle (instantiable, e.g. `altMatcher`). |
| re.alg.replace | text-06 | 6/6 | full | `m.format(out, fmt, flags)` is left abstract as a `Formatter` (the format specification is [re.format], outside this unit); the output is modeled as the list of characters written through `out`. |
| re.iter | text-06 | 0/0 | heading | Heading only (no numbered paragraphs); its content is re.regiter and re.tokiter. |
| re.regiter | text-06 | 0/0 | full | Heading with the class synopsis; the synopsis types are the `RegexIter` inductive and its members below. |
| re.regiter.general | text-06 | 2/2 | full | The iterator/customization-point and ctype requirements of /1 are represented only by `iteratorConcept`/`valueType` (the iterator concepts themselves are owned by [iterator.concepts]). |
| re.regiter.cnstr | text-06 | 2/2 | full |  |
| re.regiter.comp | text-06 | 1/1 | full |  |
| re.regiter.deref | text-06 | 2/2 | full |  |
| re.regiter.incr | text-06 | 8/8 | full | The equality operator on `value_type`/`match_results` used for the `start == last` comparison of /3 is left abstract (the `continueFrom` search and the `holdsZeroLengthMatch` case split model the algorithm). |
| re.tokiter | text-06 | 0/0 | full | Heading with the class synopsis; the synopsis types are the `TokIter` inductive and its members below. |
| re.tokiter.general | text-06 | 9/9 | full | The notes and remarks of /2, /4, /5, /6 and /8 are stated as theorems (`suffixIterator_of_incr`, `deref_arrow_of_not_end`, `eq_construct_same_args`) and, with the concrete engine `altMatcher` (alternation of literals), checked as `#guard`s: field splitting of "aXbXc" by "X" with index -1, enumeration of `match[0]` with index 0, the interleaving with {-1, 0}, and the absence of a suffix iterator when the final sequence is empty. |
| re.tokiter.cnstr | text-06 | 4/4 | full |  |
| re.tokiter.comp | text-06 | 1/1 | full |  |
| re.tokiter.deref | text-06 | 2/2 | full |  |
| re.tokiter.incr | text-06 | 7/7 | full |  |
| re.grammar | text-06 | 14/14 | full | Paragraph 5 (POSIX equivalence remark) is formalized as the data it states: the three POSIX bracket-expression features, their one-to-one correspondence with the three added `ClassAtom` productions, the identity of their spellings (`[:name:]`, `[.name.]`, `[=name=]`), and `FunctionallyEquivalent`, the condition on a traits instance and a POSIX implementation under which the functionality agrees. The ECMA-262 base grammar itself is not formalized (only the modifications); the error code thrown for invalid names is not specified by the draft and is modeled as `error_ctype`/`error_collate`; the largest code unit value of a `UnicodeEscapeSequence` is modeled as 0x10FFFF for `charT = char32_t`. |
| text.c.strings | text-06 | 0/0 | full | Heading only (no numbered paragraphs). |
| cctype.syn | text-06 | 1/1 | full | The ISO C 7.4 semantics are a parameter (`CctypeSemantics`), as the draft delegates them to the C standard. |
| cwctype.syn | text-06 | 1/1 | full | The ISO C 7.32 semantics and the values of `wint_t`, `wctrans_t`, `wctype_t` and `WEOF` are parameters (`CwctypeSemantics`). |
| cwchar.syn | text-06 | 2/2 | full | Variadic parameters are recorded by a flag rather than modelled; the ISO C 7.31 semantics are a parameter (`CwcharSemantics`). |
| cuchar.syn | text-06 | 1/1 | full | The ISO C 7.30 semantics are a parameter (`MbWcsSemantics`). |
| c.mb.wcs | text-06 | 6/6 | full | The C standard library semantics of every function (/2, /3, /4, /5 Effects) are a parameter (`MbWcsSemantics`); the data-race remarks are formalized as the `MayIntroduceDataRace` relation on pairs of calls. |
| numerics | numerics-01 | 0/0 | heading | Clause heading only; no paragraphs or entities of its own. |
| numerics.general | numerics-01 | 2/2 | full |  |
| numeric.requirements | numerics-01 | 4/4 | full |  |
| cfenv | numerics-01 | 0/0 | heading | Subclause heading only; content is in cfenv.syn and cfenv.thread. |
| cfenv.syn | numerics-01 | 1/1 | full | Semantics of the functions are delegated to ISO C 7.6 and appear as the parameter structure CfenvSemantics with a few of its laws, not the full C specification. |
| cfenv.thread | numerics-01 | 2/2 | full |  |
| complex.numbers | numerics-01 | 0/0 | heading | Subclause heading only. |
| complex.numbers.general | numerics-01 | 4/4 | full |  |
| complex.syn | numerics-01 | 0/0 | full |  |
| complex | numerics-01 | 1/1 | full |  |
| complex.members | numerics-01 | 7/7 | full |  |
| complex.member.ops | numerics-01 | 18/18 | full |  |
| complex.ops | numerics-01 | 15/15 | full | Stream insertion/extraction are modeled over character lists with a parameterized scalar reader/writer; locale and full basic_istream/basic_ostream state are not modeled. |
| complex.value.ops | numerics-01 | 10/10 | full |  |
| complex.transcendentals | numerics-01 | 27/27 | full | acos/asin/atan/acosh/asinh/atanh are parameters (ISO C cacos etc.) constrained only by the result ranges ISO C states; branch cuts of log/log10/pow/sqrt are recorded as a classification and checked on IEEE doubles, not proved for an abstract real type. |
| complex.tuple | numerics-01 | 3/3 | full |  |
| cmplx.over | numerics-01 | 3/3 | full | common_type_t is a parameter ([meta.trans.other]). |
| complex.literals | numerics-01 | 4/4 | full |  |
| rand | numerics-01 | 0/0 | full | Subclause heading only; content is in the nested subclauses. |
| rand.general | numerics-01 | 5/5 | full |  |
| rand.synopsis | numerics-01 | 0/0 | full |  |
| rand.req | numerics-01 | 0/0 | full | Subclause heading only. |
| rand.req.genl | numerics-01 | 3/3 | full | Whether a type meets the seed sequence / URBG / engine requirements is a parameter (RandTypeFacts) at the type level; the semantic requirements are the structures SeedSeq, URBG, Engine. |
| rand.req.seedseq | numerics-01 | 2/2 | full | Iterator ranges are modeled as the lists they denote; "depends on some or all of the bits" is captured only as functional dependence. |
| rand.req.urng | numerics-01 | 3/3 | full | "(ideally) equal probability" of results is a statistical property and is not captured. |
| rand.req.eng | numerics-01 | 17/17 | full | charT/traits/locale of streams are abstract parameters; the decimal round-trip of the textual representation is a hypothesis of Engine.extract_insert (checked on samples), not proved. |
| rand.req.adapt | numerics-01 | 10/10 | full | "Complexity shall not exceed that of the base engine" is stated per function as Adaptor.ComplexityNotExceeding rather than enforced for every member. |
| rand.req.dist | numerics-01 | 20/20 | full | /1: "distributed according to" the discrete probability function P(z_i) is captured exactly, for the class of distributions that map one generator value to a result, as the equality of counts over whole periods of an ideal cycling generator (Distribution.DistributedAccordingTo, distributed_of_stateless); for a continuous density p(z) the property is a limit of frequencies and is captured only as the associated probability function data (ProbabilityFunction), since no real-number type or integration is available. |
| rand.eng | numerics-02 | 0/0 | full | No numbered paragraphs (heading only); decls listed are those citing the subclause as a whole. |
| rand.eng.general | numerics-02 | 7/7 | full |  |
| rand.eng.lcong | numerics-02 | 6/6 | full |  |
| rand.eng.mers | numerics-02 | 8/8 | full |  |
| rand.eng.sub | numerics-02 | 9/9 | full |  |
| rand.eng.philox | numerics-02 | 11/11 | full |  |
| rand.adapt | numerics-02 | 0/0 | full | No numbered paragraphs (heading only). |
| rand.adapt.general | numerics-02 | 6/6 | full |  |
| rand.adapt.disc | numerics-02 | 6/6 | full |  |
| rand.adapt.ibits | numerics-02 | 6/6 | full | operator() is a rejection loop, so it is given as a relation (IndependentBitsParams.Call) plus a fuel-bounded executable version proved sound, rather than as a total EngineModel. |
| rand.adapt.shuf | numerics-02 | 6/6 | full |  |
| rand.predef | numerics-02 | 12/12 | full | The 10000th-value requirements are checked by evaluation (#guard) at the minimum widths of uint_fast32_t/uint_fast64_t (32/64 bits). |
| rand.device | numerics-02 | 7/7 | full |  |
| rand.util | numerics-02 | 0/0 | heading | No numbered paragraphs (heading only). |
| rand.util.seedseq | numerics-02 | 16/16 | full | Cpp17 iterator requirements (/5, /8, /14) are owned by [iterator.cpp17] and modelled by a minimal local IteratorCategory. |
| rand.util.canonical | numerics-02 | 7/7 | full |  |
| rand.dist | numerics-03 | 0/0 | heading | Section heading only: no numbered paragraphs of its own; its content is the subclauses below. |
| rand.dist.general | numerics-03 | 4/4 | full | /1 (class requirements) is MeetsClassReq/MeetsDistributionReqOn; /2-/3 (complexity of generation, data races when the same object is called concurrently) are not formalized; /4 (probabilities outside the domain are 0, densities undefined at isolated points) is captured by `outside`/`outsideT` in each distribution; /5 (copying) and /6 (serialization, stream extractors failing to decode) are not formalized. |
| rand.dist.uni | numerics-03 | 0/0 | heading | Section heading only. |
| rand.dist.uni.int | numerics-03 | 5/5 | full |  |
| rand.dist.uni.real | numerics-03 | 5/5 | full | Normalization of the density (integral equals 1) requires integration, which is not formalized; positivity on [a,b) and the precondition 0 ≤ a, b - a ≤ numeric_limits max are. |
| rand.dist.bern | numerics-03 | 0/0 | heading | Section heading only. |
| rand.dist.bern.bernoulli | numerics-03 | 4/4 | full |  |
| rand.dist.bern.bin | numerics-03 | 5/5 | full |  |
| rand.dist.bern.geo | numerics-03 | 4/4 | full | The infinite series Σ_i p(1-p)^i = 1 is not formalized (no infinite sums); the finite sums Σ_{i<n} = 1 - (1-p)^n are. |
| rand.dist.bern.negbin | numerics-03 | 5/5 | full | The infinite series normalization is not formalized; the degenerate case p = 1 (P(0) = 1) is. |
| rand.dist.pois | numerics-03 | 0/0 | heading | Section heading only. |
| rand.dist.pois.poisson | numerics-03 | 4/4 | full | The infinite series normalization is not formalized; positivity via the factorial `factR` is. |
| rand.dist.pois.exp | numerics-03 | 4/4 | full | Normalization (integral of λe^{-λx}) not formalized. |
| rand.dist.pois.gamma | numerics-03 | 5/5 | full | Normalization not formalized; the density uses the abstract `RealFuncs.gamma`. |
| rand.dist.pois.weibull | numerics-03 | 5/5 | full | Normalization not formalized. |
| rand.dist.pois.extreme | numerics-03 | 5/5 | full | Normalization not formalized; the support is all of R so min()/max() are modelled as ±numeric_limits max. |
| rand.dist.norm | numerics-03 | 0/0 | heading | Section heading only. |
| rand.dist.norm.normal | numerics-03 | 5/5 | full | Normalization not formalized. |
| rand.dist.norm.lognormal | numerics-03 | 5/5 | full | Normalization not formalized. |
| rand.dist.norm.chisq | numerics-03 | 4/4 | full | Normalization not formalized. |
| rand.dist.norm.cauchy | numerics-03 | 5/5 | full | Normalization not formalized. |
| rand.dist.norm.f | numerics-03 | 5/5 | full | Normalization not formalized. |
| rand.dist.norm.t | numerics-03 | 4/4 | full | Normalization not formalized. |
| rand.dist.samp | numerics-03 | 0/0 | heading | Section heading only. |
| rand.dist.samp.discrete | numerics-03 | 12/12 | full | Non-NaN/non-infinity on the weights is not expressible in an ordered field (the field model satisfies it trivially); `is_convertible_v` and `is_invocable_r_v` are modelled by the existence of a conversion, respectively of a call returning a double, not by the full implicit-conversion and INVOKE rules ([over.match.best], [func.invoc]). The InputIterator requirements are modelled only as far as the constructors use them (deref, increment, finite distance). |
| rand.dist.samp.pconst | numerics-03 | 15/15 | full | Non-NaN/non-infinity on the weights is not expressible in an ordered field; the type traits of the Mandates are modelled by the existence of a conversion / call (see rand.dist.samp.discrete). The integral of the density is the exact value `Σ ρ_k (b_{k+1} - b_k)` for a function constant on each subinterval; no Riemann integral is constructed. |
| rand.dist.samp.plinear | numerics-03 | 15/15 | full | Non-NaN/non-infinity on the weights is not expressible in an ordered field; the type traits of the Mandates are modelled by the existence of a conversion / call (see rand.dist.samp.discrete). The integral of the density is the exact trapezoid value for a function affine on each subinterval (the density is proved to be that affine interpolation); no Riemann integral is constructed. |
| c.math.rand | numerics-03 | 3/3 | full | /1: `<cstdlib>` declaring the functions is a table of declarations (name, function type). /2 remarks: which library functions may call `rand` and whether `rand` may introduce data races are implementation-defined and are parameters of `CRandImpl`, with the consequences the draft implies (other functions leave the engine untouched; race-free concurrent calls behave as a sequential execution in either order). The note that `rand` is discouraged is captured by two conforming engines with different algorithms; 'often preferable' and 'quality' are not formalizable. randMax, the engine and its state remain parameters. |
| numarray | numerics-04 | 0/0 | heading | Heading only (no paragraphs). |
| valarray.syn | numerics-04 | 6/6 | full | /2 'free of certain forms of aliasing' is captured only as address disjointness (Store.Addresses.noAlias); /3 'all const member functions are applicable to the replacement type' is modelled by a conversion to Valarray rather than member-by-member; bad_alloc (/6) is modelled as a permitted completion, not as an exception object. |
| template.valarray | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| template.valarray.overview | numerics-04 | 1/1 | full | The class synopsis is not reproduced as one table: each member is specified individually; the remark about computed-index idioms is informal. |
| valarray.cons | numerics-04 | 11/11 | full | The destructor's optional return of memory is not modelled; exceptions thrown by element constructors are not modelled. |
| valarray.assign | numerics-04 | 11/11 | full | Value of a moved-from array is left unconstrained as in the draft. |
| valarray.access | numerics-04 | 5/5 | full | Addresses are abstract natural numbers in units of sizeof(T). |
| valarray.sub | numerics-04 | 9/9 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| valarray.unary | numerics-04 | 2/2 | full |  |
| valarray.cassign | numerics-04 | 9/9 | full |  |
| valarray.range | numerics-04 | 4/4 | full | /1: the iterator requirements are formalized as laws on an abstract iterator algebra (RandomAccessLaws) and proved for positions (positionOps_randomAccessLaws), plus the syntactic and semantic requirements of contiguous_iterator (traits, to_address, iter_move, iter_swap). Not captured: 'addressof(a += n) == addressof(a)' (identity of the iterator variable, not of its value); difference_type is modelled as `long`; iter_swap being ill-formed (rather than a no-op) when an argument is not dereferenceable. |
| valarray.members | numerics-04 | 16/16 | full | sum() is specified as a relation over all orders (IsSum) plus one executable order; the int parameter of shift/cshift is an unbounded Int. |
| valarray.nonmembers | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| valarray.binary | numerics-04 | 5/5 | full |  |
| valarray.comparison | numerics-04 | 5/5 | full |  |
| valarray.transcend | numerics-04 | 1/1 | full | The functions' own semantics ([c.math], user overloads) are parameters of ElementType. |
| valarray.special | numerics-04 | 1/1 | full |  |
| class.slice | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| class.slice.overview | numerics-04 | 1/1 | full | The BLAS footnote is informal and not formalized. |
| cons.slice | numerics-04 | 2/2 | full |  |
| slice.access | numerics-04 | 2/2 | full |  |
| slice.ops | numerics-04 | 1/1 | full |  |
| template.slice.array | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| template.slice.array.overview | numerics-04 | 2/2 | full |  |
| slice.arr.assign | numerics-04 | 1/1 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| slice.arr.comp.assign | numerics-04 | 1/1 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| slice.arr.fill | numerics-04 | 1/1 | full |  |
| class.gslice | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| class.gslice.overview | numerics-04 | 6/6 | full |  |
| gslice.cons | numerics-04 | 1/1 | full |  |
| gslice.access | numerics-04 | 2/2 | full |  |
| template.gslice.array | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| template.gslice.array.overview | numerics-04 | 2/2 | full |  |
| gslice.array.assign | numerics-04 | 1/1 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| gslice.array.comp.assign | numerics-04 | 1/1 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| gslice.array.fill | numerics-04 | 1/1 | full |  |
| template.mask.array | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| template.mask.array.overview | numerics-04 | 2/2 | full |  |
| mask.array.assign | numerics-04 | 1/1 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| mask.array.comp.assign | numerics-04 | 1/1 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| mask.array.fill | numerics-04 | 1/1 | full |  |
| template.indirect.array | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| template.indirect.array.overview | numerics-04 | 2/2 | full |  |
| indirect.array.assign | numerics-04 | 3/3 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| indirect.array.comp.assign | numerics-04 | 2/2 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| indirect.array.fill | numerics-04 | 1/1 | full |  |
| c.math | numerics-05 | 0/0 | full |  |
| cmath.syn | numerics-05 | 4/4 | full | All 262 function declarations, 18 macros and 2 typedefs of the synopsis are data, and paragraphs 2-4 are executable. Paragraph 1 delegates the meaning of the C functions to ISO C <math.h>: their individual numeric semantics (acos, pow, fma, rounding functions, ...) are not modelled, only their signatures and the implementation parameters of CMathImpl. Paragraph 3 models overload selection among the generated overloads by rank only, not full [over.match] resolution. |
| c.math.abs | numerics-05 | 4/4 | full | Integral promotion and is_unsigned_v are minimal local definitions over CppStd.Fundamental (owned by [conv.prom], [meta.unary.comp]); unscoped enumeration and bit-field arguments are not modelled. |
| c.math.hypot3 | numerics-05 | 1/1 | full | Stated for finite arguments; the draft gives no accuracy bound, so the result is related to the exact value by the unspecified FpFormat.approx relation. |
| c.math.lerp | numerics-05 | 2/2 | full | The remarks are a specification structure over an abstract floating-point format; that the exact formula satisfies them is proved over Rat, not for a concrete rounding floating-point arithmetic. |
| c.math.fpclass | numerics-05 | 1/1 | full | signbit is a primitive field of FpFormat. The C requirement that the comparison macros do not raise the invalid floating-point exception is mentioned but floating-point exception state is not modelled. |
| sf.cmath | numerics-05 | 0/0 | full |  |
| sf.cmath.general | numerics-05 | 2/2 | full | Where the mathematical function has a nonzero imaginary component or is not mathematically defined (footnote) are parameters (SfMathFacts), not derived from the formulas. How a domain error is reported (errno / FE_INVALID, C 7.12.2) is abstracted to a Boolean. |
| sf.cmath.assoc.laguerre | numerics-05 | 3/3 | full | Computed exactly as rational polynomials from the draft's formula and checked on small orders; equality of the symbolic derivative recurrence with an analytic derivative is documented, not proved (no analysis library). Accuracy of the returned floating-point value is the unspecified FpFormat.approx relation. |
| sf.cmath.assoc.legendre | numerics-05 | 3/3 | full | Computed exactly as rational polynomials from the draft's formula and checked on small orders; equality of the symbolic derivative recurrence with an analytic derivative is documented, not proved (no analysis library). Accuracy of the returned floating-point value is the unspecified FpFormat.approx relation. |
| sf.cmath.beta | numerics-05 | 2/2 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.comp.ellint.1 | numerics-05 | 3/3 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.comp.ellint.2 | numerics-05 | 3/3 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.comp.ellint.3 | numerics-05 | 3/3 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.cyl.bessel.i | numerics-05 | 4/4 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.cyl.bessel.j | numerics-05 | 3/3 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.cyl.bessel.k | numerics-05 | 4/4 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.cyl.neumann | numerics-05 | 4/4 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.ellint.1 | numerics-05 | 2/2 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.ellint.2 | numerics-05 | 2/2 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.ellint.3 | numerics-05 | 2/2 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.expint | numerics-05 | 2/2 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.hermite | numerics-05 | 3/3 | full | Computed exactly as rational polynomials from the draft's formula and checked on small orders; equality of the symbolic derivative recurrence with an analytic derivative is documented, not proved (no analysis library). Accuracy of the returned floating-point value is the unspecified FpFormat.approx relation. |
| sf.cmath.laguerre | numerics-05 | 3/3 | full | Computed exactly as rational polynomials from the draft's formula and checked on small orders; equality of the symbolic derivative recurrence with an analytic derivative is documented, not proved (no analysis library). Accuracy of the returned floating-point value is the unspecified FpFormat.approx relation. |
| sf.cmath.legendre | numerics-05 | 3/3 | full | Computed exactly as rational polynomials from the draft's formula and checked on small orders; equality of the symbolic derivative recurrence with an analytic derivative is documented, not proved (no analysis library). Accuracy of the returned floating-point value is the unspecified FpFormat.approx relation. |
| sf.cmath.riemann.zeta | numerics-05 | 2/2 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.sph.bessel | numerics-05 | 4/4 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.sph.legendre | numerics-05 | 4/4 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| sf.cmath.sph.neumann | numerics-05 | 4/4 | full | The formula is stated over the abstract RealAnalysis parameter (integrals, series, limits, Gamma are parameters, not constructed; the project has no real-number library), so no numeric values are checked for the transcendental functions; accuracy of the returned value is the unspecified FpFormat.approx relation. |
| numbers | numerics-05 | 0/0 | full |  |
| numbers.syn | numerics-05 | 0/0 | full |  |
| math.constants | numerics-05 | 3/3 | full | Exact values are expressions over the abstract RealAnalysis parameter (no numeric digits are checked). Template specialization matching is a Boolean predicate supplied per program specialization, not a model of partial ordering of specializations. |
| linalg | numerics-05 | 0/0 | full |  |
| linalg.overview | numerics-05 | 1/1 | full | The statement is descriptive; it is captured as the mdspan view model and a check that every algorithm's array parameters are mdspan-based. mdspan itself is owned by [views.multidim]. |
| linalg.syn | numerics-05 | 0/0 | full | The synopsis is data (192 declarations). The definitions of the exposition-only concepts and of each algorithm are in later subclauses outside this unit. |
| linalg.general | numerics-05 | 8/8 | full | Paragraph 1's 'E has the conventional mathematical meaning as written' is captured only for transpose / conjugate transpose and the write-to-output relation; there is no general semantics of mathematical expressions. Paragraph 6 is a predicate on an abstract list of calls made by an implementation. The note 'aliasing is a special case of overlapping' is proved for non-empty views only (it is false for empty ones under the literal definitions). |
| linalg.reqs | numerics-06 | 0/0 | heading |  |
| linalg.reqs.val | numerics-06 | 3/3 | full |  |
| linalg.reqs.alg | numerics-06 | 3/3 | full |  |
| linalg.tags | numerics-06 | 0/0 | heading |  |
| linalg.tags.order | numerics-06 | 2/2 | full |  |
| linalg.tags.triangle | numerics-06 | 1/1 | full |  |
| linalg.tags.diagonal | numerics-06 | 3/3 | full |  |
| linalg.layout.packed | numerics-06 | 0/0 | heading |  |
| linalg.layout.packed.overview | numerics-06 | 6/6 | full | The storage scheme is a list of `(row, column)` pairs (`packedOrder`) whose `k`-th element is at offset `k` (`packedOrder_idxOf`, `packedOrder_getElem`); the column-major/row-major packing order of the figure is `packedOrder_columnMajor_pairwise`/`packedOrder_rowMajor_pairwise`, the BLAS SP/HP/TP types are read through `blasPackedOffset`. The figure itself is not a normative paragraph. |
| linalg.layout.packed.cons | numerics-06 | 5/5 | full |  |
| linalg.layout.packed.obs | numerics-06 | 8/8 | full |  |
| linalg.helpers | numerics-06 | 0/0 | heading |  |
| linalg.helpers.abs | numerics-06 | 1/1 | full |  |
| linalg.helpers.conj | numerics-06 | 1/1 | full |  |
| linalg.helpers.real | numerics-06 | 1/1 | full |  |
| linalg.helpers.imag | numerics-06 | 1/1 | full |  |
| linalg.helpers.concepts | numerics-06 | 3/3 | full |  |
| linalg.helpers.mandates | numerics-06 | 1/1 | full |  |
| linalg.helpers.precond | numerics-06 | 1/1 | full |  |
| linalg.scaled | numerics-06 | 0/0 | heading |  |
| linalg.scaled.intro | numerics-06 | 1/1 | full |  |
| linalg.scaled.scaledaccessor | numerics-06 | 7/7 | full |  |
| linalg.scaled.scaled | numerics-06 | 4/4 | full |  |
| linalg.conj | numerics-06 | 0/0 | heading |  |
| linalg.conj.intro | numerics-06 | 1/1 | full |  |
| linalg.conj.conjugatedaccessor | numerics-06 | 7/7 | full |  |
| linalg.conj.conjugated | numerics-06 | 3/3 | full |  |
| linalg.transp | numerics-06 | 0/0 | heading |  |
| linalg.transp.intro | numerics-06 | 2/2 | full |  |
| linalg.transp.helpers | numerics-06 | 3/3 | full |  |
| linalg.transp.layout.transpose | numerics-06 | 8/8 | full |  |
| linalg.transp.transposed | numerics-06 | 5/5 | full |  |
| linalg.conjtransposed | numerics-06 | 3/3 | full |  |
| linalg.algs.reqs | numerics-06 | 1/1 | full |  |
| linalg.algs.blas1 | numerics-06 | 0/0 | heading |  |
| linalg.algs.blas1.complexity | numerics-06 | 1/1 | full |  |
| linalg.algs.blas1.givens | numerics-06 | 0/0 | heading |  |
| linalg.algs.blas1.givens.lartg | numerics-06 | 2/2 | full | The real-valued `c` is a structure field with its defining equation; numerical rounding behaviour of LAPACK xLARTG is not modeled. |
| linalg.algs.blas1.givens.rot | numerics-06 | 4/4 | full |  |
| linalg.algs.blas1.swap | numerics-06 | 5/5 | full |  |
| linalg.algs.blas1.scal | numerics-06 | 2/2 | full |  |
| linalg.algs.blas1.copy | numerics-06 | 5/5 | full |  |
| linalg.algs.blas1.add | numerics-06 | 6/6 | full |  |
| linalg.algs.blas1.dot | numerics-06 | 13/13 | full | Floating-point rounding is not modeled: the Remarks clause (/6) is formalized as the theorem that a sum accumulated in any type of at least `Scalar`'s precision whose products and sums are the exact images of those of the input types yields the reference value (`dotAccResult_eq`); that a higher-precision floating-point type computes those products exactly is a hypothesis, not derived from an IEEE model. The execution-policy overloads (`dotWithPolicy`, `dotcWithPolicy`) are modeled: the policy only chooses the order of the addends, and every order gives the reference value (`dotResult_perm`). |
| linalg.algs.blas1.nrm2 | numerics-06 | 5/5 | full | The Mandates clause is now `vectorTwoNormMandate'`: the value types are classified by `ValueType` (floating-point fundamental/extended type or `complex` thereof) and the convertibility of the sum of squares to `Scalar` is a conversion function. `std::sqrt` is still the abstract `Sqrt` operation on a general `Scalar` (it is instantiated concretely by `Nat.sqrt` on `Nat`); as for `dot`, the precision Remarks clause is a theorem under the hypothesis that the higher-precision accumulation is exact. |
| linalg.algs.blas1.asum | numerics-06 | 5/5 | full | Convertibility mandates are parameters; execution-policy overloads not modeled. |
| linalg.algs.blas1.iamax | numerics-06 | 4/4 | full | The measure `T` is `abs-if-needed` for arithmetic element types and `abs-if-needed(real-if-needed(x)) + abs-if-needed(imag-if-needed(x))` otherwise (`iamaxMeasureArithmetic`, `iamaxMeasureOther`); the result as a value of `size_type` is `vectorIdxAbsMaxTyped` with `numeric_limits<size_type>::max()` for an empty vector, and the execution-policy overload is `vectorIdxAbsMaxWithPolicy`. No remaining gap. |
| linalg.algs.blas1.matfrobnorm | numerics-06 | 5/5 | full | Mandates approximated as for `vector_two_norm`. |
| linalg.algs.blas1.matonenorm | numerics-06 | 5/5 | full | The `max` reduction is specified by its characteristic properties (a member of the column sums, at least every column sum). |
| linalg.algs.blas1.matinfnorm | numerics-06 | 5/5 | full | The `max` reduction is specified by its characteristic properties, as for `matrix_one_norm`. |
| linalg.algs.blas2 | numerics-07 | 0/0 | full | No paragraphs of its own; holds the shared model (scalars, mdspan-like vectors/matrices, triangle views, [linalg.helpers] predicates, FnSpec) used by the subclauses. |
| linalg.algs.blas2.gemv | numerics-07 | 10/10 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution; scalar arithmetic is an abstract Scalar class (no floating-point rounding). |
| linalg.algs.blas2.symv | numerics-07 | 10/10 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution; specified generically with gemv/hemv via MVKind. |
| linalg.algs.blas2.hemv | numerics-07 | 10/10 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution; specified generically with gemv/symv via MVKind. |
| linalg.algs.blas2.trmv | numerics-07 | 14/14 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas2.trsv | numerics-07 | 14/14 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution; the note on the intended meaning of divide for noncommutative multiplication is captured only in Blas3 (DesiredDivide); the reference substitution algorithm is checked on examples, not proved correct in general. |
| linalg.algs.blas2.rank1 | numerics-07 | 13/13 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas2.symherrank1 | numerics-07 | 16/16 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas2.rank2 | numerics-07 | 16/16 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas3 | numerics-07 | 0/0 | full | No paragraphs of its own; argument records shared by the subclauses. |
| linalg.algs.blas3.gemm | numerics-07 | 10/10 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas3.xxmm | numerics-07 | 23/23 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution; the six function families x two sides are specified generically (StructKind, Side). |
| linalg.algs.blas3.trmm | numerics-07 | 9/9 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas3.rankk | numerics-07 | 11/11 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas3.rank2k | numerics-07 | 11/11 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| linalg.algs.blas3.trsm | numerics-07 | 16/16 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution; the reference solve algorithm is checked on examples only, and its right-solve reading assumes commutative multiplication. |
| linalg.algs.blas3.inplacetrsm | numerics-07 | 15/15 | full | Execution-policy overloads are specified together with the plain overloads (FnSpec.overloads) without a model of parallel execution. |
| simd | numerics-07 | 0/0 | full | No paragraphs of its own. |
| simd.general | numerics-07 | 9/9 | full | Floating-point value preservation is decided for the ISO/IEC 60559 formats of [simd.general]/8 via an abstract format (precision and maximum exponent); formats with gradual underflow or non-binary radices are not modelled. |
| simd.expos | numerics-07 | 0/0 | full | No numbered paragraphs; the synopsis concepts are formalized. static_cast validity, decltype(x + x) and default-constructibility are delegated to SimdImpl fields; the flag types are only enumerated (specified in [simd.flags]). |
| simd.expos.defn | numerics-07 | 8/8 | full | Paragraphs 6-7 (deduced-vec-t = decltype(x + x)) delegate overload resolution to SimdImpl.plusResult. |
| simd.expos.abi | numerics-07 | 6/6 | full | The binary representation is modelled generically (lane encoding with a proved round trip) and instantiated with a sequential little-endian encoding; target-specific object representations remain implementation choices. |
| simd.syn | numerics-08 | 0/0 | full | No numbered paragraphs. The synopsis is data (312 entries with owner, kind, constexpr/consteval/noexcept); value-preserving and the exposition-only concepts are in [simd.general]/[simd.expos] (numerics-07). Modeled synopsis entries are listed in modeledDecls (top-level module). |
| simd.traits | numerics-08 | 8/8 | full | alignment_v and the size_t traits are Option-valued (none for disabled specializations); the requirement that alignment_v is a power of two is a property of the implementation parameter (alignmentTrait), not proved from the model. |
| simd.flags | numerics-08 | 0/0 | full | No numbered paragraphs; the synopsis (flag types, flags<Types...> as a predicate Flag → Bool) is formalized. |
| simd.flags.overview | numerics-08 | 2/2 | full | flags<Types...> is modeled extensionally as the set of contained flags (Flags.types); the variadic pack structure itself is not modeled. |
| simd.flags.oper | numerics-08 | 1/1 | full |  |
| simd.iterator | numerics-08 | 21/21 | full | The iterator is modeled over the abstract Vec state with integer offsets; the difference type is Int (the signed simd-size-type width is not modelled), and the LegacyInputIterator/ForwardIterator concepts it is required to model are represented by the laws proved (inc_dec, add_diff, eq, cmp) rather than by a concept check. |
| simd.class | numerics-08 | 0/0 | full | No numbered paragraphs; the class synopsis (member list, nested types) is data checked against the modeled members. |
| simd.overview | numerics-08 | 3/3 | full | Enablement is a field of SimdImpl constrained by the rules of [simd.general] (numerics-07); the unspecified non-array object type real-type for non-complex T is an implementation parameter (realTypeOther). |
| simd.ctor | numerics-08 | 21/21 | full | Argument types are described structurally (FromDesc/ConvDesc/RangeDesc) instead of by the C++ concepts convertible_to, constexpr-wrapper-like and ranges concepts; value-preservation for floating-point types is a Bool parameter (only integral cases are decided via implementation widths). simd-complex<basic_vec> is the ComplexElem structure. |
| simd.subscr | numerics-08 | 4/4 | full | operator[] on simd-size-type is total on Fin n (precondition carried by the type); the simd-integral overload is specified as the dynamic permute of [simd.permute.dynamic] locally. |
| simd.complex.access | numerics-08 | 4/4 | full |  |
| simd.unary | numerics-08 | 21/21 | full | The requires-clauses on value_type are Bool fields paired with the operation; 'increments by one' is the operation inc of the record (checked to be +1 for int) rather than derived from arithmetic. |
| simd.nonmembers | numerics-09 | 0/0 | full | The intro subclause has no \pnum. The SimdVec/SimdMask model (basic_vec/basic_mask as lists of elements with element access, map/map2, ofFn, selectedIndices) and the exposition concepts (vectorizable, integral, arithmetic, floating-point, explicitly-convertible, value-preserving) that the subclauses rely on are formalized in Basic.lean. |
| simd.binary | numerics-09 | 6/6 | full |  |
| simd.cassign | numerics-09 | 7/7 | full |  |
| simd.comparison | numerics-09 | 3/3 | full |  |
| simd.cond | numerics-09 | 1/1 | full |  |
| simd.reductions | numerics-09 | 25/25 | full | Generalized sums take the scalar binary operation, identity element and left-identity requirement as explicit parameters ([simd.reductions]/1); the error condition of reduce is an arbitrary StrictWeakOrdering model. |
| simd.loadstore | numerics-09 | 19/19 | full | Memory, alignment and conversion are parameterized: flags are Booleans, conversion permission is `conversionOk`, a load reads from a `List` of elements with padding elements (convert_flag::indirect may yield uninitialized values, modelled as a default element). |
| simd.permute.static | numerics-09 | 5/5 | full |  |
| simd.permute.dynamic | numerics-09 | 2/2 | full |  |
| simd.permute.mask | numerics-09 | 6/6 | full |  |
| simd.permute.memory | numerics-09 | 18/18 | full | Memory is modelled as lists; the const volatile qualification of the source/destination types and the aliasing requirement are not modelled. |
| simd.creation | numerics-09 | 8/8 | full | chunk/cat are formalized on SimdVec with the target width as a parameter; `resize_t` and the `T::size() > 0` constraint appear as the explicit width hypothesis and `IotaMandates`. |
| simd.alg | numerics-09 | 10/10 | full | The `simd-select-impl` ADL customization point is modelled by `simdSelectImpl` (the exposition-only fallback); a user-provided implementation is not modelled. |
| simd.math | numerics-09 | 25/25 | full | All 25 paragraphs captured. The frexp/modf Effects paragraphs are modelled on the abstract state of the output object (`*exp`, `*iptr` as `VecCell`): PairCallEffects/frexp_effects_iff/modf_effects_iff state "Sets *exp to ret.second" / "Returns ret.first" as a relation between the object's value before and after the call, with a concrete realization (`pairCall`) and uniqueness. For remquo, RemquoOutcome captures the unspecified `ret[i]` on a domain/pole/range error and the Remarks element on `errno` (ScalarErrnoCall2, vecErrno2, ErrnoUnspecified2). The synopsis of [simd.math] in this draft revision has no `sincos` overload (the earlier note claiming one was mistaken), so there is nothing to formalize for it. The scalar <cmath> functions are parameters since they are not defined in the draft. |
| simd.bit | numerics-09 | 30/30 | full | Captured: all Returns paragraphs (vector, scalar-mask and scalar-shift overloads) with element lemmas, the `Constraints: T is unsigned integer` paragraphs (IsUnsignedIntegerType/IntRepr), the Expects width constraints (GShlConstraints, GRepeatPositive, GBitCeilRepresentable) and the Remarks paragraphs on non-core-constant preconditions (CoreConstantPreconditions). Not captured: the exact wording of implementation-defined non-core-constant status, which depends on the implementation. |
| simd.complex.math | numerics-09 | 4/4 | full | All four paragraphs captured: Returns of the unary/binary functions with element lemmas, the Remarks that abs(v) equals hypot(real(v), imag(v)), and the unspecified errno access / domain error of proj (ProjErrnoCall, ProjDomainError). The scalar <complex> functions are parameters (ComplexScalars). |
| simd.mask.class | numerics-10 | 0/0 | heading | Heading only; no paragraphs. |
| simd.mask.overview | numerics-10 | 2/2 | full | Synopsis is data (MemberDecl rows); parameter/return types of each member are carried by the per-member specifications rather than the table. /2 is recommended practice: modelled as a predicate over an implementation-defined set of native vector types. |
| simd.mask.ctor | numerics-10 | 8/8 | full |  |
| simd.mask.subscr | numerics-10 | 4/4 | full | permute ([simd.permute.dynamic]) is given a minimal local definition. |
| simd.mask.unary | numerics-10 | 3/3 | full | Result elements of +, -, ~ are mathematical integers; that the returned basic_vec specialization is enabled is not modelled (basic_vec enablement is owned by [simd.overview]). |
| simd.mask.conv | numerics-10 | 7/7 | full | Elements of the converted basic_vec<U, A> are the integer values 0/1 for every U (floating-point U not distinguished). |
| simd.mask.nonmembers | numerics-10 | 0/0 | heading | Heading only; no paragraphs. |
| simd.mask.binary | numerics-10 | 2/2 | full |  |
| simd.mask.cassign | numerics-10 | 3/3 | full |  |
| simd.mask.comparison | numerics-10 | 2/2 | full |  |
| simd.mask.cond | numerics-10 | 4/4 | full |  |
| simd.mask.reductions | numerics-10 | 12/12 | full | Return values of simd-size-type are natural numbers (the signed type's width is not modelled). |
| numerics.c | numerics-10 | 0/0 | heading | Heading only; no paragraphs. |
| stdckdint.h.syn | numerics-10 | 1/1 | full | The single paragraph is a cross-reference to ISO C 7.20; the synopsis (macro and three function templates) is what is formalized. |
| numerics.c.ckdint | numerics-10 | 2/2 | full | The ISO C 7.20 semantics are written out directly (exact result, wrap to type1, overflow flag) instead of being an abstract parameter; bit-precise and enumeration operand exclusions of ISO C are not modelled beyond the Mandates. |
| time | time-01 | 0/0 | heading | Clause heading only; its content is the subclauses below and the summary table of [time.general]. |
| time.general | time-01 | 1/1 | full |  |
| time.syn | time-01 | 0/0 | full | Synopsis lines 60-178 and 225-227 (duration, common_type of durations, treat_as_floating_point(_v), duration_values, is_clock(_v), non-member arithmetic, comparisons, conversions, operator<<, from_stream, the convenience typedefs, abs) are formalized; the remaining synopsis entries (time_point, clocks, civil calendar, hh_mm_ss, 12/24 hour functions, time zones, formatting, parsing, hash, lines 179-966) belong to units time-02 and later. |
| time.clock.req | time-01 | 4/4 | full | The Clock requirements table is formalized as ClockReqRowSemantics over an abstract Clock and ClockEnv; 'now() returns a time_point representing the current point in time' is a parameter of the environment, and the requirement that C1 and C2 refer to the same epoch is the predicate SameEpochAsTimePointClock. |
| time.traits | time-01 | 0/0 | heading | Heading only; its content is in the subclauses below. |
| time.traits.is.fp | time-01 | 1/1 | full | is_floating_point<Rep> is the oracle TypeTraits.isFloatingPoint; the note is not formalized. |
| time.traits.duration.values | time-01 | 7/7 | full |  |
| time.traits.specializations | time-01 | 3/3 | full | common_type<Rep1, Rep2>::type is the parameter CommonRep; the gcd period and the no-division property are proved from it. |
| time.traits.is.clock | time-01 | 2/2 | full | The syntactic condition (the six member types/expressions) and the semantic condition (meeting the Clock requirements) are separated via ClockUniverse; whether a program may add a specialization (undefined behaviour) is a flag. |
| time.duration | time-01 | 0/0 | full | Class synopsis: all 24 members (rep, period, constructors, observer, arithmetic, special values) are formalized in the subclauses below. |
| time.duration.general | time-01 | 6/6 | full | Members not throwing exceptions other than those of representation operations is modelled with exception-tracing evaluations (ThrowsOnlyRepOps); 'constexpr-suitable' is a parameter. |
| time.duration.cons | time-01 | 4/4 | full |  |
| time.duration.observer | time-01 | 1/1 | full |  |
| time.duration.arithmetic | time-01 | 20/20 | full |  |
| time.duration.special | time-01 | 3/3 | full |  |
| time.duration.nonmember | time-01 | 14/14 | full |  |
| time.duration.comparisons | time-01 | 7/7 | full | three_way_comparable_with<CT::rep> is a ThreeWay type-class parameter; the Int instance is proved. |
| time.duration.cast | time-01 | 9/9 | full | The four cases of duration_cast are formalized for any Arith representation; floor, ceil and round (greatest/least/closest, ties to even) are proved for the Int representation, where truncated division and remainder are available. |
| time.duration.literals | time-01 | 11/11 | full | The floating-point representation of a floating literal is left unspecified (BehaviorClass.unspecified). |
| time.duration.alg | time-01 | 2/2 | full |  |
| time.duration.io | time-01 | 4/4 | full | The unit-suffix table is computed for the SI prefixes, ratio<60>, ratio<3600>, ratio<86400> and the general [num/den]s form (micro is implementation-defined). The conversion of d.count() to text under the stream's flags, locale and precision, and the [time.parse] decoding performed by from_stream, are parameters (OStreamState.countText, StreamDecoder); only their effects on the stream state, d, *abbrev and *offset are formalized. |
| time.point | time-02 | 0/0 | heading |  |
| time.point.general | time-02 | 1/1 | full |  |
| time.point.cons | time-02 | 4/4 | full |  |
| time.point.observer | time-02 | 1/1 | full |  |
| time.point.arithmetic | time-02 | 10/10 | full |  |
| time.point.special | time-02 | 2/2 | full |  |
| time.point.nonmember | time-02 | 4/4 | full |  |
| time.point.comparisons | time-02 | 6/6 | full |  |
| time.point.cast | time-02 | 8/8 | full | The tie-breaking of round<ToDuration> (/7) is delegated to the durRound model of [time.duration.cast]. |
| time.clock | time-02 | 0/0 | heading |  |
| time.clock.general | time-02 | 1/1 | full |  |
| time.clock.system | time-02 | 0/0 | heading |  |
| time.clock.system.overview | time-02 | 1/1 | full | The representation (signed, at least 23 bits) and the period ratio<unspecified, 1> are modelled by longLong and an arbitrary valid period with positive denominator. |
| time.clock.system.members | time-02 | 3/3 | full |  |
| time.clock.system.nonmembers | time-02 | 7/7 | full |  |
| time.clock.utc | time-02 | 0/0 | heading |  |
| time.clock.utc.overview | time-02 | 2/2 | full |  |
| time.clock.utc.members | time-02 | 3/3 | full |  |
| time.clock.utc.nonmembers | time-02 | 6/6 | full |  |
| time.clock.tai | time-02 | 0/0 | heading |  |
| time.clock.tai.overview | time-02 | 2/2 | full |  |
| time.clock.tai.members | time-02 | 3/3 | full |  |
| time.clock.tai.nonmembers | time-02 | 4/4 | full |  |
| time.clock.gps | time-02 | 0/0 | heading |  |
| time.clock.gps.overview | time-02 | 2/2 | full |  |
| time.clock.gps.members | time-02 | 3/3 | full |  |
| time.clock.gps.nonmembers | time-02 | 4/4 | full |  |
| time.clock.file | time-02 | 0/0 | heading |  |
| time.clock.file.overview | time-02 | 1/1 | full |  |
| time.clock.file.members | time-02 | 1/1 | full |  |
| time.clock.file.nonmembers | time-02 | 3/3 | full |  |
| time.clock.steady | time-02 | 1/1 | full |  |
| time.clock.hires | time-02 | 1/1 | full |  |
| time.clock.local | time-02 | 6/6 | full |  |
| time.clock.cast | time-02 | 0/0 | heading |  |
| time.clock.conv | time-02 | 2/2 | full |  |
| time.clock.cast.id | time-02 | 3/3 | full |  |
| time.clock.cast.sys.utc | time-02 | 2/2 | full |  |
| time.clock.cast.sys | time-02 | 6/6 | full |  |
| time.clock.cast.utc | time-02 | 6/6 | full |  |
| time.clock.cast.fn | time-02 | 3/3 | full | The 'best' well-formed conversion of /2 is the first `some` in the listed order; the example of /3 is checked by #guard. |
| time.cal | time-02 | 0/0 | heading |  |
| time.cal.general | time-02 | 1/1 | full |  |
| time.cal.last | time-02 | 1/1 | full |  |
| time.cal.day | time-02 | 0/0 | heading |  |
| time.cal.day.overview | time-02 | 2/2 | full |  |
| time.cal.day.members | time-02 | 15/15 | full |  |
| time.cal.day.nonmembers | time-02 | 10/10 | full | Commutativity /4 (y + x) holds by definition of Day.addDays but is not a separate theorem. |
| time.cal.month | time-02 | 0/0 | heading |  |
| time.cal.month.overview | time-02 | 2/2 | full |  |
| time.cal.month.members | time-02 | 15/15 | full |  |
| time.cal.month.nonmembers | time-02 | 9/9 | full | The overflow caveat of the /3 note is not modelled beyond the toUnsigned32 conversion of the signed sum. |
| time.cal.year | time-03 | 0/0 | full |  |
| time.cal.year.overview | time-03 | 1/2 | partial | /2 (trivially copyable, standard-layout) is a type-property of the class, not modeled. |
| time.cal.year.members | time-03 | 20/20 | full | The ++/-- and +=/-= overflows of the range [-32767, 32767] are defined through the storage parameter Year.Storage (truncation is the implementation's choice); the returns of the postfix forms are modeled as the pair (new state, old value) and the reference-returning forms as the new value. |
| time.cal.year.nonmembers | time-03 | 10/10 | full | operator<< is the abstract Formatter application with format string "{}"; from_stream is the generic fromStream model; operator""y stores through Year.Storage. |
| time.cal.wd | time-03 | 0/0 | full |  |
| time.cal.wd.overview | time-03 | 1/2 | partial | /2 (trivially copyable, standard-layout) not modeled. |
| time.cal.wd.members | time-03 | 21/22 | partial | /3 is an example (static_asserts on sys_days conversions); it is not separately formalized. |
| time.cal.wd.nonmembers | time-03 | 8/8 | full |  |
| time.cal.wdidx | time-03 | 0/0 | full |  |
| time.cal.wdidx.overview | time-03 | 2/3 | partial | /3 (trivially copyable, standard-layout) not modeled. |
| time.cal.wdidx.members | time-03 | 4/4 | full | The internal encoding of the unspecified representation is the parameter WeekdayIndexed.Storage. |
| time.cal.wdidx.nonmembers | time-03 | 2/2 | full |  |
| time.cal.wdlast | time-03 | 0/0 | full |  |
| time.cal.wdlast.overview | time-03 | 2/3 | partial | /3 (trivially copyable, standard-layout) not modeled. |
| time.cal.wdlast.members | time-03 | 3/3 | full |  |
| time.cal.wdlast.nonmembers | time-03 | 2/2 | full |  |
| time.cal.md | time-03 | 0/0 | full |  |
| time.cal.md.overview | time-03 | 1/2 | partial | /2 (trivially copyable, standard-layout) not modeled. |
| time.cal.md.members | time-03 | 4/4 | full |  |
| time.cal.md.nonmembers | time-03 | 5/5 | full | The note that operator<=> does not use ok() is captured by cmp being defined on the raw members. |
| time.cal.mdlast | time-03 | 7/9 | partial | /2 (note on the m/last and last/m spellings) is only illustrated by the operator/ definitions Month.divLast/LastSpec.divMonth; /3 (trivially copyable, standard-layout) not modeled. |
| time.cal.mwd | time-03 | 0/0 | full |  |
| time.cal.mwd.overview | time-03 | 2/3 | partial | /3 (trivially copyable, standard-layout) not modeled; /2 is an example checked by #guard. |
| time.cal.mwd.members | time-03 | 4/4 | full |  |
| time.cal.mwd.nonmembers | time-03 | 2/2 | full |  |
| time.cal.mwdlast | time-03 | 0/0 | full |  |
| time.cal.mwdlast.overview | time-03 | 2/3 | partial | /3 (trivially copyable, standard-layout) not modeled; /2 is an example checked by #guard. |
| time.cal.mwdlast.members | time-03 | 4/4 | full |  |
| time.cal.mwdlast.nonmembers | time-03 | 2/2 | full |  |
| time.cal.ym | time-03 | 0/0 | full |  |
| time.cal.ym.overview | time-03 | 1/2 | partial | /2 (trivially copyable, standard-layout) not modeled. |
| time.cal.ym.members | time-03 | 14/14 | full | The months-versus-years constraint is the MonthsConstraint of Prelim.lean; the spec of += months (z.ok() && z - ym == dm) is proved under the side condition that the resulting year is representable (YearMonth.addMonths_spec), since a year_month cannot be ok() otherwise. |
| time.cal.ym.nonmembers | time-03 | 15/16 | partial | /5 (complexity O(1) of operator+) is not stated as a Lean theorem: addMonths is a fixed number of arithmetic operations on Int, but no cost model is defined. |
| time.cal.ymd | time-03 | 0/0 | full |  |
| time.cal.ymd.overview | time-03 | 1/2 | partial | /2 (trivially copyable, standard-layout) not modeled. |
| time.cal.ymd.members | time-03 | 22/23 | partial | /20 (remarks): the round trip sys_days -> year_month_day -> sys_days for days in [-12687428, 11248737] is stated (SysDaysRoundTripRange) and checked on sample points, and roundTrip_ofSysDays proves it under hypotheses on the civil_from_days algorithm, but the algorithm's correctness (that every value in the range yields a valid, representable date) is not proved. |
| time.cal.ymd.nonmembers | time-03 | 16/16 | full | /5 (note: ok() holds if day() is in [1d, 28d]) is proved with the additional hypothesis that the resulting year is representable (YearMonthDay.addMonths_ok_of_day_28); /11 (note on February 29th and non-leap years) is proved as YearMonthDay.addYears_feb29_not_leap, likewise under representability of the resulting year. |
| time.cal.ymdlast | time-04 | 0/0 | heading | Section heading only: no numbered paragraphs of its own; its content is the three subclauses below. |
| time.cal.ymdlast.overview | time-04 | 2/2 | full |  |
| time.cal.ymdlast.members | time-04 | 19/19 | full | operator sys_days / operator local_days for an object with !ok() is unspecified: captured as BehaviorClass .unspecified (toSysDaysBehavior), not as a value. |
| time.cal.ymdlast.nonmembers | time-04 | 12/12 | full | The Constraints on the months overloads are a predicate on an implicit-conversion-sequence record (ICS); overload resolution itself is a parameter of [over.match]. |
| time.cal.ymwd | time-04 | 0/0 | heading | Section heading only. |
| time.cal.ymwd.overview | time-04 | 2/2 | full |  |
| time.cal.ymwd.members | time-04 | 22/22 | full | The constructor from sys_days is specified by its Remarks round-trip property (SpecCtorFromSysDays); the draft leaves the computation unspecified, so a concrete candidate (ofSysDays) is given and checked on examples rather than proved to satisfy the spec in general. operator sys_days is unspecified for !ok() (toSysDaysBehavior). |
| time.cal.ymwd.nonmembers | time-04 | 11/11 | full | Same Constraints modelling as [time.cal.ymdlast.nonmembers]. |
| time.cal.ymwdlast | time-04 | 0/0 | heading | Section heading only. |
| time.cal.ymwdlast.overview | time-04 | 2/2 | full |  |
| time.cal.ymwdlast.members | time-04 | 18/18 | full | operator sys_days is unspecified for !ok() (toSysDaysBehavior). |
| time.cal.ymwdlast.nonmembers | time-04 | 11/11 | full | Same Constraints modelling as [time.cal.ymdlast.nonmembers]. |
| time.cal.operators | time-04 | 44/44 | full |  |
| time.hms | time-04 | 0/0 | heading | Section heading only. |
| time.hms.overview | time-04 | 2/2 | full |  |
| time.hms.members | time-04 | 11/11 | full | The Duration model has an integral rep (treat_as_floating_point_v false) with the floating case as a parameter of make; the Ensures clause of the constructor is stated (Ensures) and checked on the draft examples but not proved in general (the sum of truncated fields equals duration_cast<precision>(d) requires division lemmas not available without Mathlib). fractional_width is computed by search over [0,18] and checked against the table [time.hms.width]. |
| time.hms.nonmembers | time-04 | 2/2 | full |  |
| time.12 | time-04 | 5/5 | full |  |
| time.zone | time-05 | 0/0 | heading | no coverage entry |
| time.zone.general | time-05 | 1/1 | full | no coverage entry |
| time.zone.db | time-05 | 0/0 | heading | no coverage entry |
| time.zone.db.tzdb | time-05 | 4/4 | full | zones-sorted requirement not proved |
| time.zone.db.list | time-05 | 13/13 | full | iterators / copyability prose not modelled |
| time.zone.db.access | time-05 | 8/8 | full | no coverage entry |
| time.zone.db.remote | time-05 | 7/7 | full | no coverage entry |
| time.zone.exception | time-05 | 0/0 | heading | no coverage entry |
| time.zone.exception.nonexist | time-05 | 4/4 | full | no coverage entry |
| time.zone.exception.ambig | time-05 | 4/4 | full | no coverage entry |
| time.zone.info | time-05 | 0/0 | heading | no coverage entry |
| time.zone.info.sys | time-05 | 8/8 | full | save/abbrev prose only partly covered |
| time.zone.info.local | time-05 | 4/4 | full | no coverage entry |
| time.zone.timezone | time-05 | 0/0 | heading | no coverage entry |
| time.zone.overview | time-05 | 1/1 | full | no coverage entry |
| time.zone.members | time-05 | 8/8 | full | no coverage entry |
| time.zone.nonmembers | time-05 | 2/2 | full | no coverage entry |
| time.zone.zonedtraits | time-05 | 3/3 | full | no coverage entry |
| time.zone.zonedtime | time-05 | 0/0 | heading | no coverage entry |
| time.zone.zonedtime.overview | time-05 | 3/3 | full | no coverage entry |
| time.zone.zonedtime.ctor | time-05 | 36/36 | full | no coverage entry |
| time.zone.zonedtime.members | time-05 | 10/10 | full | fine-precision conversion requirements not modelled |
| time.zone.zonedtime.nonmembers | time-05 | 2/2 | full | no coverage entry |
| time.zone.leap | time-05 | 0/0 | heading | no coverage entry |
| time.zone.leap.overview | time-05 | 2/2 | full | no coverage entry |
| time.zone.leap.members | time-05 | 2/2 | full | no coverage entry |
| time.zone.leap.nonmembers | time-05 | 12/12 | full | only some of the synthesized operators proved |
| time.zone.link | time-05 | 0/0 | heading | no coverage entry |
| time.zone.link.overview | time-05 | 1/1 | full | no coverage entry |
| time.zone.link.members | time-05 | 2/2 | full | no coverage entry |
| time.zone.link.nonmembers | time-05 | 2/2 | full | no coverage entry |
| time.format | time-05 | 19/19 | full | no coverage entry |
| time.parse | time-06 | 17/17 | full | The parser models one locale (names, AM/PM, date/time representations, alternative numbers) as a parameter; %S with a precision not convertible to seconds takes its width from an implementation parameter (ParseImpl.secondsWidth); ISO week-calendar composition (%G/%V/%u) and the derivation of a time_point or calendar value from the collected fields are not computed (fields are collected and checked for completeness/range, not converted into a chrono value); the locale-delegated flags are expanded a bounded number of rounds (localeDepth) instead of via a real strftime. |
| time.hash | time-06 | 5/5 | full |  |
| ctime.syn | time-06 | 2/2 | full | clock_t/time_t and the struct definitions are taken from the C standard library (C23 7.29) and are only named, not modelled; the optional macros' values are the C standard's. |
| input.output | iostreams-01 | 0/0 | heading | Clause heading only; no numbered paragraphs. |
| input.output.general | iostreams-01 | 2/2 | full |  |
| iostreams.requirements | iostreams-01 | 0/0 | heading | Section heading only: no numbered paragraphs of its own; its content is the subclauses below. |
| iostream.limits.imbue | iostreams-01 | 1/1 | full |  |
| stream.types | iostreams-01 | 2/2 | full |  |
| iostreams.limits.pos | iostreams-01 | 3/3 | full |  |
| iostreams.threadsafety | iostreams-01 | 2/2 | full |  |
| iostream.forward | iostreams-01 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| iosfwd.syn | iostreams-01 | 1/1 | full |  |
| iostream.forward.overview | iostreams-01 | 9/9 | full | /8 (the note on the apparent circularity between streampos and char_traits<char>) is captured as the absence of a cycle in the pos_type graph plus the 'implementation may substitute equivalent types' permission; the example of /7 is captured by posAliases. |
| iostream.objects | iostreams-01 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| iostream.syn | iostreams-01 | 0/0 | full | Synopsis only; the includes and the eight extern declarations are data, checked against the draft. |
| iostream.objects.overview | iostreams-01 | 7/7 | full | /6: the C standard library semantics of mixing wide and narrow operations on a FILE is a parameter (MixingSemantics / CMixing), not derived from the C standard. /7: 'synchronized' and the formatted/unformatted input and output functions of [istream]/[ostream] are parameters of StandardStreamConcurrency. |
| narrow.stream.objects | iostreams-01 | 6/6 | full | The 'otherwise the same as required for basic_ios<char>::init' clause is modelled by taking the state established by init as a parameter (InitSpec). |
| wide.stream.objects | iostreams-01 | 6/6 | full | As for the narrow objects, the basic_ios<wchar_t>::init state is a parameter (InitSpec). |
| iostreams.base | iostreams-02 | 0/0 | full | Section heading with no numbered paragraphs; the clause summary is data (baseClauseSummary). |
| ios.syn | iostreams-02 | 0/0 | full | Header synopsis (no numbered paragraphs): captured as the index table iosSynopsis; the manipulators are proved to be exactly the 24 formalized manipulators. |
| ios.base | iostreams-02 | 0/0 | full | Section heading only (0 paragraphs); the shared static data of ios_base (index, init count) is modeled by IosGlobal. |
| ios.base.general | iostreams-02 | 3/3 | full | The synopsis is an index table (iosBaseSynopsis) naming the Lean declaration of each member; /1 (list of member types) is captured by iosBaseTypes. |
| ios.types | iostreams-02 | 0/0 | heading | Heading only (0 paragraphs); its content is [ios.failure]–[ios.init], each formalized under its own label (see iosBaseTypes). |
| ios.failure | iostreams-02 | 4/4 | full |  |
| ios.fmtflags | iostreams-02 | 2/2 | full | Unspecified constant values are modeled by a Bitmask with distinct bits. |
| ios.iostate | iostreams-02 | 2/2 | full | Unspecified constant values are modeled by a Bitmask with distinct bits. |
| ios.openmode | iostreams-02 | 1/1 | full | Unspecified constant values are modeled by a Bitmask with distinct bits. |
| ios.seekdir | iostreams-02 | 1/1 | full | The constants beg, cur, end are an enumeration; their unspecified values are not modeled. |
| ios.init | iostreams-02 | 3/3 | full | The constructed standard stream objects are abstract (standardStreams); construction of std::cin etc. is not modeled. |
| fmtflags.state | iostreams-02 | 14/14 | full |  |
| ios.base.locales | iostreams-02 | 4/4 | full |  |
| ios.members.static | iostreams-02 | 3/3 | full |  |
| ios.base.storage | iostreams-02 | 9/9 | full | iarray/parray are modeled as finite lists extended with zeros; the "allocated array" and its lifetime are abstract. |
| ios.base.callback | iostreams-02 | 3/3 | full | Callbacks are modeled as pure functions IosBase L → IosBase L invoked in reverse order of registration; the requirement that fn does not throw is not modeled as a property (no exceptions in the model). |
| ios.base.cons | iostreams-02 | 2/2 | full |  |
| fpos | iostreams-02 | 0/0 | heading | Section heading only (0 paragraphs); the class is modeled by Fpos under [fpos.general]. |
| fpos.general | iostreams-02 | 0/0 | full |  |
| fpos.members | iostreams-02 | 2/2 | full |  |
| fpos.operations | iostreams-02 | 2/2 | full | The EqualityComparable remark is modeled with offset equality; the exact meaning of stateT equality, the "trivial" special members (modeled by the three Booleans of StateT mirrored by specialMembers) and the undefined behavior for the invalid value (posArgBehavior) are modeled abstractly, not as C++ type traits. |
| ios | iostreams-02 | 0/0 | heading | Section heading only (0 paragraphs); the class template is modeled by BasicIos under [ios.overview]. |
| ios.overview | iostreams-02 | 0/0 | full | Synopsis captured as the index table basicIosSynopsis; the five member typedefs (char_type, int_type, pos_type, off_type, traits_type) are parameters of BasicIos (charT) and of the stream-buffer model (SB), not derived from a char_traits model. |
| basic.ios.cons | iostreams-02 | 4/4 | full |  |
| basic.ios.members | iostreams-02 | 25/25 | full | copyfmt: the postcondition table (copyfmt_table) is derivable only under CallbacksKeepControl (callbacks that do not alter the copied control information), since copyfmt_event callbacks may legitimately change flags()/width()/etc.; the deep-copy of pword referents is a parameter (deepCopy/external); move/swap leave the moved-from state "valid but unspecified", modeled as rdbuf unchanged and tie = null. |
| iostate.flags | iostreams-02 | 13/13 | full | clear()/setstate()/exceptions() throwing behavior is modeled via a Failure value and Except; the basic_ios::failure object constructed by throw is not modeled as a C++ exception object. |
| std.ios.manip | iostreams-02 | 0/0 | full | Heading only (0 paragraphs); the manipulators are formalized under the four subclauses. |
| fmtflags.manip | iostreams-02 | 29/29 | full |  |
| adjustfield.manip | iostreams-02 | 7/7 | full |  |
| basefield.manip | iostreams-02 | 7/7 | full |  |
| floatfield.manip | iostreams-02 | 10/10 | full |  |
| error.reporting | iostreams-02 | 4/4 | full | /4 (the referenced object is of a type derived from error_category) is captured by the ErrorCategory structure and BehavesAsErrorCategory; the is_error_code_enum specialization is a Boolean predicate on IoErrc, not a class template. |
| stream.buffers | iostreams-03 | 0/0 | heading | Heading only; no paragraphs. |
| streambuf.syn | iostreams-03 | 1/1 | full | The `<streambuf>` synopsis and the /1 prose (types controlling input from and output to character sequences) are recorded as a declaration list; the prose is in the docstring. |
| streambuf.reqts | iostreams-03 | 3/3 | full |  |
| streambuf | iostreams-03 | 0/0 | full | Heading only; the input/output sequence pair is `BufState`. |
| streambuf.general | iostreams-03 | 1/1 | full |  |
| streambuf.cons | iostreams-03 | 4/4 | full |  |
| streambuf.members | iostreams-03 | 0/0 | heading | Heading only. |
| streambuf.locales | iostreams-03 | 4/4 | full |  |
| streambuf.buffer | iostreams-03 | 4/4 | full |  |
| streambuf.pub.get | iostreams-03 | 6/6 | full |  |
| streambuf.pub.pback | iostreams-03 | 2/2 | full |  |
| streambuf.pub.put | iostreams-03 | 2/2 | full |  |
| streambuf.protected | iostreams-03 | 0/0 | heading | Heading only. |
| streambuf.assign | iostreams-03 | 3/3 | full |  |
| streambuf.get.area | iostreams-03 | 6/6 | full |  |
| streambuf.put.area | iostreams-03 | 6/6 | full |  |
| streambuf.virtuals | iostreams-03 | 0/0 | full | Heading only; the record of virtual functions is `Virtuals`. |
| streambuf.virt.locales | iostreams-03 | 3/3 | full |  |
| streambuf.virt.buffer | iostreams-03 | 9/9 | full |  |
| streambuf.virt.get | iostreams-03 | 17/17 | full | The conditions under which `underflow()`/`uflow()`/`xsgetn()` may be called (the `gptr()` null or `gptr() >= egptr()` remarks) are stated as the hypotheses of the `*_spec` theorems rather than as separate predicates. |
| streambuf.virt.pback | iostreams-03 | 6/6 | full |  |
| streambuf.virt.put | iostreams-03 | 7/7 | full | The /4 'effect of consuming a character on the associated output sequence is specified' is a requirement on derived classes and is recorded only in the docstring of `OverflowConstraint`. |
| iostream.format | iostreams-03 | 0/0 | heading | Heading only. |
| istream.syn | iostreams-03 | 0/0 | full | Synopsis has no \pnum; the declarations are listed in order with the subclause that specifies each. |
| ostream.syn | iostreams-03 | 0/0 | full | Synopsis has no \pnum. |
| iomanip.syn | iostreams-03 | 0/0 | full | Synopsis has no \pnum; unspecified return types are recorded with `DeclKind.unspecifiedManipulator`. |
| print.syn | iostreams-03 | 0/0 | full | Synopsis has no \pnum. |
| input.streams | iostreams-04 | 0/0 | full | Section heading only (no numbered paragraphs); the basic_streambuf/char_traits/basic_istream vocabulary it introduces is modelled by the abstract `Traits`, `Streambuf` and `Istream` structures in Model.lean. |
| input.streams.general | iostreams-04 | 1/1 | full |  |
| istream | iostreams-04 | 0/0 | full | Section heading only (no numbered paragraphs); the class template is `basic_istream`. |
| istream.general | iostreams-04 | 3/3 | full |  |
| istream.cons | iostreams-04 | 4/4 | full | The deleted copy constructor is captured only by the absence of a copy operation; `basic_ios::init`/`move` are abstract (they belong to [basic.ios], outside this unit). |
| istream.assign | iostreams-04 | 3/3 | full | The deleted copy assignment is captured only by the absence of such an operation. |
| istream.sentry | iostreams-04 | 7/7 | full | [istream.sentry]/4 is captured only through the abstract `Locale.isSpace` predicate standing for `ctype<charT>::is(space, c)`; the permission to defer or eliminate the tie flush is an implementation liberty that is not modelled (the flush always happens when the put area is non-empty). |
| istream.formatted | iostreams-04 | 0/0 | heading | Section heading only (no numbered paragraphs). |
| istream.formatted.reqmts | iostreams-04 | 1/1 | full |  |
| istream.formatted.arithmetic | iostreams-04 | 6/6 | full | Parsing by `num_get<>::get` is an abstract `NumGet` parameter (it belongs to [locale.num.get], outside this unit); the clamping of /2-3 is proved for a generic `Int` bound rather than for each of `short`, `int`, ... separately, and the `float`/`double`/`long double` conversions of /1 are abstracted by `StandardFP`/`fpOfRank`. |
| istream.extractors | iostreams-04 | 16/16 | full | The array `s` is modelled as a `List C`; the null character `charT()` stored after the extracted characters (/9) is captured by `nullTerminate` and the `*_stored_*` theorems, not as part of the stored list. |
| istream.unformatted | iostreams-04 | 45/45 | full |  |
| istream.manip | iostreams-04 | 3/3 | full | /3 has no normative text beyond the cross-reference to [istream.unformatted]/1. /1 (designated addressable function) is captured by `ws` being a named function template of the header's declaration list (`istreamHeaderDecls`). |
| istream.rvalue | iostreams-04 | 2/2 | full | `Istream` publicly deriving from `ios_base` (/1) is modelled by every `Istream` carrying the `ios_base` state (`rdstate`, `exceptions`); well-formedness of `is >> forward(x)` is modelled as `ext` being a formatted input function. |
| iostreamclass | iostreams-04 | 0/0 | full | Section heading only (no numbered paragraphs); the class template is `basic_iostream`. |
| iostreamclass.general | iostreams-04 | 1/1 | full | `basic_ostream` is outside this unit ([ostream]); its base subobject is modelled minimally by `Ostream` (just `rdbuf()`). |
| iostream.cons | iostreams-04 | 3/3 | full | The `basic_ostream` subobject is modelled by `Ostream` (only `rdbuf()`), so its 'construction' is the record of the buffer; the move constructor is stated through the `basic_istream` move constructor as the text specifies. |
| iostream.dest | iostreams-04 | 1/1 | full |  |
| iostream.assign | iostreams-04 | 2/2 | full | The `basic_ostream` part of `swap` exchanges the buffers (the rest of `basic_ostream` is outside this unit). |
| output.streams | iostreams-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| output.streams.general | iostreams-05 | 1/1 | full |  |
| ostream | iostreams-05 | 0/0 | full | Section heading only (class template synopsis); the synopsis is captured by OstreamMember/basicOstreamMembers/outputFunctionKind. |
| ostream.general | iostreams-05 | 5/5 | full | The "returns *this" and "effective character type" rules are modeled through OstreamState and CharType; overload resolution prose is captured by OverloadStatus/characterInserterStatus rather than a C++ type system. |
| ostream.cons | iostreams-05 | 4/4 | full |  |
| ostream.assign | iostreams-05 | 3/3 | full |  |
| ostream.sentry | iostreams-05 | 5/5 | full | The tie() flushing of a tied stream is modeled abstractly through flushTie. |
| ostream.seeks | iostreams-05 | 6/6 | full |  |
| ostream.formatted | iostreams-05 | 0/0 | heading | Section heading only: no numbered paragraphs of its own. |
| ostream.formatted.reqmts | iostreams-05 | 3/3 | full |  |
| ostream.inserters.arithmetic | iostreams-05 | 6/6 | full | The num_put facet algorithms (digit formatting, grouping) belong to [facet.num.put.virtuals] and are abstracted by NumPutFacet; the stream-side contract (pad, failbit, exceptions) is captured. |
| ostream.inserters | iostreams-05 | 11/11 | full | The extended floating-point behavior (chars_format, showpoint, trailing zeros) is captured as ExtFpPlan/ExtFpSemantics rather than a full formatting algorithm. |
| ostream.inserters.character | iostreams-05 | 5/5 | full |  |
| ostream.formatted.print | iostreams-05 | 5/5 | full | The vformat algorithm itself belongs to [format]; it is abstracted by VFormat. Recommendation [ostream.formatted.print]/6 is recorded as transcodingRecommendation. |
| ostream.unformatted | iostreams-05 | 8/8 | full |  |
| ostream.manip | iostreams-05 | 13/13 | full |  |
| ostream.rvalue | iostreams-05 | 3/3 | full |  |
| std.manip | iostreams-05 | 7/7 | full | The put_money/get_money/put_time/get_time facet algorithms belong to their facet clauses and are abstracted by MoneyPutFacet/MoneyGetFacet/TimePutFacet/TimeGetFacet. |
| ext.manip | iostreams-05 | 10/10 | full | The formatting/extraction algorithms of the money and time facets belong to [facet.time.put.virtuals] etc. and are abstracted by the facet structures; the stream contracts are captured. |
| quoted.manip | iostreams-05 | 3/3 | full |  |
| print.fun | iostreams-05 | 17/17 | full | The vformat algorithm belongs to [format] and is abstracted by VFormat; the C stream operations (flockfile, fwrite, native Unicode API) are abstracted by CStreamOps. Recommendations [print.fun]/18 are not normative and are not formalized. |
| string.streams | iostreams-06 | 0/0 | full | Section heading with no numbered paragraphs; the three class templates are modelled by StreamKind and their synopses by streamSynopsis in Streams.lean. |
| sstream.syn | iostreams-06 | 1/1 | full | The synopsis (header <sstream>) is the data sstreamSynopsis (Prelude.lean): the class templates basic_stringbuf/basic_istringstream/basic_ostringstream/basic_stringstream, the four non-member swap functions and the eight specializations (stringbuf, wstringbuf, istringstream, ...); their signatures are strings, not a C++ declaration grammar. |
| stringbuf | iostreams-06 | 0/0 | full | Class synopsis: member types (stringbufMemberTypes) and base class (stringbufBaseClass) are data; the member declarations are listed in stringbufSynopsis under stringbuf.general. |
| stringbuf.general | iostreams-06 | 2/2 | full | /1 synopsis is the list stringbufSynopsis (MemberKind × signature). /2 (maintained data: buf, high_mark and the basic_streambuf pointer triples) is the record StringBuf (buf, highMark, get, put) with mode; the pointer triples are Option Nat offsets into buf rather than raw pointers. |
| stringbuf.cons | iostreams-06 | 14/14 | full | Constructors are the function construct on CtorArgs (mode, str, modeAlloc, tView); constraints (/8, /11) are the proposition CtorArgs.participates; the implementation-defined growth and setbuf effects are the record StringBufImpl. /13-/14 (move constructor) is moveConstruct with MoveCtorPost proved as moveConstruct_post (offsets gptr-egptr etc. preserved, rhs left empty); the allocator move is modelled as the allocator value being carried over unchanged (moveConstruct with some a). |
| stringbuf.assign | iostreams-06 | 6/6 | full | /1-/2 moveAssign: the assigned-to object is defined to be the move-constructed one (moveAssign_spec), rhs is left in the moved-from state. /3-/6: SwapPre, swapState (exchange, involution), swapNoexcept with SwapPre_of_noexcept (noexcept implies the precondition holds for all pairs). The swap of the base class state is not modelled (basic_streambuf has no observable state here). |
| stringbuf.members | iostreams-06 | 19/19 | full | /1 high_mark semantics is stated only through the theorems strSet_post and strSet_uninitializes (str(s) re-initializes exactly the characters of s). /2-/4 initBufPtrs with InitBufPtrsPost (Stringbuf.lean). /5 getAllocator. /6-/8 str() const & and str(sa) (strConst, strWith with IsAllocator := existence of AllocTraits). /9-/10 str() && is strRvalue (strRvalue_post). /11-/13 view() is view (StringbufCons.lean) and the UB note is viewUseAfterInvalidation. /14-/19 the str setters are strSet (all four overloads); the constraints are StrSetParticipates. The returned basic_string objects are modelled as the character list plus allocator, not as basic_string class-type objects. |
| stringbuf.virtuals | iostreams-06 | 16/16 | full | /1 underflow (underflow_spec). /2-/4 pbackfail: the three ways as pbackfailOutcomes, a deterministic choice pbackfail, the unspecified choice as pbackfailChoice. /5-/8 overflow (overflow, overflow_write, overflow_fails_without_out, growTo); growth policy is StringBufImpl.growth. /9 Table stringbuf.seekoff.pos is seekoffTarget/seekoffPosTable; /10 Table stringbuf.seekoff.newoff is newoff and the null-next-pointer failure is in seekoff; /11 'newoff + off refers to an uninitialized character' is read as a position beyond the high mark (seekFails), i.e. the position high_mark itself is a valid end position (the reading used by existing implementations); /12 seekoffFinish with posOrFail. /13-/14 seekpos (seekpos_spec). /15-/16 setbuf (setbuf_zero, setbuf_returns_this); the implementation-defined effect is StringBufImpl.setbufEffect. |
| istringstream | iostreams-06 | 0/0 | full | Class synopsis (9 constructors, deleted copy operations, move operations, swap, rdbuf, str, view, str setters, exposition-only sb) is streamSynopsis .istring; counts are proved by streamSynopsis_counts. |
| istringstream.general | iostreams-06 | 1/1 | full | The maintained data sb is the sb field of StringStream; the base class subobject is abstract (StreamBase β). |
| istringstream.cons | iostreams-06 | 11/11 | full | All constructors are constructStream on CtorArgs with which / ios_base::in (CtorArgs.orMode); constraints are StreamCtorParticipates; the move constructor is moveConstructStream (base move constructed, sb move constructed, set_rdbuf(addressof(sb)) proved by moveConstructStream_spec). The base class subobject is abstract: its 'move construction' is the identity on β. |
| istringstream.swap | iostreams-06 | 2/2 | full | swapStreams: basic_istream::swap is StreamBase.swapBase (exchanges state, keeps rdbuf pointers), then sb.swap; swapFree is the non-member form. |
| istringstream.members | iostreams-06 | 10/10 | full | rdbuf (const_cast to the contained sb), str() const & / str(sa) / str() && (strLvalue, strWithAllocator, strRvalueStream), view (viewStream), str setters (strSetStream); constraints of str(const T&) are ConvertibleToView := existence of a conversion function. |
| ostringstream | iostreams-06 | 0/0 | full | Synopsis is streamSynopsis .ostring. |
| ostringstream.general | iostreams-06 | 1/1 | full | As for istringstream.general; base class basic_ostream<charT, traits> is StreamKind.baseClass .ostring. |
| ostringstream.cons | iostreams-06 | 11/11 | full | constructStream with which / ios_base::out; otherwise as istringstream.cons. |
| ostringstream.swap | iostreams-06 | 2/2 | full | As istringstream.swap. |
| ostringstream.members | iostreams-06 | 10/10 | full | As istringstream.members. |
| stringstream | iostreams-06 | 0/0 | full | Synopsis is streamSynopsis .string. |
| stringstream.general | iostreams-06 | 1/1 | full | As for istringstream.general; base class basic_iostream<charT, traits> is StreamKind.baseClass .string. |
| stringstream.cons | iostreams-06 | 11/11 | full | constructStream with which / ios_base::out / ios_base::in; otherwise as istringstream.cons. |
| stringstream.swap | iostreams-06 | 2/2 | full | As istringstream.swap. |
| stringstream.members | iostreams-06 | 10/10 | full | As istringstream.members. |
| span.streams | iostreams-07 | 0/0 | heading | Section heading only ([span.streams.overview] holds its note). |
| span.streams.overview | iostreams-07 | 1/1 | full |  |
| spanstream.syn | iostreams-07 | 0/0 | full | Header synopsis: no numbered paragraphs; the declaration list (4 class templates, 4 swap functions, 8 aliases) is data. |
| spanbuf | iostreams-07 | 0/0 | heading | Section heading only. |
| spanbuf.general | iostreams-07 | 2/2 | full | The exposition-only `mode` and `buf` are the `mode`/`buf` fields of `SpanBuf`. |
| spanbuf.cons | iostreams-07 | 3/3 | full | Whether the move source is empty is implementation-defined: modelled by the `emptied` Boolean parameter of `moveConstructModel`. |
| spanbuf.assign | iostreams-07 | 3/3 | full |  |
| spanbuf.members | iostreams-07 | 3/3 | full |  |
| spanbuf.virtuals | iostreams-07 | 8/8 | full | `imbue` ([spanbuf.virtuals]/9: does nothing) is not modelled as a separate declaration. |
| ispanstream | iostreams-07 | 0/0 | heading | Section heading only. |
| ispanstream.general | iostreams-07 | 1/1 | full | The note on string literals (the terminating '\0' is included) is checked by a `#guard` on `SpanStream.construct`. |
| ispanstream.cons | iostreams-07 | 4/4 | full | The `ROS&&` constraints (borrowed_range, convertibility) are recorded as `RosConstraints`, not derived from a range/concept model. |
| ispanstream.swap | iostreams-07 | 2/2 | full |  |
| ispanstream.members | iostreams-07 | 5/5 | full |  |
| ospanstream | iostreams-07 | 0/0 | heading | Section heading only. |
| ospanstream.general | iostreams-07 | 0/0 | full |  |
| ospanstream.cons | iostreams-07 | 2/2 | full |  |
| ospanstream.swap | iostreams-07 | 2/2 | full |  |
| ospanstream.members | iostreams-07 | 3/3 | full |  |
| spanstream | iostreams-07 | 0/0 | heading | Section heading only. |
| spanstream.general | iostreams-07 | 0/0 | full |  |
| spanstream.cons | iostreams-07 | 2/2 | full |  |
| spanstream.swap | iostreams-07 | 2/2 | full |  |
| spanstream.members | iostreams-07 | 3/3 | full |  |
| file.streams | iostreams-07 | 0/0 | heading | Section heading only. |
| fstream.syn | iostreams-07 | 3/3 | full | /2 is a note; it is captured by the `Codecvt.wide2` instance (two extern bytes per intern character) against `Codecvt.identity` (one byte per character): the file is a source or sink of bytes whatever `charT` is. |
| file.native | iostreams-07 | 2/2 | full | Trivial copyability and `semiregular` modelling are represented by the `copy` operation with a copy-equality law for the two instances; they are not derived from a type model. |
| filebuf | iostreams-07 | 0/0 | heading | Section heading only. |
| filebuf.general | iostreams-07 | 7/7 | full | The C `FILE` restrictions of /2–3 are modelled on the abstract state (`openForReading`/`openForWriting` gate `readInput`/`writeOutput`; one position per handle in `CFilePositions`); the overridden virtual functions of [filebuf.virtuals] are not re-derived from the gated operations. |
| filebuf.cons | iostreams-07 | 5/5 | full | The implementation-defined choice of /3 is the `copied` parameter of `Filebuf.moveConstructModel`; which choice an implementation makes is not fixed. |
| filebuf.assign | iostreams-07 | 4/4 | full |  |
| filebuf.members | iostreams-07 | 12/12 | full | Table [filebuf.open.modes] is `openModeTable`; `open()` calls `clear()` on the base class on success ([filebuf.members]/2), which is not modelled here (the buffer has no `basic_ios` state). Exceptions are modelled by the `CloseOutcome.rethrow` outcome of `close()` only. |
| filebuf.virtuals | iostreams-07 | 22/22 | full | `underflow` and `uflow` are not modelled as operations on the state: only the conversion step `underflowLoop` (with its `Codecvt` and `CStdio` parameters) and the get-area helpers exist, so /2–3 are captured at the level of the conversion loop, not of the member function's effect on the input sequence. `overflow`, `setbuf`, `seekoff`, `seekpos`, `sync` and `imbue` are specified; `updateOutput`, `writeUnshift`, `updateInput`, `mkPos`, `fsetpos` and the `prim` of `close()` are parameters. The position recovery requirement of /2 is stated as one `posOf` position per converted character. Implementation-defined `sync` with a get area is `BehaviorClass.implementationDefined`. The observable checkpoint of /5 is recorded as `observableCheckpoint`, not derived from [intro.abstract]. |
| ifstream | iostreams-07 | 0/0 | heading | Section heading only. |
| ifstream.general | iostreams-07 | 1/1 | full |  |
| ifstream.cons | iostreams-07 | 6/6 | full | The `filesystem::path` overloads (/3, /5) are covered by `FileName.toCstr` in `Filebuf.openWithString` and the `bufferMode` identification; `setstate(failbit)` is modelled by `IosState.setstate`. |
| ifstream.swap | iostreams-07 | 2/2 | full |  |
| ifstream.members | iostreams-07 | 6/6 | full |  |
| ofstream | iostreams-07 | 0/0 | heading | Section heading only. |
| ofstream.general | iostreams-07 | 1/1 | full |  |
| ofstream.cons | iostreams-07 | 6/6 | full | The `filesystem::path` overloads (/3, /5) are covered by `FileName.toCstr` in `Filebuf.openWithString`. |
| ofstream.swap | iostreams-07 | 2/2 | full |  |
| ofstream.members | iostreams-07 | 6/6 | full |  |
| fstream | iostreams-07 | 0/0 | heading | Section heading only. |
| fstream.general | iostreams-07 | 1/1 | full |  |
| fstream.cons | iostreams-07 | 6/6 | full | The `filesystem::path` overloads (/3, /5) are covered by `FileName.toCstr` in `Filebuf.openWithString`. |
| fstream.swap | iostreams-07 | 2/2 | full |  |
| fstream.members | iostreams-07 | 6/6 | full |  |
| syncstream | iostreams-08 | 0/0 | full |  |
| syncstream.syn | iostreams-08 | 1/1 | full |  |
| syncstream.syncbuf | iostreams-08 | 0/0 | heading | Clause heading only; the overview paragraph describing the class is [syncstream.syncbuf.overview]/2. |
| syncstream.syncbuf.overview | iostreams-08 | 1/1 | full |  |
| syncstream.syncbuf.cons | iostreams-08 | 8/8 | full |  |
| syncstream.syncbuf.assign | iostreams-08 | 6/6 | full |  |
| syncstream.syncbuf.members | iostreams-08 | 8/8 | full |  |
| syncstream.syncbuf.virtuals | iostreams-08 | 2/2 | full |  |
| syncstream.syncbuf.special | iostreams-08 | 1/1 | full |  |
| syncstream.osyncstream | iostreams-08 | 0/0 | heading | Clause heading only. |
| syncstream.osyncstream.overview | iostreams-08 | 3/3 | full |  |
| syncstream.osyncstream.cons | iostreams-08 | 5/5 | full |  |
| syncstream.osyncstream.members | iostreams-08 | 5/5 | full |  |
| filesystems | iostreams-08 | 0/0 | full | Clause heading only. |
| fs.general | iostreams-08 | 5/5 | full |  |
| fs.conformance | iostreams-08 | 0/0 | heading | Clause heading only. |
| fs.conformance.general | iostreams-08 | 1/1 | full |  |
| fs.conform.9945 | iostreams-08 | 3/3 | full |  |
| fs.conform.os | iostreams-08 | 2/2 | full |  |
| fs.race.behavior | iostreams-08 | 2/2 | full |  |
| fs.req | iostreams-08 | 5/5 | full |  |
| fs.filesystem.syn | iostreams-08 | 1/1 | full | The synopsis is listed as signatures; the entities themselves (path, filesystem_error, directory iterators, enumerations, operations) are specified in later units. formatter<filesystem::path, charT> and hash<filesystem::path> are only listed. |
| fs.err.report | iostreams-08 | 3/3 | full |  |
| fs.class.path | iostreams-09 | 0/0 | heading | Section heading only: no numbered paragraphs; groups the subclauses. |
| fs.class.path.general | iostreams-09 | 9/9 | full | Encoding conversions are abstract (EncodingConv, see [fs.path.type.cvt]); the implementation-defined meaning of dot-dot relative to a root-directory ([fs.path.generic]/3) is not modelled beyond treating dot-dot as a filename element. |
| fs.path.generic | iostreams-09 | 6/6 | full | The grammar is modelled on lists of characters (no character encoding); 'implementation-defined root-name' is a field of the PathOS operating-system record. |
| fs.path.cvt | iostreams-09 | 0/0 | heading | Section heading only; the two sub-subclauses carry the paragraphs. |
| fs.path.fmt.cvt | iostreams-09 | 8/8 | full |  |
| fs.path.type.cvt | iostreams-09 | 3/3 | full |  |
| fs.path.req | iostreams-09 | 4/4 | full |  |
| fs.path.member | iostreams-09 | 0/0 | heading | Section heading only; the member subclauses carry the paragraphs. |
| fs.path.construct | iostreams-09 | 7/7 | full |  |
| fs.path.assign | iostreams-09 | 8/8 | full |  |
| fs.path.append | iostreams-09 | 7/7 | full |  |
| fs.path.concat | iostreams-09 | 4/4 | full |  |
| fs.path.modifiers | iostreams-09 | 15/15 | full |  |
| fs.path.native.obs | iostreams-09 | 9/9 | full | The conversion performed for a value type other than value_type remains an abstract Encoder/EncodingConv, because the draft leaves the method of conversion unspecified. |
| fs.path.generic.obs | iostreams-09 | 7/7 | full | The conversion performed for a value type other than value_type remains abstract, as the draft leaves it unspecified. |
| fs.path.compare | iostreams-09 | 2/2 | full |  |
| fs.path.decompose | iostreams-09 | 13/13 | full |  |
| fs.path.query | iostreams-09 | 12/12 | full |  |
| fs.path.gen | iostreams-09 | 9/10 | partial | The notes /7 and /10 (advice to apply lexically_normal() for consistent matching of elements) are non-normative and have no separate Lean content beyond lexicallyNormal_no_dot. |
| fs.path.itr | iostreams-09 | 7/7 | full |  |
| fs.path.io | iostreams-09 | 4/4 | full | The quoted manipulator is modelled by quotedOut/readQuoted on lists of characters (no streams or basic_string). |
| fs.path.nonmember | iostreams-09 | 6/6 | full | Path equivalence implying equality is refuted on a file system model; equivalence itself (resolution to the same entity) is a parameter of the model, as the draft defines it only through the operational functions of [fs.op]. |
| fs.path.fmtr | iostreams-09 | 0/0 | heading | Section heading only. |
| fs.path.fmtr.general | iostreams-09 | 0/0 | heading | Section heading only; no numbered paragraphs. |
| fs.path.fmtr.funcs | iostreams-09 | 6/6 | full | Formatting is on lists of characters; the fill-and-align and width productions are parsed by parsePathSpec/parseAlign/parseWidth and applied by formatPath, but the formatter is not a type-formatter for std::format (no FormatContext). |
| fs.path.hash | iostreams-09 | 1/1 | full |  |
| fs.class.filesystem.error | iostreams-09 | 0/0 | heading | Section heading only. |
| fs.class.filesystem.error.general | iostreams-09 | 1/1 | full |  |
| fs.filesystem.error.members | iostreams-09 | 7/7 | full | System error / error_code is a local ErrorCode record (the <system_error> facility is not part of this unit). |
| fs.enum | iostreams-09 | 0/0 | heading | Section heading only. |
| fs.enum.path.format | iostreams-09 | 1/1 | full |  |
| fs.enum.file.type | iostreams-09 | 1/1 | full | Values are distinct tags; the 'none' tag is modelled by FileType.other. |
| fs.enum.copy.opts | iostreams-09 | 1/1 | full | Bitmask constants are Boolean fields of a record; 'unspecified' means the all-false record. |
| fs.enum.perms | iostreams-09 | 1/1 | full | Perms is a natural number with the POSIX octal values; the implementation-defined 'other' permission bits are not modelled. |
| fs.enum.perm.opts | iostreams-09 | 1/1 | full |  |
| fs.enum.dir.opts | iostreams-09 | 1/1 | full |  |
| fs.class.file.status | iostreams-09 | 0/0 | heading | Section heading only. |
| fs.class.file.status.general | iostreams-09 | 1/1 | full |  |
| fs.file.status.cons | iostreams-09 | 1/1 | full |  |
| fs.file.status.obs | iostreams-09 | 2/2 | full |  |
| fs.file.status.mods | iostreams-09 | 2/2 | full |  |
| fs.class.directory.entry | iostreams-10 | 0/0 | full | Clause heading only: the class itself is modeled by `DirectoryEntry` under [fs.class.directory.entry.general]. |
| fs.class.directory.entry.general | iostreams-10 | 3/4 | partial | /3 (note: directory_iterator may cache attributes without calling refresh) and /4 (example about cached last write times) are non-normative; the caching mechanism they illustrate is modeled by `Cache`, `DirectoryEntry.cached` and `Cache.merge`. |
| fs.dir.entry.cons | iostreams-10 | 3/3 | full |  |
| fs.dir.entry.mods | iostreams-10 | 7/7 | full | On an error the draft leaves the cached attribute values unspecified; the model stores the attributes queried before the first error (`refreshGo_spec`), which is one permitted outcome. /7 (directory_iterator shall not call refresh) is captured structurally: directory iterators build entries with `DirectoryEntry.cached` and never call `refreshGo`. |
| fs.dir.entry.obs | iostreams-10 | 32/32 | full | The error-free observers are modeled as the error-code observers composed with the shared `reportAsException` of [fs.err.report] (so every Throws paragraph is covered by the same throwing-mode theorem); the file-system functions themselves (`file_size`, `status`, ...) are parameters of `Ctx` owned by [fs.op.funcs]. |
| fs.dir.entry.io | iostreams-10 | 1/1 | full | The `operator<<` for `path` ([fs.path.io]) is a parameter `Ostream.insertPath`; only the delegation of [fs.dir.entry.io] is modeled. |
| fs.class.directory.iterator | iostreams-10 | 0/0 | full | Clause heading only: the class itself is modeled by `DirectoryIterator` under [fs.class.directory.iterator.general]. |
| fs.class.directory.iterator.general | iostreams-10 | 11/11 | full | /8 (order of entries is unspecified): the order is an explicit parameter (whatever the implementation's directory listing `Ctx.readdir` yields); `DirectoryIterator.order_unspecified` shows every permutation of a directory's names is the order of some file system with the same nodes. /9 is the note on the mechanism for cached attributes (non-normative). |
| fs.dir.itr.members | iostreams-10 | 11/11 | full | The copy/move constructors and destructor have no paragraphs of their own (synopsis only); copy is modeled and the move constructor shares the copy model. |
| fs.dir.itr.nonmembers | iostreams-10 | 3/3 | full |  |
| fs.class.rec.dir.itr | iostreams-10 | 0/0 | full | Clause heading only: the class itself is modeled by `RecursiveDirectoryIterator` under [fs.class.rec.dir.itr.general]. |
| fs.class.rec.dir.itr.general | iostreams-10 | 2/4 | partial | /2 (undefined behavior when `options`, `depth`, `recursion_pending`, `pop` or `disable_recursion_pending` is called on a non-dereferenceable iterator) is not modeled as a precondition: the functions are total on the model and only their values on dereferenceable iterators are specified. /4 (note: cycles make the end iterator unreachable) is non-normative and not modeled. |
| fs.rec.dir.itr.members | iostreams-10 | 25/28 | partial | /5, /6 (notes) and /29 (note) are non-normative. /26 (remarks: copies of the previous value of *this need no longer be dereferenceable or comparable) is a library fact about iterator invalidation that the functional model does not express. The copy/move constructors have no paragraphs of their own (synopsis only) and are modeled by `copy`. `follow_directory_symlink` is stored in `options` but no example directory cycle is exercised. |
| fs.rec.dir.itr.nonmembers | iostreams-10 | 2/3 | partial | /1 only states that these functions enable range-based for; it has no separate requirement beyond `begin`/`end`. |
| fs.op.funcs | iostreams-11 | 0/0 | heading | Section heading only ([fs.op.funcs] has no numbered paragraphs); the operation functions are recorded in CppStd.Iostreams.Part11.operationFunctions under fs.op.funcs.general. |
| fs.op.funcs.general | iostreams-11 | 2/2 | full |  |
| fs.op.absolute | iostreams-11 | 7/7 | full |  |
| fs.op.canonical | iostreams-11 | 4/4 | full | /4 is formalized by canonicalCore_not_exists (!exists(p) is an error). |
| fs.op.copy | iostreams-11 | 7/7 | full |  |
| fs.op.copy.file | iostreams-11 | 7/7 | full |  |
| fs.op.copy.symlink | iostreams-11 | 2/2 | full |  |
| fs.op.create.directories | iostreams-11 | 4/4 | full | /4 (O(n) complexity) is captured by the fuel of createDirectoriesCoreFuel being p.entries.length. |
| fs.op.create.directory | iostreams-11 | 6/6 | full |  |
| fs.op.create.dir.symlk | iostreams-11 | 5/5 | full |  |
| fs.op.create.hard.lk | iostreams-11 | 4/4 | full |  |
| fs.op.create.symlink | iostreams-11 | 4/4 | full |  |
| fs.op.current.path | iostreams-11 | 8/8 | full |  |
| fs.op.equivalent | iostreams-11 | 4/4 | full |  |
| fs.op.exists | iostreams-11 | 5/5 | full |  |
| fs.op.file.size | iostreams-11 | 3/3 | full |  |
| fs.op.hard.lk.ct | iostreams-11 | 2/2 | full |  |
| fs.op.is.block.file | iostreams-11 | 3/3 | full |  |
| fs.op.is.char.file | iostreams-11 | 3/3 | full |  |
| fs.op.is.directory | iostreams-11 | 3/3 | full |  |
| fs.op.is.empty | iostreams-11 | 2/2 | full |  |
| fs.op.is.fifo | iostreams-11 | 3/3 | full |  |
| fs.op.is.other | iostreams-11 | 3/3 | full |  |
| fs.op.is.regular.file | iostreams-11 | 5/5 | full |  |
| fs.op.is.socket | iostreams-11 | 3/3 | full |  |
| fs.op.is.symlink | iostreams-11 | 3/3 | full |  |
| fs.op.last.write.time | iostreams-11 | 5/5 | full |  |
| fs.op.permissions | iostreams-11 | 5/5 | full |  |
| fs.op.proximate | iostreams-11 | 4/4 | full |  |
| fs.op.read.symlink | iostreams-11 | 2/2 | full |  |
| fs.op.relative | iostreams-11 | 4/4 | full |  |
| fs.op.remove | iostreams-11 | 4/4 | full |  |
| fs.op.remove.all | iostreams-11 | 4/4 | full |  |
| fs.op.rename | iostreams-11 | 2/2 | full |  |
| fs.op.resize.file | iostreams-11 | 2/2 | full |  |
| fs.op.space | iostreams-11 | 3/3 | full |  |
| fs.op.status | iostreams-11 | 7/7 | full |  |
| fs.op.status.known | iostreams-11 | 1/1 | full |  |
| fs.op.symlink.status | iostreams-11 | 5/5 | full |  |
| fs.op.temp.dir.path | iostreams-11 | 5/5 | full |  |
| fs.op.weakly.canonical | iostreams-11 | 4/4 | full |  |
| c.files | iostreams-11 | 0/0 | heading | Section heading only; the subclauses cstdio.syn and cinttypes.syn are formalized in CStdio.lean and CFiles.lean. |
| cstdio.syn | iostreams-11 | 4/4 | full |  |
| cinttypes.syn | iostreams-11 | 2/2 | full | The vfprintf-style variadic and wide-character details of strtoimax are simplified (leading decimal digits only). |
| thread | threads-01 | 0/0 | heading |  |
| thread.general | threads-01 | 1/1 | full |  |
| thread.req | threads-01 | 0/0 | heading |  |
| thread.req.paramname | threads-01 | 1/1 | full |  |
| thread.req.exception | threads-01 | 2/2 | full |  |
| thread.req.native | threads-01 | 1/1 | full |  |
| thread.req.timing | threads-01 | 8/8 | full |  |
| thread.req.lockable | threads-01 | 0/0 | heading |  |
| thread.req.lockable.general | threads-01 | 4/4 | full |  |
| thread.req.lockable.basic | threads-01 | 5/5 | full |  |
| thread.req.lockable.req | threads-01 | 4/4 | full |  |
| thread.req.lockable.timed | threads-01 | 7/7 | full |  |
| thread.req.lockable.shared | threads-01 | 7/7 | full |  |
| thread.req.lockable.shared.timed | threads-01 | 5/5 | full |  |
| thread.stoptoken | threads-01 | 0/0 | heading |  |
| thread.stoptoken.intro | threads-01 | 6/6 | full |  |
| thread.stoptoken.syn | threads-01 | 0/0 | full |  |
| stoptoken.concepts | threads-01 | 12/12 | full | Exposition-only concepts are modeled as Lean classes with wrapper projections; the synopsis and the grammar of `stoppable-callback-for` are transcribed as Boolean syntax requirements over the type-trait oracle. |
| stoptoken | threads-01 | 0/0 | heading |  |
| stoptoken.general | threads-01 | 2/2 | full |  |
| stoptoken.mem | threads-01 | 3/3 | full |  |
| stopsource | threads-01 | 0/0 | heading |  |
| stopsource.general | threads-01 | 2/2 | full |  |
| stopsource.cons | threads-01 | 3/3 | full | The deleted move constructor is captured only through the copyable oracle; allocation failure is a Boolean parameter. |
| stopsource.mem | threads-01 | 5/5 | full |  |
| stopcallback | threads-01 | 0/0 | heading |  |
| stopcallback.general | threads-01 | 3/3 | full |  |
| stopcallback.cons | threads-01 | 3/3 | full | The constructor is modeled on an abstract stop state store; whether a callback is invoked immediately depends on the stop state, which is a parameter. |
| stoptoken.never | threads-01 | 1/1 | full |  |
| stoptoken.inplace | threads-01 | 0/0 | heading |  |
| stoptoken.inplace.general | threads-01 | 1/1 | full |  |
| stoptoken.inplace.mem | threads-01 | 5/5 | full | The lifetime notes (undefined / implementation-defined behavior after the destructor starts) are classified as BehaviorClass values parameterized by the happens-before fact, not derived from an object-lifetime model. |
| stopsource.inplace | threads-01 | 0/0 | heading |  |
| stopsource.inplace.general | threads-01 | 1/1 | full |  |
| stopsource.inplace.cons | threads-01 | 2/2 | full | The deleted copy/move members of the synopsis are captured by the sole-owner reading; no separate Requirement is stated for them. |
| stopsource.inplace.mem | threads-01 | 4/4 | full |  |
| stopcallback.inplace | threads-01 | 0/0 | heading |  |
| stopcallback.inplace.general | threads-01 | 2/2 | full |  |
| stopcallback.inplace.cons | threads-01 | 3/3 | full |  |
| thread.threads | threads-01 | 0/0 | heading |  |
| thread.threads.general | threads-01 | 1/1 | full |  |
| thread.syn | threads-01 | 0/0 | full |  |
| thread.thread.class | threads-01 | 0/0 | heading |  |
| thread.thread.class.general | threads-01 | 1/1 | full |  |
| thread.attributes | threads-01 | 0/0 | heading |  |
| thread.attributes.general | threads-01 | 3/3 | full | Paragraph 3 ("may affect the new thread's behavior") is captured only as the classification implementation-defined; no model of the new thread's behavior under attributes exists. |
| thread.attributes.hint | threads-01 | 2/2 | full | The two recommended practices are parameterized by an implementation predicate (whether the name is stored) and by the character encoding function. |
| thread.attributes.size | threads-01 | 4/4 | full | The adjustment of the stack size (paragraph 2) is an unconstrained implementation parameter. |
| thread.thread.id | threads-01 | 14/14 | full |  |
| thread.thread.constr | threads-01 | 11/11 | full | The argument pack split (Attrs/F/FArgs) and the Constraints/Mandates are stated over the type-trait oracle; the new thread's invocation is modeled as an arbitrary function; `terminate` on uncaught exception is a Boolean classification. |
| thread.thread.destr | threads-01 | 1/1 | full |  |
| thread.thread.assign | threads-01 | 3/3 | full |  |
| thread.thread.member | threads-01 | 12/12 | full | Error-condition detection (deadlock, validity) is an explicit detection parameter; the blocking itself is not modeled as time. |
| thread.thread.static | threads-01 | 1/1 | full | The note (value is only a hint) is a parameterized recommendation. |
| thread.thread.algorithm | threads-01 | 1/1 | full |  |
| thread.jthread.class | threads-01 | 0/0 | heading |  |
| thread.jthread.class.general | threads-01 | 1/1 | full |  |
| thread.jthread.cons | threads-01 | 15/15 | full | As for thread: the new thread's invocation (with or without the stop token) is an arbitrary function selected by a Boolean well-formedness parameter; the stop state allocation is an address parameter. |
| thread.jthread.mem | threads-01 | 12/12 | full | Specified by delegation to the thread member specifications via mapState; the stop source is carried unchanged. |
| thread.jthread.stop | threads-01 | 3/3 | full |  |
| thread.jthread.special | threads-01 | 1/1 | full |  |
| thread.jthread.static | threads-01 | 1/1 | full |  |
| thread.thread.this | threads-01 | 9/9 | full | Blocking durations are not modeled as time: sleep_until/sleep_for are specified through the timeout operation list of [thread.req.timing] (exceptions, return values); the wake-time formulas of [thread.req.timing] apply and are cited, not re-proved here. |
| atomics | threads-01 | 0/0 | heading | Section title only; the Clause [atomics] is formalized in its own units. |
| atomics.general | threads-02 | 2/2 | full | The atomic properties (static storage duration, aggregate initialization, trivial destructor for atomic<T>) are recorded as predicates over AtomicImpl; the general library-wide 'atomic operations' of clause 31 that are referenced by /1 are parameters. |
| atomics.syn | threads-02 | 0/0 | full | The synopsis is captured as data: 23 atomic<T> families, 6 atomic_flag families and the fence functions, 108 signatures, all noexcept; parameter/return types use COPYCV(T, void)* for addressReturnType. |
| atomics.alias | threads-02 | 2/2 | full | The consistency of the least-fast and N-bit aliases (atomic_intN_t etc.) with the fundamental types is a predicate on a declaration environment (intNAliasesConsistent); it is checked only on the example environment. |
| atomics.order | threads-02 | 13/13 | full | Happens-before, synchronizes-with, release sequences, coherence-ordered-before, the single total order S and the read-modify-write rules are inductive definitions with the paragraph constraints as axioms of AtomicModel; the out-of-thin-air requirement is captured as a no-out-of-thin-air property of a happens-before ranking (NoOutOfThinAir_of_ranking) rather than a complete formal semantics of implementations. |
| atomics.lockfree | threads-02 | 5/5 | full | Operations that 'are' lock-free are represented by LockFreeProperty per type; the 'should be' recommendations (consistency of is_lock_free, efficiency of atomic_signed_lock_free) are recorded as predicates, not derived. |
| atomics.wait | threads-02 | 4/4 | full | The effects of notify_one/notify_all are relations over an execution; 'eligible to be unblocked' is defined relative to a wait's blocking phase. Implementation latitude (removing calls, spurious unblocks) is captured only as the absence of progress guarantees. |
| atomics.ref.generic | threads-02 | 0/0 | full | Synopsis captured in Threads.Part02.RefGeneral (AtomicRef with referenced object, lifetime and operations). |
| atomics.ref.generic.general | threads-02 | 5/5 | full | Program ill-formedness (volatile and not always lock-free) is a decision procedure atomicRefVolatileWellFormed; lifetime and concurrency requirements (atomic_with_respect_to, accessesThroughRefs) are predicates on programs; 'implementation-defined' access through non-atomic refs is left open as the Concurrent relation. |
| atomics.ref.ops | threads-02 | 37/37 | full | Specifications of required_alignment (with the /2 note as RaisedAlignmentForLockFree), is_always_lock_free, is_lock_free, constructors, store/operator=/load/conversion, exchange, compare_exchange_weak/strong (value-representation comparison, the one-argument failure-order rule, spurious weak failure, RMW-versus-load classification), wait (fuel-based loop, an atomic waiting operation), notify_one/notify_all (effects, atomic notifying operations under UnblocksSound) and address() are relations over the referenced value and the memory model; memory effects of read-modify-writes use MemoryAffectedRMW. The notes in /27 are remarks captured by casOutcomes.spurious; the examples are not repeated. |
| atomics.ref.int | threads-02 | 15/15 | full | fetch_key/store_key/operator op= are specified with two's complement wraparound arithmetic (computeSigned, executable on 8-bit examples, shown to be the unsigned computation converted back), max/min as the algorithms (greatest/least, returns an argument), no undefined results; Table atomic.types.int.comp is data; IntArithOps classifies the operations as read-modify-write / modify-write in the memory model. The note that atomic_ref<bool> uses the primary template is captured by IsIntegralRefType excluding bool. |
| atomics.ref.float | threads-02 | 18/18 | full | FPResult gives the allowed results of fetch_max/fminimum/... including NaN and signed-zero rules; FPResult_total gives no undefined behavior for any arguments (given a NaN value); ConformsToNumericLimits ties NaN/inf to numeric_limits; FPEnvironment models that the atomic operation's floating-point environment may differ from the calling thread's (FetchKeySpecEnv); the -0 recommendation is recommendsNegativeZero. Tree reductions are not modelled beyond FPResult being a relation. |
| atomics.ref.pointer | threads-02 | 18/18 | full | Pointer arithmetic (add/sub with element size), max/min, and the rule that an invalid result is replaced by the reinterpret_cast round trip except during constant evaluation (PointerRepr.compute, no_undefined_behavior) are formalized; the complete-object-type mandate and RMW/modify-write classes are PointerArithOps; the note that < does not establish a strict weak ordering across complete objects is noStrictWeakOrderAcrossObjects (within one object it does: PointerOrder_irrefl/trans). |
| atomics.ref.memop | threads-02 | 9/9 | full | operator++/-- and their postfix forms are defined in terms of fetch_add/fetch_sub with operand 1 over an ArithModel; the 'member operators common to integers and pointers' requirement is HasMemberOperators. |
| atomics.types.generic | threads-03 | 0/0 | full | Synopsis-only subclause (no numbered paragraphs): the class template synopsis is captured by Member/Overload/primarySynopsis; the atomic<T> synopsis for bool, integral, floating-point and pointer types lives in the respective specialization modules. |
| atomics.types.generic.general | threads-03 | 3/3 | full | Whether a type is 'trivially copyable' etc. is an oracle (TypeTraits) owned by [meta.type.synopsis]; the recommendation on using shared_ptr for non-trivially-copyable types (/2 Note) is non-normative and not modelled. |
| atomics.types.operations | threads-03 | 38/38 | full | 'Memory is affected according to the value of order' and the synchronization of compare_exchange (intro.multithread, intro.races) are captured only as the memory-order argument and the operation's OpKind; there is no memory model to compute happens-before. The representations of the object value vs. the value of expected in memcmpCAS are a parameter (ValueReprEq). |
| atomics.types.int | threads-03 | 15/15 | full | The two's-complement representation and signed→unsigned conversions are parameters of CppStd.Implementation (widths, isSigned); /4 Note (result is the value that would be computed by the corresponding signed/unsigned arithmetic) is captured by arithResult and its theorems. |
| atomics.types.float | threads-03 | 19/19 | full | The C computations fmaximum, fminimum, fmaximum_num, fminimum_num ([c.math]) are modelled on an abstract FP value type with fpMaximum/fpMinimum/fpMaximumNum/fpMinimumNum (the signed-zero choices of fmaximum_num/fminimum_num are an unspecified 'either'); the floating-point arithmetic of the type (addition/subtraction and representability) is a parameter (FloatArith) owned by [expr.add]/[basic.fundamental]. |
| atomics.types.pointer | threads-03 | 16/16 | full | Pointer arithmetic is parameterized by sizeof(T) (PointerArith.size) and the pointer '<' is a parameter; the 'undefined address' results are modelled as pointer values not valid in the context with the /2 reinterpret_cast rule (sanitize). |
| atomics.types.memop | threads-03 | 8/8 | full | The 'is_always_lock_free is true' constraint on the volatile overloads is captured through AtomicOps.volatileAllowed; lock-freedom itself is an implementation choice (AtomicImplChoices). |
| util.smartptr.atomic | threads-03 | 0/0 | heading | Heading only (no numbered paragraphs); the header <memory> note and the shared-ownership statement are captured under util.smartptr.atomic.general. |
| util.smartptr.atomic.general | threads-03 | 3/3 | full | The use_count accounting is captured as an event trace (wellSequenced); there is no concurrency model in which 'sequenced after' is computed. |
| util.smartptr.atomic.shared | threads-03 | 26/26 | full | 'as if by p.swap(desired)' is captured by swapStore (the post-state and the new value of desired); 'The use_count update corresponding to the write to expected is part of the atomic operation' is captured only as the Remarks-level statement cas_remarks; the definition of shared_ptr is a local model (SmartPtr). |
| util.smartptr.atomic.weak | threads-03 | 25/25 | full | The specification is identical to that of atomic<shared_ptr<T>> with weak_ptr<T> (weakSynopsis = sharedSynopsis); SmartPtrOps covers both. The [util.smartptr.atomic.weak] synopsis block itself (empty, 'see above') is not restated. |
| atomics.nonmembers | threads-03 | 2/2 | full | The existence of the member function for a given specialization is a parameter (NonMemberCall.hasMember); the C/C++ header note (/2) is non-normative and reflected only by nonMemberNames. |
| atomics.flag | threads-04 | 21/21 | full |  |
| atomics.fences | threads-04 | 7/7 | full |  |
| stdatomic.h.syn | threads-04 | 4/4 | full |  |
| thread.mutex | threads-05 | 0/0 | full | Section heading; its content is the subclauses below. |
| thread.mutex.general | threads-05 | 1/1 | full | Mechanisms (mutexes, locks, call once) are each formalized in the subclauses; the paragraph itself has no rule. |
| mutex.syn | threads-05 | 0/0 | full | Header synopsis captured as the list of declared names. |
| shared.mutex.syn | threads-05 | 0/0 | full | Header synopsis captured as the list of declared names. |
| thread.mutex.requirements | threads-05 | 0/0 | full | Heading; content is in the subclauses below. |
| thread.mutex.requirements.general | threads-05 | 1/1 | full | Ownership of a mutex is modelled as the abstract state MutexState. |
| thread.mutex.requirements.mutex | threads-05 | 0/0 | full | Heading only. |
| thread.mutex.requirements.mutex.general | threads-05 | 25/25 | full |  |
| thread.mutex.class | threads-05 | 5/5 | full | Synchronization and throws clauses are consequences of the mutex requirements (MeetsMutexRequirements); the deadlock note is illustrated by an example on the reference implementation. |
| thread.mutex.recursive | threads-05 | 4/4 | full | Levels of recursion are modelled by the level count of the owner (MutexState.levels); the maximum level is implementation-defined (MutexImpl.maxLevel). |
| thread.timedmutex.requirements | threads-05 | 0/0 | full | Heading only. |
| thread.timedmutex.requirements.general | threads-05 | 15/15 | full | Duration and time_point are abstract Duration/TimePoint values; clock requirements and the resolution of timeouts are parameters, 'returns within the timeout only if ownership obtained' is formalized for positive timeouts. |
| thread.timedmutex.class | threads-05 | 3/3 | full | Undefined behavior of relocking an owned timed_mutex is captured as an UbEvent. |
| thread.timedmutex.recursive | threads-05 | 4/4 | full | Content is the synopsis; recursion via the level count. |
| thread.sharedmutex.requirements | threads-05 | 0/0 | full | Heading only. |
| thread.sharedmutex.requirements.general | threads-05 | 23/23 | full | The maximum number of shared owners is implementation-defined (MutexImpl.maxShared, at least 10000). |
| thread.sharedmutex.class | threads-05 | 4/4 | full | Recursive ownership of a shared mutex is undefined behavior (UbEvent). |
| thread.sharedtimedmutex.requirements | threads-05 | 0/0 | full | Heading only. |
| thread.sharedtimedmutex.requirements.general | threads-05 | 15/15 | full | Same abstraction of time as for the timed mutex requirements. |
| thread.sharedtimedmutex.class | threads-05 | 3/3 | full | Synopsis facts only. |
| thread.lock | threads-05 | 0/0 | full | Heading; content is in the subclauses below. |
| thread.lock.general | threads-05 | 2/2 | full | Tag types modelled as an enumeration; the requirement that mutex types meet BasicLockable/Lockable is captured by Lockable/TimedLockable. |
| thread.lock.guard | threads-05 | 6/6 | full | The precondition of the adopting constructor is not mechanically checked (it is a property of the calling thread). |
| thread.lock.scoped | threads-05 | 6/6 | full | Locking several mutexes uses the sequential model of the generic lock algorithm; the variadic pack is a homogeneous list. |
| thread.lock.unique | threads-05 | 0/0 | full | Heading only. |
| thread.lock.unique.general | threads-05 | 2/2 | full | The member typedef and the private members are represented by the LockObj state. |
| thread.lock.unique.cons | threads-05 | 20/20 | full |  |
| thread.lock.unique.locking | threads-05 | 26/26 | full |  |
| thread.lock.unique.mod | threads-05 | 4/4 | full | swap is modelled as exchanging the LockObj states; the requirement that Mutex meets Swappable is outside the model. |
| thread.lock.unique.obs | threads-05 | 3/3 | full | Observers are projections. |
| thread.lock.shared | threads-05 | 0/0 | full | Heading only. |
| thread.lock.shared.general | threads-05 | 2/2 | full | Modelled over a SharedLockable. |
| thread.lock.shared.cons | threads-05 | 18/18 | full |  |
| thread.lock.shared.locking | threads-05 | 25/25 | full |  |
| thread.lock.shared.mod | threads-05 | 4/4 | full | Same as unique_lock. |
| thread.lock.shared.obs | threads-05 | 3/3 | full | Observers are projections. |
| thread.lock.algorithm | threads-05 | 5/5 | full | The algorithms are modelled on a homogeneous list of Lockable objects; the deadlock-avoidance argument (an order among the lock objects, no lock while holding a lower-ranked one) is expressed by NoBlockingWhileHolding over the call sequence, not over arbitrary interleavings. |
| thread.once | threads-05 | 0/0 | full | Heading only. |
| thread.once.onceflag | threads-05 | 3/3 | full | 'Construction is not synchronized' is captured by OnceFlag being a plain structure without atomic operations. |
| thread.once.callonce | threads-05 | 5/5 | full |  |
| thread.condition | threads-06 | 0/0 | full | Heading subclause without numbered paragraphs; its content ([thread.condition.general]/1-4) is formalized under that label. |
| thread.condition.general | threads-06 | 6/6 | full | No remaining gap: paragraph 5 is formalized in `Lifetime` (a condition variable object has a lifetime stage; using a destroyed object is undefined behaviour, constructor and destructor executions need not be synchronized with other member executions: `CvObject.executionBehavior`, `LifetimeRun.notified_waiter_finishes_after_destroy`), and the unspecified total order of paragraph 4 is derived from a concrete happens-before relation on a trace (`TraceHappensBefore`, `TraceLt`, `TotalOrderExtension`, `traceAsIfOrder`). |
| condition.variable.syn | threads-06 | 0/0 | full | Header synopsis (no numbered paragraphs): captured as the cv_status enumeration and the two classes' lock-state signatures. |
| thread.condition.nonmember | threads-06 | 5/5 | full | No remaining gap: the example usage of the last paragraph (condition satisfied under the lock, `notify_all_at_thread_exit` without unlocking in between, lock held until exit, spurious wakeups) is the checked transition system `ExitExample`/`NotifyExitStep`/`NotifyExitRun` of `NotifyAtExit`, with the predicate loop `waiter_pred_loop`. |
| thread.condition.condvar | threads-06 | 41/41 | full | No remaining gap: `CondVarNotes` formalizes the notes on spurious wakeups (`UnblockReason`, `spurious_wakeup_rewait_run`), on the unreliability of timeouts (`condvar_waitUntil_returns`, `condvar_waitFor_returns`, `TimePoint.reached`), on the predicate being evaluated more often than the loop suggests (`waitPred_rewaits` in `Lifetime`), the implementation freedom in `native_handle_type` (`CondVarNativeChoice`, `condvar_nativeHandle`), the exception guarantees (`waitPredExn`, `waitPredExn_threw`, `condvar_predOverloads_throwPred`) and proves the `terminate()` remarks from the model (`waitExit_terminatesIfPostconditionFails`). |
| thread.condition.condvarany | threads-06 | 0/0 | full | Class synopsis (no numbered paragraphs): captured by the ConditionVariableClass distinction and the generic CondVarAnySys state. |
| thread.condition.condvarany.general | threads-06 | 6/6 | full |  |
| thread.condvarany.wait | threads-06 | 19/19 | full |  |
| thread.condvarany.intwait | threads-06 | 13/13 | full |  |
| thread.sema | threads-06 | 0/0 | full | Heading subclause without numbered paragraphs; the 'lightweight primitive' paragraph is captured as SemaphoreUse and by the identity of acquire() with the wait/pred loop shape. |
| thread.sema.general | threads-06 | 2/2 | full |  |
| semaphore.syn | threads-06 | 0/0 | full | Header synopsis (no numbered paragraphs): captured as the CountingSemaphore structure parameterized by least_max_value and the binary_semaphore abbreviation. |
| thread.sema.cnt | threads-06 | 20/20 | full | The 'very low probability' spurious failure of try_acquire and the 'should ensure' recommendation are stated as SemaTryAcquireRecommendation (a property, not provable from the model); the timeouts of try_acquire_for/until are modelled by an oracle rather than by the clock. |
| thread.coord | threads-06 | 0/0 | full | Heading subclause without numbered paragraphs. |
| thread.coord.general | threads-06 | 1/1 | full |  |
| thread.latch | threads-06 | 0/0 | heading | Heading subclause without numbered paragraphs (see thread.latch.general). |
| thread.latch.general | threads-06 | 1/1 | full |  |
| latch.syn | threads-06 | 0/0 | full | Header synopsis (no numbered paragraphs). |
| thread.latch.class | threads-06 | 16/16 | full | The 'very low probability' of a false try_wait is captured only as an allowed outcome, not as a probability. |
| thread.barrier | threads-06 | 0/0 | heading | Heading subclause without numbered paragraphs (see thread.barrier.general). |
| thread.barrier.general | threads-06 | 1/1 | full |  |
| barrier.syn | threads-06 | 0/0 | full | Header synopsis (no numbered paragraphs). |
| thread.barrier.class | threads-06 | 29/29 | full | No remaining gap: `BarrierPhase` models the phase completion step with a beginning and an end (`PhaseStep.beginCompletion`, `PhaseStep.endCompletion`), the implementation-defined choice whether it runs when no thread calls `wait` (`BarrierImplDef`, `PhaseRun.noCompletionWithoutWait`, `PhaseRun.completionWithoutWait`), the undefined behaviour of members other than `wait` during the step (`BarrierMember.behavior`) and the sequencing of the end of the step before the returns it unblocks (`PhaseRun.returns_after_completion`). |
| futures | threads-07 | 0/0 | heading | Heading-only label (clause title, no numbered paragraphs); the content is covered by the subclauses. |
| futures.overview | threads-07 | 1/1 | full |  |
| future.syn | threads-07 | 2/2 | full | The synopsis is captured as the `futureSynopsis` data and the member lists of each class. |
| futures.errors | threads-07 | 4/4 | full | The `is_error_code_enum` specialization is the `IsErrorCodeEnum` instance; values of `future_errc` are mapped to `errc` conditions through `errcToErrorCode`. |
| futures.future.error | threads-07 | 3/3 | full |  |
| futures.state | threads-07 | 11/11 | full | The "associated thread" of a state created by `async` is modelled as a `ThreadId` stored in the shared state and the blocking of waiting agents as the `waiters` list; the release of a state and its destruction are relations over `FutureSys`, not a scheduler. Paragraphs 9-10 (synchronization) are captured by `SynchronizesWith` in Sync.lean. |
| futures.promise | threads-07 | 30/30 | full | The `allocator_arg_t` constructor is captured through the `Option Allocator` argument; copying or moving the value `r` is modelled by `SetArg` with an optional constructor exception rather than real C++ value semantics. |
| futures.unique.future | threads-07 | 27/27 | full | The timing of `wait_for`/`wait_until` is abstracted into `FutureSys.timedWaitStep`/`finishTimedWait` with a `WaitOutcome`; no clock model is given (the draft defers to [time]). |
| futures.shared.future | threads-07 | 29/29 | full | Same abstraction of timed waits as for `future`; `shared_future` copy and move are relations on `FutureSys` reference counts. |
| futures.async | threads-07 | 8/8 | full | The choice among several applicable launch policies is modelled by `AsyncChoice`; starting a new thread is abstracted into `canStartThread`, and the evaluation of the deferred function is stated via `futureWait_deferred`. The example (paragraph 8) is non-normative and not formalized. |
| futures.task | threads-07 | 0/0 | heading | Heading-only label (class template title, no numbered paragraphs); content is in futures.task.general/members/nonmembers. |
| futures.task.general | threads-07 | 2/2 | full |  |
| futures.task.members | threads-07 | 29/29 | full | The deduced type of the second deduction guide is captured by `CallableShape`/`deductionConstraint`; the `Allocator` requirements are a parameter (`Option Allocator`). |
| futures.task.nonmembers | threads-07 | 1/1 | full |  |
| saferecl | threads-08 | 0/0 | heading | Section heading only ([saferecl] has no \pnum); the umbrella module CppStd.Threads.Part08 ties the helper modules together into SafeReclamation. |
| saferecl.general | threads-08 | 1/1 | full | 'Most frequently used' is a usage remark, not a requirement: it is captured by the theorems showing the straightforward resolution of an access-deletion race by each technique (an access inside an open region of RCU protection happens before the scheduled deletion; an object protected by an ongoing hazard-pointer epoch is never reclaimed), not by any frequency statement. |
| saferecl.rcu | threads-08 | 0/0 | heading | Section heading only; no paragraphs. |
| saferecl.rcu.general | threads-08 | 6/6 | full | Paragraph 1: 'linked data structures that are frequently read, but seldom updated' is applicability advice with no content a definition or theorem could state beyond the model itself; what the paragraph states about RCU is formalized (a synchronization mechanism: the end of a region happens before the evaluations scheduled while it is open, established by the unlock synchronizing, not by sequencing; no mutual exclusion: a concrete execution satisfying RcuProtection has overlapping regions on one domain; actions such as deletion are scheduled at a later time: ScheduledLater). Paragraph 5 is stated for regions of the trace model with the protection guarantee as a hypothesis (RcuProtection) of the execution, not derived from an implementation of rcu_domain; the example execution RcuExample.rcuExecution satisfies it. |
| rcu.syn | threads-08 | 0/0 | full | No numbered paragraphs; the synopsis is data and each entity is specified in [saferecl.rcu.base] and [saferecl.rcu.domain]. |
| saferecl.rcu.base | threads-08 | 9/9 | full | Paragraph 6 (trivially copyable specializations when D is trivially copyable) is proved in the TriviallyCopyable model of Protectable.lean with leaf types classified by a parameter. Default-constructibility of D (paragraph 5) is a parameter of RcuDeleterTypeReqs owned by the library clauses. |
| saferecl.rcu.domain | threads-08 | 0/0 | heading | Section heading only; no paragraphs. |
| saferecl.rcu.domain.general | threads-08 | 2/2 | full | The example (std::scoped_lock) is not formalized. |
| saferecl.rcu.domain.members | threads-08 | 8/8 | full | 'Calls to lock/unlock do not introduce a data race' is a predicate on the execution (no lock/unlock call is in a data race), the deadlock notes are a behavior-class statement. |
| saferecl.rcu.domain.func | threads-08 | 10/10 | full | Whether operator new is invoked for the allocation (paragraph 8) is left open: the allocation is modelled only by its bad_alloc outcome. Cpp17MoveConstructible/Cpp17Destructible (paragraph 7) are parameters of RcuRetireReqs. |
| saferecl.hp | threads-08 | 0/0 | heading | Section heading only; no paragraphs. |
| saferecl.hp.general | threads-08 | 7/7 | full | Paragraph 7 (unspecified bound on possibly-reclaimable objects) is captured only as the behavior class 'unspecified' with an implementation-provided bound function; no bound is derived. The print_name/update_name example (paragraph 8) is stated for the protect loop and a conforming reclaimer. |
| hazard.pointer.syn | threads-08 | 0/0 | full | No numbered paragraphs; the synopsis is data and each entity is specified in [saferecl.hp.base] and [saferecl.hp.holder]. |
| saferecl.hp.base | threads-08 | 7/7 | full | Default-constructibility of D (paragraph 3) is a parameter of HpDeleterTypeReqs owned by the library clauses. 'May reclaim possibly-reclaimable objects' (paragraph 7) is the ConformingReclaimer obligation on the resulting reclamation record. |
| saferecl.hp.holder | threads-08 | 0/0 | full | Section heading only; the class synopsis is data (HazardPointerMembers). |
| saferecl.hp.holder.general | threads-08 | 1/1 | full |  |
| saferecl.hp.holder.ctor | threads-08 | 6/6 | full |  |
| saferecl.hp.holder.mem | threads-08 | 15/15 | full | Complexity 'constant' is a Complexity tag on reset_protection(ptr) (the no-argument overload performs the same single state update) and on swap; no cost model is defined. |
| saferecl.hp.holder.nonmem | threads-08 | 7/7 | full |  |
| exec | exec-01 | 0/0 | full | Clause heading only: the summary table is captured by execSummary. |
| exec.general | exec-01 | 9/9 | full |  |
| exec.queryable | exec-01 | 0/0 | heading | Section heading only. |
| exec.queryable.general | exec-01 | 6/6 | full |  |
| exec.queryable.concept | exec-01 | 2/2 | full |  |
| exec.async.ops | exec-01 | 14/14 | full |  |
| execution.syn | exec-01 | 4/4 | full |  |
| exec.queries | exec-01 | 0/0 | heading | Section heading only. |
| exec.queries.expos | exec-01 | 3/3 | full |  |
| exec.fwd.env | exec-01 | 2/2 | full |  |
| exec.get.allocator | exec-01 | 3/3 | full |  |
| exec.get.scheduler.allocator | exec-01 | 3/3 | full |  |
| exec.get.stop.token | exec-01 | 3/3 | full |  |
| exec.get.env | exec-01 | 3/3 | full |  |
| exec.get.domain | exec-01 | 3/3 | full |  |
| exec.get.scheduler | exec-01 | 3/3 | full |  |
| exec.get.start.scheduler | exec-01 | 4/4 | full |  |
| exec.get.delegation.scheduler | exec-01 | 3/3 | full |  |
| exec.get.fwd.progress | exec-01 | 3/3 | full |  |
| exec.get.compl.sched | exec-01 | 8/8 | full |  |
| exec.get.compl.domain | exec-01 | 4/4 | full |  |
| exec.get.await.adapt | exec-01 | 3/3 | full |  |
| exec.sched | exec-01 | 8/8 | full |  |
| exec.recv | exec-01 | 0/0 | heading | Section heading only. |
| exec.recv.concepts | exec-01 | 9/9 | full |  |
| exec.set.value | exec-01 | 1/1 | full |  |
| exec.set.error | exec-01 | 1/1 | full |  |
| exec.set.stopped | exec-01 | 1/1 | full |  |
| exec.opstate | exec-01 | 0/0 | heading | Section heading only. |
| exec.opstate.general | exec-01 | 3/3 | full |  |
| exec.opstate.start | exec-01 | 2/2 | full |  |
| exec.snd | exec-01 | 0/0 | heading | Section heading only. |
| exec.snd.general | exec-01 | 6/6 | full | The [exec.snd.general]/3 example (then(sndr, fn) domains) is not turned into a check. |
| exec.snd.expos | exec-01 | 59/61 | partial | [exec.snd.expos]/18 (note: product-type is pseudo-code) and /44 (whether basic-sender is an aggregate is unspecified) not formalized. |
| exec.snd.concepts | exec-02 | 9/9 | full | no coverage entry |
| exec.awaitable | exec-02 | 6/6 | full | Facts about `co_await` operands ([expr.await]) are parameters of AwaiterInfo rather than derived; the example in /2 is not checked. |
| exec.domain.indeterminate | exec-02 | 4/4 | full |  |
| exec.domain.default | exec-02 | 8/8 | full | Recursion of transform-recurse is bounded by an explicit fuel parameter instead of being unbounded; user-defined domains' transform_sender/apply_sender are parameters. |
| exec.snd.transform | exec-02 | 5/5 | full |  |
| exec.snd.apply | exec-02 | 4/4 | full |  |
| exec.getcomplsigs | exec-02 | 5/5 | full | The algorithm is bounded by fuel; dependent-sender detection is a parameter of TypeInfo. |
| exec.connect | exec-02 | 6/6 | full | The coroutine mechanics of operation-state-task ([expr.await]) are abstracted into a start/destroy flag model. |
| exec.factories | exec-02 | 0/0 | heading |  |
| exec.schedule | exec-02 | 3/3 | full |  |
| exec.just | exec-02 | 2/2 | full |  |
| exec.read.env | exec-02 | 5/5 | full | Well-formedness and type of `Q()(env)` are a parameter of readEnvCheckTypes. |
| exec.adapt | exec-02 | 0/0 | heading |  |
| exec.adapt.general | exec-02 | 4/4 | full | no coverage entry |
| exec.adapt.obj | exec-02 | 5/5 | full | Perfect forwarding call wrappers ([func.require]) are modelled by their target object, bound arguments and call pattern only. |
| exec.write.env | exec-02 | 5/5 | full |  |
| exec.unstoppable | exec-02 | 2/2 | full |  |
| exec.starts.on | exec-02 | 5/5 | full | The noexcept clause of the lambda is not modelled as a value; the /5 behaviour is a predicate on traces (agents of start and completions), not a derived property of the transform. |
| exec.continues.on | exec-02 | 12/12 | full | no coverage entry |
| exec.schedule.from | exec-02 | 1/1 | full |  |
| exec.on | exec-02 | 8/8 | full | The /7 and /8 behaviours are predicates on traces (agents, transfers, closure invocation) and do not check that the forwarded datums equal the child's. |
| exec.then | exec-02 | 6/6 | full |  |
| exec.let | exec-02 | 16/16 | full | no coverage entry |
| exec.bulk | exec-02 | 10/10 | full | The ordering/unsequenced relation among invocations granted by unsequenced_policy (interleaving within the calling thread) is modelled only as the absence of an ordering; /8 is a note. |
| exec.when.all | exec-02 | 19/19 | full | Atomic operations (exchange, compare_exchange_strong) are modelled by their sequential outcome; the stop callback type is not modelled beyond engagement. |
| exec.into.variant | exec-03 | 6/6 | full | /4 and /5 (the get-state/start lambdas) are captured at the completion level by intoVariantComplete and its lemmas; the noexcept clause of get-state is not modelled. |
| exec.stopped.opt | exec-03 | 4/4 | full | none |
| exec.stopped.err | exec-03 | 3/3 | full | none |
| exec.associate | exec-03 | 14/14 | full | /11 is stated as a Boolean combination (associateGetStateNoexcept); /13 is a statement about the try_associate call made at construction. |
| exec.stop.when | exec-03 | 2/2 | full | The stoppable-callback-for requirement is modelled by the invoke-at-most-once callback state (STokenCallback). |
| exec.spawn.future | exec-03 | 21/21 | full | /9 (atomicity) is captured by the deterministic step function SpawnFuturePhase.step; memory allocation/deallocation (destroy) is modelled as an action. |
| exec.consumers | exec-03 | 0/0 | heading | none |
| exec.sync.wait | exec-03 | 11/11 | full | /9 is captured at the level of the receiver's effect on the state (syncWaitRun); the connect/start sequence itself is not modelled as an operation state. |
| exec.sync.wait.var | exec-03 | 4/4 | full | none |
| exec.spawn | exec-03 | 11/11 | full | none |
| exec.cmplsig | exec-03 | 9/9 | full | /7 is a note. |
| exec.envs | exec-03 | 0/0 | heading | none |
| exec.prop | exec-03 | 4/4 | full | /2 (callable mandate) is a Boolean flag; /4 (not assignable) is stated on the type model (Ty.isAssignable). |
| exec.env | exec-03 | 9/9 | full | /4 (parenthesized initialization is unspecified) is not modelled. |
| exec.ctx | exec-03 | 0/0 | heading | none |
| exec.run.loop | exec-03 | 0/0 | heading | none |
| exec.run.loop.general | exec-03 | 4/4 | full | /3 (data races) and /4 (recommended practice) are non-normative. |
| exec.run.loop.types | exec-03 | 10/10 | full | /2, /8 and /9 (lifetime and receiver-of constraints) are documented only; completion scheduler equality (/5, /10) is by construction. |
| exec.run.loop.ctor | exec-03 | 2/2 | full | Move construction being deleted is documented only. |
| exec.run.loop.members | exec-03 | 10/10 | full | /1 (pop-front) is modelled with an explicit wouldBlock outcome; run() is fuel-bounded and the drain is proved in run_finish_drains. |
| exec.coro.util | exec-04 | 0/0 | full | Container subclause without numbered paragraphs; the exposition-only entities of its subclauses are formalized under their own labels. |
| exec.as.awaitable | exec-04 | 8/8 | full | The `co_await` expression itself ([expr.await]) is taken from CppStd.Exec.Part02's AwaiterInfo vocabulary rather than re-derived; `await_suspend` results are modeled as the three cases without evaluating coroutine frame details. |
| exec.with.awaitable.senders | exec-04 | 3/3 | full |  |
| exec.affine | exec-04 | 7/7 | full | The `if constexpr` branch on `child.affine()` is modeled by the `hasAffineMember` flag; type-level `constexpr` checking is not formalized. |
| exec.inline.scheduler | exec-04 | 4/4 | full |  |
| exec.task.scheduler | exec-04 | 15/15 | full | `SCHED(s)`'s identity as a scheduler type is modeled by a `kind` tag; `WRAP-RCVR` is formalized in Proxies.lean as WrappedReceiver. |
| exec.task | exec-04 | 0/0 | full | Container subclause without numbered paragraphs; see task.overview, task.class, task.members, task.state and task.promise. |
| task.overview | exec-04 | 1/1 | full |  |
| task.class | exec-04 | 4/4 | full | Well-formedness conditions are stated as boolean predicates; the ill-formedness of a program is not modeled as a judgement. |
| task.members | exec-04 | 7/7 | full | The allocator choice in connect's mandates is a parameter; which allocator expression is selected is not derived. |
| task.state | exec-04 | 7/7 | full | The SCHED cascade is modeled by an ordered list of optional candidates; validity of each expression is a parameter. |
| task.promise | exec-04 | 19/19 | full | `operator new`/`operator delete` are modeled by NewAlignment/unitsFor; actual allocation is not modeled. |
| exec.scope | exec-04 | 0/0 | full | Container subclause without numbered paragraphs. |
| exec.scope.concepts | exec-04 | 5/5 | full | Concept requirements are stated as structures/relations; `try_associate`'s result type `assoc-t` is opaque. |
| exec.counting.scopes | exec-04 | 0/0 | full | Container subclause without numbered paragraphs. |
| exec.counting.scopes.general | exec-04 | 5/5 | full | /2 is a recommendation; it is recorded in the docstring of CountingScope only. |
| exec.scope.simple.counting | exec-04 | 0/0 | full | Container subclause without numbered paragraphs. |
| exec.scope.simple.counting.general | exec-04 | 1/1 | full |  |
| exec.simple.counting.ctor | exec-04 | 2/2 | full |  |
| exec.simple.counting.mem | exec-04 | 9/9 | full |  |
| exec.simple.counting.token | exec-04 | 2/2 | full |  |
| exec.scope.counting | exec-04 | 8/8 | full |  |
| exec.par.scheduler | exec-04 | 13/13 | full | The `transform_sender` result is modeled by `parallelDomainOutcome` and the `chunkedExecute`/`unchunkedExecute` effect functions; for `bulk_unchunked` the proxy passed to the backend is the plain proxy and the per-item effects are given by `unchunkedExecute` rather than wired into a bulk proxy. `parallel-scheduler-domain` is not modeled as a C++ struct. |
| exec.parschedrepl | exec-04 | 0/0 | full | Container subclause without numbered paragraphs. |
| exec.parschedrepl.general | exec-04 | 1/1 | full |  |
| exec.parschedrepl.recvproxy | exec-04 | 5/5 | full | Type equality between `q(env)`'s type and `cv P` is an abstract Boolean `sameType` (no DecidableEq on QualType in Core); the recommended stable `inplace_stop_token` behaviour is a predicate not derived from the proxy's state. |
| exec.parschedrepl.query | exec-04 | 3/3 | full | Lifetimes are modeled by an `alive` list parameter; the shared-ownership guarantee is stated as the `lifetime` field rather than derived. |
| exec.parschedrepl.psb | exec-04 | 9/9 | full | The effects are stated as predicates (`ScheduleContract`, `ChunkedContract`, `UnchunkedContract`); the example trace is only shown to satisfy the range, before-completion and completion requirements, not the at-most-one/exactly-one covering counts. |
| implimits | limits-01 | 1/1 | full | The annex is informative and its single paragraph is a list, not a rule: the 44 quantities (with cross-references), the bracketed potential-minimum numbers and the statement that implementations can exhibit limitations (as an explicit ImplementationLimits parameter with Supports/Exceeds/MeetsPotentialMinimum/WithinLimits) are captured. Executable measures exist only for the quantities whose structure can be modelled (declarator nesting on QualType, parameter count, control-structure nesting, case labels excluding nested switches, parenthesized-expression nesting, conditional-inclusion nesting, characters in identifiers/logical source lines/concatenated string literals); the remaining quantities are measured only by generic counts (countOf) over lists of items, not over a full program model. |
| diff | compatibility-01 | 0/0 | full |  |
| diff.cpp26 | compatibility-01 | 0/0 | full |  |
| diff.cpp26.general | compatibility-01 | 1/1 | full |  |
| diff.cpp26.basic | compatibility-01 | 1/1 | full | The exception specification of the deallocation function is a Boolean parameter; the rules for exception specifications ([except.spec]) are outside this annex. |
| diff.cpp26.dcl | compatibility-01 | 2/2 | full | Designated initialization of base classes is resolved with a miniature overload-resolution model (viable/better candidates); the full lookup and ambiguity rules of [over.match] are outside this annex. Defaulted assignment restrictions are stated per candidate parameter kind only. |
| diff.cpp26.class | compatibility-01 | 1/1 | full |  |
| diff.cpp23 | compatibility-01 | 0/0 | full |  |
| diff.cpp23.general | compatibility-01 | 1/1 | full |  |
| diff.cpp23.lex | compatibility-01 | 2/2 | full |  |
| diff.cpp23.expr | compatibility-01 | 3/3 | full | Arithmetic conversions are modeled for operand kinds (enumeration, floating, integral, Boolean) rather than for every value-category and integer-rank combination; array comparison and delete of incomplete class types are modeled as status transitions. |
| diff.cpp23.dcl.dcl | compatibility-01 | 3/3 | full | Backing-array identity of initializer_list objects is modeled by an abstract layout with pointers; attribute tokenization covers the `:]` and `::` spellings of the example only. |
| diff.cpp23.temp | compatibility-01 | 2/2 | full | Fold-expansion of constraints is a parser over a small constraint grammar; overload-set deduction is modeled by its outcome (deduction failure) rather than by the full deduction algorithm. |
| diff.cpp23.cpp | compatibility-01 | 1/1 | full |  |
| diff.cpp23.library | compatibility-01 | 1/1 | full | Header names are data; the contents of the new headers are outside this annex. |
| diff.cpp23.mem | compatibility-01 | 1/1 | full |  |
| diff.cpp23.strings | compatibility-01 | 1/1 | full | The decimal formatting model reproduces the shortest round-trip, fixed and scientific forms of the example; the exact digit-generation algorithm of [string.conversions] is not proved. |
| diff.cpp23.io | compatibility-01 | 1/1 | full |  |
| diff.cpp23.depr | compatibility-01 | 6/6 | full | Removed library names are recorded as data with a present/absent status per revision; the removed components themselves are specified elsewhere and are not modeled. |
| diff.cpp20 | compatibility-01 | 0/0 | full |  |
| diff.cpp20.general | compatibility-01 | 1/1 | full |  |
| diff.cpp20.lex | compatibility-01 | 2/2 | full | Identifier normalization is modeled through a Unicode-data parameter; the Unicode database itself is not embedded. |
| diff.cpp20.expr | compatibility-01 | 2/2 | full |  |
| diff.cpp20.stmt | compatibility-01 | 1/1 | full |  |
| diff.cpp20.dcl | compatibility-01 | 1/1 | full |  |
| diff.cpp20.over | compatibility-01 | 1/1 | full | Class template argument deduction from inherited constructors is modeled with explicit deduction guides and a miniature overload-resolution model. |
| diff.cpp20.temp | compatibility-01 | 1/1 | full | Subsumption is modeled over a small atom/conjunction constraint grammar. |
| diff.cpp20.library | compatibility-01 | 1/1 | full | Header names are data; the contents of the new headers are outside this annex. |
| diff.cpp20.concepts | compatibility-01 | 1/1 | full | Equality and ordering concepts are modeled by their required expressions on a candidate type. |
| diff.cpp20.memory | compatibility-01 | 1/1 | full |  |
| diff.cpp20.utilities | compatibility-01 | 4/4 | full | Format-string checking, width/precision arguments and formatter specializations are modeled as status functions; the format grammar itself is outside this annex. |
| diff.cpp20.containers | compatibility-01 | 1/1 | full |  |
| diff.cpp20.strings | compatibility-01 | 1/1 | full |  |
| diff.cpp20.thread | compatibility-01 | 1/1 | full |  |
| diff.cpp17 | compatibility-01 | 0/0 | full |  |
| diff.cpp17.general | compatibility-01 | 1/1 | full |  |
| diff.cpp17.lex | compatibility-01 | 5/5 | full | Module line interpretation is decided by a token-level model; header-name tokenization after `import` and the `<=>`/UTF-8 literal entries are modeled as token lists and status transitions. |
| diff.cpp17.basic | compatibility-01 | 2/2 | full | Release sequences are modeled by an abstract synchronizes-with relation; the read-after-pseudo-destructor example is a status function. |
| diff.cpp17.expr | compatibility-01 | 1/1 | full |  |
| diff.cpp17.dcl.dcl | compatibility-01 | 4/4 | full | The aggregate definition is a predicate on a class description (bases, non-static data initializers, user-declared constructors); the examples are evaluated against it. |
| diff.cpp17.class | compatibility-01 | 3/3 | full | Copy elision is modeled by which constructor/destructor calls are elided; the full [class.copy.elision] rules are outside this annex. |
| diff.cpp17.over | compatibility-01 | 2/2 | full | Reversed equality candidates are evaluated with the miniature overload-resolution model. |
| diff.cpp17.temp | compatibility-01 | 1/1 | full |  |
| diff.cpp17.except | compatibility-01 | 1/1 | full |  |
| diff.cpp17.library | compatibility-01 | 2/2 | full | Vacuous header replacements and the removed vacuous headers are data with per-revision status. |
| diff.cpp17.containers | compatibility-01 | 1/1 | full |  |
| diff.cpp17.iterators | compatibility-01 | 1/1 | full |  |
| diff.cpp17.alg.reqs | compatibility-01 | 1/1 | full |  |
| diff.cpp17.input.output | compatibility-01 | 4/4 | full | Extractor/inserter overloads are modeled by their argument categories; the stream classes themselves are outside this annex. |
| diff.cpp17.depr | compatibility-01 | 7/7 | full | Removed library names and type traits are recorded as data with a present/absent status per revision; the removed components themselves are not modeled. |
| diff.cpp14 | compatibility-01 | 0/0 | full |  |
| diff.cpp14.general | compatibility-01 | 1/1 | full |  |
| diff.cpp14.lex | compatibility-01 | 2/2 | full | Trigraph translation is an implementation choice; pp-number tokenization is an executable lexer with the macro examples as checks. |
| diff.cpp14.expr | compatibility-01 | 2/2 | full | Over-aligned allocation is modeled by the allocation function selected; the `bool` increment entry is a status function. |
| diff.cpp14.dcl.dcl | compatibility-01 | 4/4 | full |  |
| diff.cpp14.class | compatibility-01 | 1/1 | full |  |
| diff.cpp14.temp | compatibility-01 | 1/1 | full |  |
| diff.cpp14.except | compatibility-01 | 1/1 | full |  |
| diff.cpp14.library | compatibility-01 | 2/2 | full | Header names and the reserved `std`-digit namespaces are data/predicates; the contents of the new headers are outside this annex. |
| diff.cpp14.utilities | compatibility-01 | 2/2 | full |  |
| diff.cpp14.containers | compatibility-01 | 1/1 | full |  |
| diff.cpp14.string | compatibility-01 | 1/1 | full |  |
| diff.cpp14.depr | compatibility-01 | 2/2 | full | Removed library names and old iostream members are recorded as data with a present/absent status per revision; the removed components themselves are not modeled. |
| diff.cpp11 | compatibility-01 | 0/0 | full |  |
| diff.cpp11.general | compatibility-01 | 1/1 | full |  |
| diff.cpp11.lex | compatibility-01 | 1/1 | full | Digit separators are modeled by the executable pp-number lexer with the macro example as a check. |
| diff.cpp11.basic | compatibility-01 | 1/1 | full |  |
| diff.cpp11.expr | compatibility-01 | 1/1 | full |  |
| diff.cpp11.dcl.dcl | compatibility-01 | 2/2 | full |  |
| diff.cpp11.library | compatibility-01 | 1/1 | full | Header names are data; the contents of the new header are outside this annex. |
| diff.cpp11.input.output | compatibility-01 | 1/1 | full |  |
| diff.cpp03 | compatibility-02 | 0/0 | full | Container subclause without its own paragraphs; the list of its entries and the by-chapter partition are given. |
| diff.cpp03.general | compatibility-02 | 1/1 | full | The entry structure (label, affected, effect) and the by-chapter listing of [diff.cpp03] are formalized; the common-paragraph prose itself has no further normative content. |
| diff.cpp03.lex | compatibility-02 | 4/4 | full | The integer-literal typing model uses the shared CppStd.Lex.LitIntWidths; the per-literal suffix table is the one in CppStd.Lex.Integer rather than restated here. |
| diff.cpp03.expr | compatibility-02 | 5/5 | full | The &&-as-ptr-operator entry is modeled on the shared grammar machinery with a two-token `new`-expression parser; full parsing of new-expressions is out of scope. |
| diff.cpp03.dcl.dcl | compatibility-02 | 3/3 | full | Narrowing is decided on Fundamental types with the exactness of floating values abstracted into a parameter, as the draft leaves the exact-representability predicate to [dcl.init.list]. |
| diff.cpp03.class | compatibility-02 | 2/2 | full |  |
| diff.cpp03.temp | compatibility-02 | 3/3 | full | The >-> retokenization is a scanner over token strings from the shared token vocabulary; angle-bracket token formation is modeled on the example only. |
| diff.cpp03.library | compatibility-02 | 5/5 | full | The Index of Library Names is represented by a sample with the no-conflict constraint as a field, not by the full index. |
| diff.cpp03.language.support | compatibility-02 | 1/1 | full |  |
| diff.cpp03.diagnostics | compatibility-02 | 1/1 | full |  |
| diff.cpp03.utilities | compatibility-02 | 1/1 | full |  |
| diff.cpp03.containers | compatibility-02 | 6/6 | full |  |
| diff.cpp03.algorithms | compatibility-02 | 1/1 | full | The valid-but-unspecified result state is modeled for `std::remove` only, the function the draft discusses. |
| diff.cpp03.strings | compatibility-02 | 2/2 | full | The invalidation rules are abstracted into three implementation properties; the full [string.require] iterator-invalidation table belongs to the strings unit. |
| diff.cpp03.locale | compatibility-02 | 1/1 | full | The num_get recognition of hexadecimal floating-point is modeled by an acceptor for the [lex.fcon] hex-float shape, not by the full num_get grammar. |
| diff.cpp03.numerics | compatibility-02 | 1/1 | full |  |
| diff.cpp03.input.output | compatibility-02 | 3/3 | full |  |
| diff.iso | compatibility-02 | 0/0 | full | Container subclause; the by-chapter listing and the difficulty/prevalence shape of its entries are given. |
| diff.iso.general | compatibility-02 | 1/1 | full |  |
| diff.lex | compatibility-02 | 4/4 | full |  |
| diff.basic | compatibility-02 | 6/6 | full | Compatible types are modeled on a small shape type (integer vs enumeration) covering the draft's example; the full C notion of composite types is out of scope. |
| diff.expr | compatibility-02 | 8/8 | full | The usual arithmetic conversions of enumerations are modeled by the promoted type (int vs unsigned) and the draft's static_assert example, not by the full conversion tables of [expr.arith.conv]. |
| diff.stat | compatibility-02 | 2/2 | full | Jumps across an entire block not entered are not modeled separately; the statement index model treats only the forward-jump case within one block. |
| diff.dcl | compatibility-02 | 14/14 | full | Designated initializers are modeled at the level of designator kinds and order; the grammar of designators itself is not modeled. |
| diff.class | compatibility-02 | 5/5 | full |  |
| diff.cpp | compatibility-02 | 1/1 | full |  |
| diff.library | compatibility-02 | 0/0 | full | Container subclause; its entries are the per-subclause paragraphs below, each tagged with its kind of change. |
| diff.library.general | compatibility-02 | 1/1 | full |  |
| diff.mods.to.headers | compatibility-02 | 3/3 | full |  |
| diff.mods.to.definitions | compatibility-02 | 0/0 | full | Container subclause; its content is the four subsubclauses that follow. |
| diff.char16 | compatibility-02 | 1/1 | full |  |
| diff.wchar.t | compatibility-02 | 1/1 | full |  |
| diff.header.iso646.h | compatibility-02 | 1/1 | full |  |
| diff.null | compatibility-02 | 1/1 | full |  |
| diff.mods.to.declarations | compatibility-02 | 3/3 | full | The overload matching for the string search functions is a simplified argument-type match (exact or const-qualified) rather than full overload resolution. |
| diff.mods.to.behavior | compatibility-02 | 0/0 | full | Container subclause; its content is in the two subsubclauses that follow. |
| diff.mods.to.behavior.general | compatibility-02 | 2/2 | full |  |
| diff.offsetof | compatibility-02 | 1/1 | full |  |
| diff.malloc | compatibility-02 | 1/1 | full | The single total order of [new.delete.dataraces] is modeled as the per-unit alternation it implies on the sequence of allocation and deallocation events; happens-before itself is not re-derived. |
| depr | future-01 | 0/0 | full | Annex heading only (no numbered paragraphs). The shared framework is formalized once: a deprecated feature is normative for the current revision, is a candidate for a diagnostic (warning) only when marked with the deprecated attribute, and never makes a program ill-formed by itself. |
| depr.general | future-01 | 2/2 | full | /2's statement that the rest of the annex states when a feature is deprecated is realized by the per-subclause DeprecatedFeature instances; the attribute grammar itself is owned by [dcl.attr.deprecated]. |
| depr.oct | future-01 | 1/1 | full | The conformance clause is a conformance obligation; `Lex.IntegerLiteral.isDeprecated` (owned by [lex.icon]) supplies the spelling classification. |
| depr.local | future-01 | 1/1 | full | Whether an entity is 'usable in' a TU (exposure through a header vs a non-inline function body) is captured by the Declaration.isExposure predicate on an abstract declaration shape; name lookup and the module unit grammar are not modeled. |
| depr.capture.this | future-01 | 1/1 | full | The lambda grammar and capture resolution are owned by [expr.prim.lambda]; only the capture-default/`this`-capture classification is modeled. |
| depr.volatile.type | future-01 | 4/4 | full | Expression well-formedness (lvalue-to-rvalue conversion etc.) is assumed; the deprecation predicates classify abstract expression shapes (increment/decrement operand types, assignment operand cv-qualifiers, parameter/return types of function types, structured-binding cv-qualifiers). |
| depr.ellipsis.comma | future-01 | 0/0 | full | No \pnum in this subclause (itemdecl + itemdescr only); its content (the deprecated `...` without a preceding comma) is fully captured by the predicate checked against the grammar production rule_declarations_57. |
| depr.impldec | future-01 | 1/1 | full | The notions of 'user-declared' and 'implicitly declared' special members are inputs to ClassCopySpec; the special member rules of [class.copy.ctor]/[class.copy.assign] are owned by other units. |
| depr.static.constexpr | future-01 | 1/1 | full | The notion of a redundant declaration ('no token besides `;`' and 'no initializer') is captured structurally; the note recommending the C++17 form is non-normative and not modelled. |
| depr.lit | future-01 | 1/1 | full | The grammar of literal-operator-id is restated as an abstract classification; the actual grammar production belongs to [over.literal]. |
| depr.template.template | future-01 | 1/1 | full | Name lookup into dependent bases is not modeled; the deprecated shape is recognized from the grammar's nested-name-specifier alternative rule_expressions_4 (index 6) with the `template` keyword not followed by an argument list. |
| depr.numeric.limits.has.denorm | future-01 | 4/4 | full | The C++03 semantics of the denorm styles (denorm_indeterminate etc.) are taken as an abstract enumeration; the IEEE float formats that would instantiate has_denorm are parameters. |
| depr.c.macros | future-01 | 3/3 | full | The 'same as the C standard' clause is a parameter (cfloatAgreesWithC) since ISO C is not derived from the draft. |
| depr.cerrno | future-01 | 4/4 | full | Whether an implementation defines the POSIX names is a parameter (ErrcMacroAgreement); the equality between macro value and errc value is captured for the listed names. |
| depr.meta.types | future-01 | 17/17 | full | The trivial/standard-layout POD conditions are given as structure fields of an abstract ClassInfo/TypeDesc (the definitions of trivially copyable, standard-layout class and cv-unqualified types are owned by [basic.types], [class.prop]); alignment of object types is an abstract Layout. The /17 note recommending aligned_storage is non-normative. |
| depr.relops | future-01 | 10/10 | full | Operators are modeled as Boolean functions satisfying the Cpp17 requirements as abstract predicates (IsEquivalence, IsStrictWeakOrder); overload resolution and the four operator functions' template signatures are data (RelOpsFunction). |
| depr.tuple | future-01 | 6/6 | full | The well-formedness of `TS::value` as an unevaluated operand is an input (TupleSizeFacts) rather than computed; the TransformationTrait requirements are realized as the TraitValue result. |
| depr.variant | future-01 | 3/3 | full | `VS::value` of the cv-unqualified `T` is an input; the specialization results are constructed from it. |
| depr.vector.bool.swap | future-01 | 2/2 | full | `vector<bool, Allocator>::reference` and the proxy object mechanics are owned by [vector.bool]; the swap is modeled on an abstract bit-store with the three-statement effect proved equivalent. |
| depr.iterator | future-01 | 4/4 | full | Dependent-base name lookup is captured only as the LookupContext-dependent visibility predicate; the example's iterator class is represented by its five aliases. |
| depr.move.iter.elem | future-01 | 2/2 | full |  |
| depr.locale.category | future-01 | 3/3 | full | The locale facet tables ([locale.category.facets], [locale.spec]) are extended as lists of Codecvt specializations; the codecvt member functions themselves (do_in/do_out, state) are not modeled beyond the UTF-16/32 to UTF-8 code-unit conversions, which are proved lossless round trips for all characters. |
| depr.format | future-01 | 0/0 | full | Heading only (no numbered paragraphs). |
| depr.format.syn | future-01 | 1/1 | full |  |
| depr.format.arg | future-01 | 1/1 | full | `std::visit` on a single-alternative variant is modeled as function application; the general visit machinery is owned by [variant.visit]. |
| depr.ctime | future-01 | 2/2 | full | [res.on.data.races] itself is owned by [res.on.data.races]; the exception is captured by the avoidsDataRaces predicate naming the two functions. |
| depr.filesystems | future-01 | 0/0 | full | Heading only (no numbered paragraphs). |
| depr.fs.path.factory | future-01 | 6/6 | full | The `Source` requirements of [fs.path.req] are assumed (encoded flag); how Unicode encoding conversions are performed is unspecified, hence a parameter (PathConversion). The /6 example's platform outcomes are proved as the three cases of u8path. |
| depr.fs.path.obs | future-01 | 3/3 | full | `native_encoded_string()` and `generic_native_encoded_string()` are exposition-only functions of [fs.path.generic]; their definitions are not modeled. |
| depr.atomics | future-01 | 0/0 | full | Heading only (no numbered paragraphs). |
| depr.atomics.general | future-01 | 1/1 | full |  |
| depr.atomics.volatile | future-01 | 1/1 | full | The semantics of each member on a volatile atomic object are those of [atomics.types.generic]; only the overload set and the is_always_lock_free independence are captured. |
| depr.atomics.nonmembers | future-01 | 1/1 | full | The actual relaxed store is an abstract value update (atomic_store_explicit). |
| depr.atomics.types.operations | future-01 | 1/1 | full | The macro's expansion (a token sequence suitable for constant initialization) is modeled by the AtomicVarInit record with the three normative properties; the concrete token sequence is unspecified. |
| depr.atomics.order | future-01 | 2/2 | full |  |
| depr.istream.extractors | future-01 | 9/9 | full | Sentry construction, `use_facet<ctype<charT>>` and the formatted-input machinery are abstracted (isSpace predicate, no exceptions); the stored value conversion to signed/unsigned char is not modeled beyond storing the extracted char. |
| depr.ostream.inserters | future-01 | 5/5 | full | The `operator<<` for `const char*` ([ostream.inserters.character]) is an abstract string append; `static_cast<char>` is modeled as the value modulo 2^8 and `reinterpret_cast` as the identity on char values. |
| uaxid | uax31-01 | 0/0 | heading | Annex heading only; no numbered paragraphs. |
| uaxid.general | uax31-01 | 1/1 | full |  |
| uaxid.def | uax31-01 | 0/0 | heading | Section heading only (R1 Default identifiers); its content is [uaxid.def.general] and [uaxid.def.stable]. |
| uaxid.def.general | uax31-01 | 2/2 | full | The Unicode property assignments (XID_Start, XID_Continue, ID_Compat_Math_Start/Continue) are parameters; the coincidence of the UAX 31 profile with the [lex.name] grammar is proved under the explicit Unicode facts in UnicodeFacts rather than from the Unicode Character Database. |
| uaxid.def.stable | uax31-01 | 2/2 | full | The guarantee that XID_Start/XID_Continue are stable is itself Unicode data (hypothesis of XidStability), not derived. |
| uaxid.immutable | uax31-01 | 2/2 | full | 'Fixing the set of code points allowed in identifiers' is formalized as fixing the four lexical classes (IdentifierClassesFixed); fixing the allowed code-point set alone is shown (movedStartVersions) not to fix the set of identifiers. |
| uaxid.pattern | uax31-01 | 2/2 | full | Pattern_Syntax is a parameter; the concrete non-conformance of C++ syntax characters with the default Pattern_Syntax set is not computed (only the hypothesis-form lemma is given). Ignorable format controls (UAX31-R3a-2) are not modelled; C++'s syntax character set is the operator/punctuator spelling characters only. |
| uaxid.eqn | uax31-01 | 2/2 | full | Normalization Form C itself is a parameter (owned by UAX 15); only idempotence and nfc [] = [] are assumed. |
| uaxid.eqci | uax31-01 | 1/1 | full | Case folding is a parameter; that 'A' folds with 'a' and that the ASCII letters are in NFC are hypotheses of the example theorem. |
| uaxid.filter | uax31-01 | 2/2 | full |  |
| uaxid.filterci | uax31-01 | 1/1 | full |  |
| uaxid.hashtag | uax31-01 | 1/1 | full | hashtagProfile omits the Extended_Pictographic and Emoji_Component properties of UAX31-R8-1; the absence of '#' from C++ identifiers is proved under the Unicode fact that U+0023 has none of the four identifier properties. |
| ub | ub-01 | 0/0 | full | The annex heading itself ([ub]) has no paragraphs; its entries are distributed over the subclause entries below. Every \ubdescription (84) is represented by a CppStd.Ub.Part01.UBEntry whose circumstance is a predicate over the shared model, and each entry's code example is shown to satisfy the predicate. |
| ub.general | ub-01 | 1/1 | full | /1 is captured by coreChapters, ubPhrases, ExplicitlyCalledOut, HasExample and Documented: the list of phrases and chapters is data, the 'title, cross-reference, summary, examples' structure of an entry is the UBEntry structure. That the examples are not exhaustive is prose without normative content. |
| ub.basic | ub-01 | 46/46 | full | Each entry's circumstance is a predicate over the Common/Model object, lifetime, pointer and execution model and is instantiated with the draft's example (basicEntries, 23 entries, basicEntries_documented). Notions owned by other subclauses (implicit-lifetime types, type-accessibility, allocation functions, std::exit) are modelled locally with minimal definitions citing the owning subclause; the examples are evaluated on the model, not on parsed C++. |
| ub.expr | ub-01 | 75/75 | full | 37 entries (exprEntries). Arithmetic/representability uses Implementation.representable of CppStd.Core with the impl32 implementation; floating-point, enumeration ranges, class hierarchies, member pointers and allocation results are modelled locally in Common/Model/Expr. Overload resolution, conversion sequence ranking and the exact value computations of the examples are abstracted to predicates instantiated with the example's input values. |
| ub.stmt | ub-01 | 6/6 | full | 3 entries (stmtEntries): flow-off-end, coroutine flow-off with return_void viability, and recursive initialization modelled with InitState. |
| ub.dcl | ub-01 | 18/18 | full | 9 entries (dclEntries): const/volatile access, reference binding (CallCompatible, TypeAccessible), uninitialized references (RefInitState), coroutine resume/destroy on non-suspended coroutines (CoroutineState of Model), [[assume]] and [[noreturn]]. |
| ub.class | ub-01 | 20/20 | full | 10 entries (classEntries) over the Phase model of construction/destruction and the example hierarchy hierV (V virtual base of A and B, D : A, B). |
| ub.temp | ub-01 | 2/2 | full | 1 entry: infinite recursion of instantiation is the existence of an infinite dependency chain (infiniteRecursion), shown for X<T> requiring X<T*>. |
| ub.except | ub-01 | 2/2 | full | 1 entry: reference to members in the handler of a function-try-block of a constructor/destructor; the handler's phase is derived from the Phase model. |
| ifndr | ifndr-01 | 0/0 | heading | Annex preamble (title only, no numbered paragraphs); the entries are formalized under their subclause labels. |
| ifndr.general | ifndr-01 | 2/2 | full |  |
| ifndr.lex | ifndr-01 | 2/2 | full |  |
| ifndr.basic | ifndr-01 | 18/18 | full |  |
| ifndr.expr | ifndr-01 | 4/4 | full |  |
| ifndr.stmt | ifndr-01 | 2/2 | full |  |
| ifndr.dcl | ifndr-01 | 22/22 | full |  |
| ifndr.module | ifndr-01 | 10/10 | full |  |
| ifndr.class | ifndr-01 | 4/4 | full |  |
| ifndr.over | ifndr-01 | 2/2 | full |  |
| ifndr.temp | ifndr-01 | 44/44 | full | Entries are modeled on abstract program/declaration models (reachability, instantiation kinds, overload resolution ranks); the semantic notions 'functionally equivalent', 'valid specialization', 'depends on a template parameter' are parameters of the models rather than decided from syntax trees. |
| ifndr.except | ifndr-01 | 2/2 | full |  |
| ifndr.cpp | ifndr-01 | 6/6 | full | Tokens are modeled as strings; 'identifier' is checked over ASCII letters, digits and underscore plus the keyword table, not full [lex.name]. |
