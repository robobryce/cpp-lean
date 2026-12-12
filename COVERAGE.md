# Coverage

Self-reported by each unit's author; see `coverage/*.json`.

- Units integrated: 81/146
- Subclauses: 1477 full, 129 partial, 1897 none (of 3503)
- Numbered paragraphs captured: 8600/8779
- Units not integrated: lex-01, basic-05, expressions-04, expressions-05, statements-01, declarations-01, declarations-02, declarations-03, classes-01, classes-02, classes-03, overloading-01, templates-02, templates-05, exceptions-01, preprocessor-01, lib-intro-02, support-01, support-02, support-03, memory-03, meta-03, meta-04, containers-02, containers-03, containers-05, containers-06, containers-09, containers-10, containers-12, iterators-02, algorithms-03, algorithms-04, algorithms-05, algorithms-06, strings-01, strings-03, text-01, text-03, text-04, numerics-03, numerics-06, numerics-08, numerics-09, time-01, time-02, time-03, time-04, time-05, iostreams-02, iostreams-03, iostreams-04, iostreams-05, iostreams-06, iostreams-09, iostreams-11, threads-02, threads-03, threads-04, threads-05, exec-03, compatibility-01, compatibility-02, future-01, ub-01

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
| basic.lookup.argdep | basic-02 | 5/6 | partial | /2 is a note on parsing (name followed by `<` treated as a template-name) and is not formalized. Otherwise: the application condition (/1), associated entities (/3), associated namespaces (/4), the three-translation-unit module example (/5) and the note (/6) are captured; type template arguments and template template arguments of the arguments are parameters of `AdlContext`. |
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
| basic.align | basic-03 | 8/9 | partial | /7 is a note pointing to the library runtime pointer alignment function and dcl.align; not restated. |
| basic.life | basic-03 | 11/12 | partial | /1 (the 'happens before' terminology) is only reflected by the totally ordered Moment model, not by a happens-before relation. |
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
| basic.types.general | basic-04 | 8/10 | partial | /1 and /6 are notes (trivially copyable types need not have unique value representations; size constancy restated) with no separate normative content; the remaining 8 paragraphs are formalized. |
| basic.types.trivial | basic-04 | 4/4 | full |  |
| basic.fundamental | basic-04 | 18/19 | partial | /18 is a recommendation about what implementations should not represent as std::meta::info reflections; captured only as RecommendedReflectionRepr. /4 padding-bit requirements (unspecified value, no traps) and the reference to ISO C 5.3.5.3.2 are not formalized beyond the width table. |
| basic.extended.fp | basic-04 | 6/7 | partial | /6 is a note explaining p and the ISO/IEC 60559 naming, captured by table_storage_partition and isoName; /7 is a recommendation, captured by RecommendedExtFPNames. Literal suffix support ([lex.fcon]) and macro definition ([cpp.predefined]) are parameters. |
| basic.compound | basic-04 | 9/9 | full | Objects, evaluations, storage durations, happens-before, reinterpret_cast and subobject structure are parameters (ClassFacts, PointerModel, PointerLifetime); pointer arithmetic itself ([expr.add]) is not modelled. |
| basic.type.qualifier | basic-04 | 6/6 | full | /4 is a note referring to [dcl.fct] and [over.match.funcs]; function type cv-qualifiers are only named (functionTypeCv). |
| conv.rank | basic-04 | 4/4 | full | Sets of values of floating-point types and their ordering are parameters (FloatValueSets, FloatOrder); the usual arithmetic conversions themselves belong to [expr.arith.conv]. |
| expr | expressions-01 | 4/4 | full | Paragraphs 1-4 are covered by the Expr/Operator model, overloading note, built-in operator selection and the arithmetic-expression UB predicate; the ISO/IEC 60559 note is only summarised. |
| expr.pre | expressions-01 | 2/2 | full | The precedence table is represented as an ordered list of levels with a derived `bindsTighter` relation; the grammar itself lives in [expr.compound] (unit expressions-02). |
| expr.prop | expressions-01 | 0/0 | none | Section heading only: its content is the nested [basic.lval] subclause, which is recorded separately. |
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
| expr.prim | expressions-02 | 0/0 | none | Section heading only: no numbered paragraphs of its own; its content is the subclauses below. Shared vocabulary for the unit (reference/pointer builders, ExprInfo, type adjustment, decltype rules, scopes) lives in CppStd/U/Expressions02/Basic.lean. |
| expr.prim.grammar | expressions-02 | 0/0 | full | The grammar block is the primary-expression rule (rule_expressions_0); its alternatives are covered by the PrimaryExpr AST with a CoversRule proof. Terminals and nonterminals owned by other units (literal, this, lambda-expression, requires-expression, ...) are opaque symbols. |
| expr.prim.literal | expressions-02 | 1/1 | full |  |
| expr.prim.this | expressions-02 | 6/6 | full |  |
| expr.prim.paren | expressions-02 | 1/1 | full |  |
| expr.prim.id | expressions-02 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| expr.prim.id.general | expressions-02 | 6/6 | full |  |
| expr.prim.id.unqual | expressions-02 | 14/15 | partial | Paragraph 10 is an example block illustrating decltype and lambda parameter deduction; its checks are expressed only through decltypeOf/lambdaParameterType on small synthetic inputs, not as a full transcription, so it is not counted as formalized. |
| expr.prim.id.qual | expressions-02 | 8/9 | partial | Paragraph 8 is an example block (decltype((x)) in lambdas); not separately transcribed, so not counted. |
| expr.prim.pack.index | expressions-02 | 4/4 | full |  |
| expr.prim.id.dtor | expressions-02 | 3/3 | full |  |
| expr.prim.lambda | expressions-02 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| expr.prim.lambda.general | expressions-02 | 6/6 | full |  |
| expr.prim.lambda.closure | expressions-02 | 19/19 | full |  |
| expr.prim.lambda.capture | expressions-02 | 18/18 | full |  |
| expr.prim.fold | expressions-02 | 4/4 | full |  |
| expr.prim.req | expressions-02 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| expr.prim.req.general | expressions-02 | 4/5 | partial | Paragraph 3 is an example block (concepts and requires-clauses); not separately transcribed. Substitution of template arguments and semantic-constraint checking are parameters (RequirementOutcome per requirement); evaluation order (lexical, short-circuit) and the resulting value are computed. |
| expr.prim.req.simple | expressions-02 | 2/2 | full |  |
| expr.prim.req.type | expressions-02 | 2/2 | full |  |
| expr.prim.req.compound | expressions-02 | 2/2 | full | Substitution validity, the noexcept constant-expression value, potentially-throwing status and constraint satisfaction are Boolean parameters; the order of checks and the overall result are computed. |
| expr.prim.req.nested | expressions-02 | 1/1 | full |  |
| expr.prim.splice | expressions-02 | 4/4 | full |  |
| expr.compound | expressions-02 | 0/0 | full | Section heading only: no numbered paragraphs in range; the subclause list of [expr.compound] and the coverage of every [expr.prim] grammar rule are recorded in Compound.lean. |
| expr.post | expressions-03 | 0/0 | none | Section heading only ([expr.post] has no numbered paragraphs); the postfix-expression grammar is formalized under expr.post.general. |
| expr.post.general | expressions-03 | 1/1 | full | The grammar of postfix-expression (12 alternatives) and expression-list is checked against CppStd.Grammar.rules; the nonterminals defined by the following subclauses are formalized in their own modules. |
| expr.sub | expressions-03 | 3/3 | full | The comma operator sequencing of E1[E2] and the built-in subscript rules (/2, /3) are captured; the overloaded-operator rewriting of /1 and the dynamic-type rule for polymorphic class operands (/2) are parameters of the environment rather than computed. |
| expr.call | expressions-03 | 14/15 | partial | /3 is a note (no function is implicitly declared by a call when name lookup finds nothing); it has no rule to state beyond name lookup, which is a parameter. Overload resolution (/1), the implicit object argument and the [dcl.init.ref] reference binding rules (/9, /13) enter as environment facts rather than being computed from declarations. |
| expr.type.conv | expressions-03 | 1/1 | full | The placeholder-for-a-deduced-class-type replacement of /1 is modelled by a deduceAuto function for the example only; overload resolution in the example is modelled by a selection function on value categories. |
| expr.ref | expressions-03 | 8/10 | partial | /3 (the note on the dot syntax being rewritten to arrow for overloaded operator->) and the paragraph on the built-in -> on pointer-to-member / the pseudo-destructor spelling are not modelled: overloaded operator->, pack-index-expressions and pseudo-destructors are parameters. Member lookup (/6), ambiguity (/7), the direct-base-class splice designation (/8) and the ambiguous-base ill-formedness/undefined behavior (/9, /10) are captured. |
| expr.post.incr | expressions-03 | 1/1 | full | The deprecation of volatile-qualified operands ([depr.volatile.type]) is not separately formalized. |
| expr.dynamic.cast | expressions-03 | 9/10 | partial | The note in /1 about the '>' token and the note after the example (casts during construction/destruction, [class.cdtor]) are not modelled; the runtime check (/9) is computed over a class graph with subobject paths, and /8 (lifetime undefined behavior) is stated as a DynOutcome alternative rather than derived from an object model. |
| expr.typeid | expressions-03 | 8/9 | partial | /6 (static type, no lvalue-to-rvalue/array-to-pointer/function-to-pointer conversions, temporary materialization) is captured by representedType; /8 (std::type_info not predefined) is captured by the typeInfoDeclared parameter. The notes about destruction at end of program (/1) and [class.cdtor] (/10, unnumbered note) are not modelled. |
| expr.static.cast | expressions-03 | 11/12 | partial | /5 (implicit conversion sequences, viable functions, aggregate first element) is an environment predicate hasImplicitConv covering class-to-class and floating/integral conversions only; the bit-field case of /3 and the array-of-unknown-bound note of /5 are not modelled. |
| expr.reinterpret.cast | expressions-03 | 10/11 | partial | The implementation-defined mapping of pointer to integer (/3) and integer to pointer (/4), alignment, and the round-trip guarantees of /6 and /9 are not derived from a memory model; /10 (glvalue cast to reference) is captured as a kind only. |
| expr.const.cast | expressions-03 | 7/8 | partial | CastsAwayConstness (/6) is defined in Common.lean and /7 is captured by constCastPointerOk; /8 (note on pointers to functions and member functions) is captured by the data-pointer restriction. Whether a write is undefined (/5 note) depends on the const-ness of the original object, which is a parameter. |
| dcl.fct.def | declarations-04 | 0/0 | full | Section heading with the function-definition grammar but no numbered paragraphs; the grammar (function-definition, function-body, deleted-function-body) and its soundness/completeness with respect to Derives/DerivesSeq live in CppStd.U.Declarations04.FunctionDef.General; defaulted-function-body tokens in CppStd.U.Declarations04.FunctionDef.Default. |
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
| namespace.udir | declarations-04 | 7/8 | partial | Paragraph 8 (order of namespaces and relationships implied by using-directives do not affect overload resolution) is only illustrated by #guard checks; no general theorem about resolveOverloaded is proved. |
| namespace.udecl | declarations-04 | 15/17 | partial | The notes of paragraphs 4 (a using-declarator does not suppress implicit special member declarations) and 16 (cannot resolve inherited member ambiguities) are only partly captured (predicates not derived from a class model); paragraph 12 hiding is computed on a declaration list rather than a class hierarchy. |
| dcl.asm | declarations-04 | 1/1 | full |  |
| dcl.link | declarations-04 | 9/10 | partial | Paragraph 9 (indirection through a pointer to C function refers to a C function) is only stated as indirectionKeepsLinkage, a definitional identity, since function types do not carry language linkage in CppStd.CppType. |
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
| class.compare | classes-04 | 0/0 | full |  |
| class.compare.default | classes-04 | 5/5 | full | Overload resolution, expression validity/typing and access checking are parameters (Semantics) owned by [over.match]/[expr]/[class.access]; /1 'name lookups and access checks ... from a context equivalent to its function-body' is captured only as the ResolutionContext passed to those parameters. /4 note on the implicit exception specification is not modelled. /5 models bit-fields and anonymous-union members only through hasVariantMembers. |
| class.eq | classes-04 | 4/4 | full | Placeholder return type deduction is a local model of [dcl.type.auto.deduct] restricted to a prvalue operand; side effects of element comparisons are modelled only by evaluation order/count (evalEq). |
| class.spaceship | classes-04 | 6/6 | full | static_cast convertibility and comparison category recognition are Semantics parameters; the /1 note (ill-formed when usable candidates do not meet the requirements of the defined expression) is non-normative and not modelled. |
| class.compare.secondary | classes-04 | 4/4 | full | The form of the rewritten expression is taken from [over.match.oper] via Candidate.rewritten; the second overload resolution is modelled with the 'usable' notion of [class.compare.default]/3 (built-in validity when the <=> result is not of class type). |
| over.match.best | overloading-02 | 0/0 | none | Heading only; no paragraphs. |
| over.match.best.general | overloading-02 | 4/4 | full | The final note only cross-references [over.match.viable] (outside this unit). |
| over.best.ics | overloading-02 | 0/0 | none | Heading only; no paragraphs. |
| over.best.ics.general | overloading-02 | 12/13 | partial | Paragraph 2 (sequences are concerned only with the type, cv-qualification and value category of the argument) is captured structurally by Operand/ICS rather than as a theorem about all other definitions. |
| over.ics.scs | overloading-02 | 3/3 | full |  |
| over.ics.user | overloading-02 | 4/4 | full |  |
| over.ics.ellipsis | overloading-02 | 1/1 | full |  |
| over.ics.ref | overloading-02 | 4/4 | full |  |
| over.ics.list | overloading-02 | 11/11 | full |  |
| over.ics.rank | overloading-02 | 4/4 | full | The hierarchy rules are stated over the abstract ClassHierarchy/Facts parameters (derivation and base-class subobject orderings are facts supplied by the class model, not computed here); the examples of the subclause are checked with #guard on a concrete instance. |
| over.over | overloading-02 | 8/8 | full | The example is checked on representative cases (function pointer, variadic, member pointer, template specializations) rather than line by line. |
| over.oper | overloading-02 | 0/0 | none | Heading only; no paragraphs. |
| over.oper.general | overloading-02 | 10/11 | partial | The operator grammar production is represented only through the Operator enumeration and its spellings (the grammar itself belongs to the generated [expr.post] grammar); the note paragraphs are informational. |
| over.unary | overloading-02 | 2/2 | full |  |
| over.binary | overloading-02 | 0/0 | none | Heading only; no paragraphs. |
| over.binary.general | overloading-02 | 2/2 | full |  |
| over.assign | overloading-02 | 3/3 | full |  |
| over.call | overloading-02 | 1/1 | full |  |
| over.sub | overloading-02 | 2/2 | full |  |
| over.ref | overloading-02 | 1/1 | full |  |
| over.inc | overloading-02 | 0/0 | none | Heading only; no paragraphs. |
| over.inc.general | overloading-02 | 2/2 | full |  |
| over.inc.default | overloading-02 | 4/5 | partial | Paragraph 1 (return type deduced from `return r;` when the declared return type contains a placeholder type) is not modelled (placeholder-type deduction belongs to [dcl.fct.def.default]/[expr]), and the ill-formed example is not captured. |
| over.built | overloading-02 | 25/25 | full | Each candidate form is generated as a list of BuiltInOp candidates for the given types; the exposition-only return type of operator->* and the semantics of the built-in operators are specified in [expr] and are not modelled. |
| over.literal | overloading-02 | 8/8 | full | The list of reserved literal suffix identifiers is the abstract set of identifiers starting with an uppercase letter or containing `__` ([usrlit.suffix]); the example and note are informational. |
| temp | templates-01 | 0/0 | none | introductory heading only |
| temp.pre | templates-01 | 9/10 | partial | linkage rules are modeled on a declared `linkage` field rather than derived from storage-class and scope; reachability is not modeled |
| temp.param | templates-01 | 21/21 | full | structural types are characterized through an abstract `ClassEnv`; the declared type of a constant parameter is an index into a type table rather than a `QualType` (Core's types carry no DecidableEq) |
| temp.names | templates-01 | 13/15 | partial | lookup and the `template` disambiguator are modeled by a name environment function; equivalent-name rules are deferred to [temp.type] |
| temp.arg | templates-01 | 0/0 | none | heading only; grammar recorded here |
| temp.arg.general | templates-01 | 9/11 | partial | deduction of template arguments ([temp.deduct]) and argument-equivalence are out of range |
| temp.arg.type | templates-01 | 2/2 | full |  |
| temp.arg.nontype | templates-01 | 7/10 | partial | converted-constant-expression checking and the rules on subobjects, temporaries and class-type arguments are summarized by the `ConstantArgCheck` booleans |
| temp.arg.template | templates-01 | 5/5 | full | matching of template template parameters is a structural approximation of the partial-ordering rules |
| temp.constr | templates-01 | 0/0 | none | heading only |
| temp.constr.general | templates-01 | 1/1 | full |  |
| temp.constr.constr | templates-01 | 0/0 | none | heading only |
| temp.constr.constr.general | templates-01 | 2/2 | full | satisfaction uses a fuel-based well-founded recursion with an evaluation oracle (`SatEnv.atomic`) |
| temp.constr.op | templates-01 | 5/5 | full | short-circuiting is visible in the definition of `satisfiedF` |
| temp.constr.atomic | templates-01 | 3/3 | full | substitution into the expression is delegated to the oracle |
| temp.constr.concept | templates-01 | 4/4 | full |  |
| temp.constr.fold | templates-01 | 5/5 | full |  |
| temp.constr.decl | templates-01 | 4/4 | full | equivalence of expressions from distinct declarations is approximated by normal-form equality |
| temp.constr.normal | templates-01 | 2/2 | full | normalization is fuel-bounded; the invalid-type IFNDR cases are represented as `none` results |
| temp.constr.order | templates-01 | 6/6 | full |  |
| temp.res | templates-03 | 0/0 | none | Introductory text only; no paragraphs. |
| temp.res.general | templates-03 | 7/7 | full | Lookup is modeled over an abstract Scope/Entity model; the eight IFNDR cases are stated as a predicate on lookup facts, not derived from a full program model. |
| temp.local | templates-03 | 7/7 | full | Injected-class-name and hiding rules are executable over an abstract declaration list; the example is checked on a hand-built Scope, not parsed source. |
| temp.dep | templates-03 | 0/0 | none | Introductory text only; no paragraphs. |
| temp.dep.general | templates-03 | 3/3 | full | Dependence of a name is computed from facts supplied by a Ctx record (lookup results: whether an id-expression names a member of the current instantiation, a dependent base, a template parameter, etc.); the lookup itself is not derived from a declaration table, and the fuel-based recursion is given as equations, not proved complete. Notes/examples are checks over those facts. |
| temp.dep.type | templates-03 | 11/11 | full | Dependence of a name is computed from facts supplied by a Ctx record (lookup results: whether an id-expression names a member of the current instantiation, a dependent base, a template parameter, etc.); the lookup itself is not derived from a declaration table, and the fuel-based recursion is given as equations, not proved complete. Notes/examples are checks over those facts. |
| temp.dep.expr | templates-03 | 9/9 | full | The bullet list is captured by the exprTypeDependent predicate (in Dependence) and this file's equational theorems and example checks; subexpression facts such as 'declared with a dependent type' are Ctx fields rather than computed from declarations. |
| temp.dep.constexpr | templates-03 | 8/8 | full | Captured by exprValueDependent (in Dependence) with equational theorems and example checks; constant template parameter identification and 'address refers to a templated object' are Ctx facts. |
| temp.dep.splice | templates-03 | 3/3 | full | Splice dependence is executable over the abstract expression syntax; the example's class-template arity check is a simple numeric predicate. |
| temp.dep.namespace | templates-03 | 2/2 | full | Namespace alias dependence is a predicate over an alias table; resolution of Alias::T at instantiation is not modeled. |
| temp.dep.temp | templates-03 | 5/5 | full | Dependent template arguments are equations over argDependent; the reference/pointer 'designates a member' condition is a Ctx fact. |
| temp.dep.res | templates-03 | 0/0 | none | Introductory text only; no paragraphs. |
| temp.point | templates-03 | 8/8 | full | Points of instantiation are an ordered numeric model (boundary, phase); the IFNDR rule is a predicate over an abstract meaning function. |
| temp.dep.candidate | templates-03 | 5/5 | full | Candidate sets are modeled as records with viability and rank; visibility in module units is a boolean per declaration rather than derived from module import structure. |
| temp.spec | templates-04 | 0/0 | none | Section heading only: no numbered paragraphs of its own; its content is the four subclauses below. |
| temp.spec.general | templates-04 | 8/8 | full |  |
| temp.inst | templates-04 | 18/19 | partial | /17 is a note that only points to [temp.point] for the definition of the point of instantiation; it has no content to state. Semantic facts owned by other subclauses (whether a context requires a complete type, overload resolution outcomes, constant evaluation, constraint satisfaction) enter as explicit Boolean/function parameters rather than being computed from a C++ AST. |
| temp.explicit | templates-04 | 13/13 | full | The implementation-dependent class data mentioned in the note of /9 is not modeled. Correspondence of an explicit instantiation's declaration to the template (/6) is modeled for the declared type only; [class.dtor] destructor selection (/11) is a parameter. |
| temp.expl.spec | templates-04 | 18/19 | partial | /8 (the 'placement of explicit specialization declarations' paragraph and its limerick) states no rule of its own, only that the rules 'above and below' depend on relative positioning; those rules are formalized under /4-/7 and [temp.spec.general]/5, so /8 has no separate declaration. The scopes in which a primary template may be defined (/3) are a parameter owned by [dcl.meaning]/[class.mem]/[temp.mem]. |
| cpp.pragma.op | preprocessor-02 | 2/2 | full | Preprocessing tokens and translation phase 3 are not yet available from their owning units, so a local executable model (PPTok, phase3) is used: it does not produce header-name, import-keyword, module-keyword or export-keyword tokens and does not replace universal-character-names. Destringization of a raw-string operand follows the letter of the paragraph (the only characters changed are \" and \\); for plain string literals it is proven equal to escape replacement on the s-char-sequence. The removal of the four tokens is modelled as one left-to-right pass over a pp-token sequence (removePragmaOperators); the ill-formed consequence for an operand whose destringized characters end in an incomplete preprocessing token is read from [lex.phases]/3. Macro replacement in the example ([cpp.replace]) is modelled only by a local stringizing function (stringizeTokens), which is owned by preprocessor-01; the full macro expansion machinery is not modelled. |
| library | lib-intro-01 | 0/0 | none |  |
| library.general | lib-intro-01 | 18/18 | full | The per-category paragraphs (/5-/18) are captured by a provision summary plus the concrete components named in each paragraph; the prose motivation in them is not otherwise formalized. |
| library.c | lib-intro-01 | 3/3 | full |  |
| description | lib-intro-01 | 0/0 | none |  |
| description.general | lib-intro-01 | 1/1 | full |  |
| structure | lib-intro-01 | 0/0 | none |  |
| structure.elements | lib-intro-01 | 1/1 | full |  |
| structure.summary | lib-intro-01 | 2/2 | full |  |
| structure.requirements | lib-intro-01 | 9/9 | full | The tables of expression requirements are modelled generically (ExpressionRequirement, ValidExpressions), not row by row. |
| structure.specifications | lib-intro-01 | 8/8 | full | Recommended-practice and example paragraphs within /3-/6 are not formalized. |
| structure.see.also | lib-intro-01 | 1/1 | full |  |
| conventions | lib-intro-01 | 0/0 | none |  |
| conventions.general | lib-intro-01 | 1/1 | full |  |
| expos.only.entity | lib-intro-01 | 3/3 | full |  |
| type.descriptions | lib-intro-01 | 0/0 | none |  |
| type.descriptions.general | lib-intro-01 | 2/2 | full |  |
| enumerated.types | lib-intro-01 | 3/3 | full |  |
| bitmask.types | lib-intro-01 | 4/4 | full |  |
| character.seq | lib-intro-01 | 0/0 | none |  |
| character.seq.general | lib-intro-01 | 1/1 | full | Locale-dependent behaviour is modelled by predicates, not by the C locale machinery. |
| byte.strings | lib-intro-01 | 4/4 | full |  |
| multibyte.strings | lib-intro-01 | 3/3 | full | The decoder is an abstract interface; concrete encodings (UTF-8 etc.) are outside this subclause. |
| customization.point.object | lib-intro-01 | 5/5 | full |  |
| alg.func.obj | lib-intro-01 | 2/2 | full |  |
| functions.within.classes | lib-intro-01 | 1/1 | full |  |
| objects.within.classes | lib-intro-01 | 3/3 | full |  |
| freestanding.item | lib-intro-01 | 7/7 | full |  |
| requirements | lib-intro-01 | 0/0 | none |  |
| requirements.general | lib-intro-01 | 3/3 | full |  |
| organization | lib-intro-01 | 0/0 | none |  |
| organization.general | lib-intro-01 | 1/1 | full |  |
| contents | lib-intro-01 | 3/3 | full |  |
| headers | lib-intro-01 | 11/11 | full | Table [c.annex.k.names] membership and suffix rules are verified; the [macro.names] restriction is only referenced through CppStd.Lex.isReservedAnyUse. |
| std.modules | lib-intro-01 | 6/6 | full |  |
| compliance | lib-intro-01 | 5/5 | full |  |
| using | lib-intro-01 | 0/0 | none |  |
| using.overview | lib-intro-01 | 1/1 | full |  |
| using.headers | lib-intro-01 | 3/3 | full |  |
| using.linkage | lib-intro-01 | 4/4 | full |  |
| concepts | concepts-01 | 0/0 | full | Clause heading only. The listed declarations are shared infrastructure: `Lang` holds oracles for facts owned by other clauses (convertibility, common_reference_t/common_type_t, is_constructible, overload resolution for operators, swap and invoke); they are parameters, not derived from a core-language model. |
| concepts.general | concepts-01 | 1/2 | partial | /1 (purpose of the Clause: compile-time validation of template arguments and dispatch on type properties) is introductory prose with no content to state; /2 (summary table) is data. |
| concepts.equality | concepts-01 | 8/8 | full | Expressions are modeled abstractly (operand tree plus an input/output relation), not as C++ expressions with real evaluation; /6's 'unspecified extent of validation' is an implementation parameter. |
| concepts.syn | concepts-01 | 0/0 | full |  |
| concepts.lang | concepts-01 | 0/0 | none | Heading only. |
| concepts.lang.general | concepts-01 | 0/1 | partial | /1 is a one-sentence description of the subclause; only reflected by the `ConceptGroup` classification of synopsis entries, not counted as formalized. |
| concept.same | concepts-01 | 1/1 | full |  |
| concept.derived | concepts-01 | 1/1 | full | The note's characterization is proved relative to `DerivedFacts`, an assumed interface to [class.derived]/[conv.ptr], not derived from a class model. |
| concept.convertible | concepts-01 | 2/2 | full | The function `f`/`test` of /1 is modeled as two evaluations on abstract values; implicit vs explicit conversion validity are `Lang` oracles. |
| concept.commonref | concepts-01 | 2/3 | partial | /3 (note: users can customize common_reference_t via basic_common_reference) not formalized; common_reference_t itself is an oracle ([meta.trans.other]). |
| concept.common | concepts-01 | 2/3 | partial | /3 (note: users can customize common_type_t via common_type specializations) not formalized; common_type_t itself is an oracle. |
| concepts.arithmetic | concepts-01 | 2/2 | full |  |
| concept.assignable | concepts-01 | 1/2 | partial | /2 (note: assignment need not be a total function; consequences for self-move-assignment) not formalized beyond the domain mechanism of `Evaluation`. |
| concept.swappable | concepts-01 | 5/5 | full | Overload resolution for bullet 2.1 is the oracle `Lang.adlSwap`; `ranges::swap_ranges` semantics ([alg.swap]) are not modeled, only its selection and noexcept; the /5 example is checked on a hand-written toy program, not on parsed C++. |
| concept.destructible | concepts-01 | 2/2 | full |  |
| concept.constructible | concepts-01 | 1/1 | full |  |
| concept.default.init | concepts-01 | 1/1 | full | Well-formedness of `T t;` and `T{}` are oracles. |
| concept.moveconstructible | concepts-01 | 1/1 | full |  |
| concept.copyconstructible | concepts-01 | 1/1 | full |  |
| concepts.compare | concepts-01 | 0/0 | none | Heading only. |
| concepts.compare.general | concepts-01 | 1/2 | partial | /1 is a one-sentence description of the subclause, not formalized; /2 (CONVERT_TO_LVALUE) is. |
| concept.booleantestable | concepts-01 | 8/8 | full | Name lookup results and per-parameter facts (conversion sequence exists, deduction succeeds) are inputs of the model rather than computed; the /6 note is proved only for non-template candidates; /8 is checked for bool and pointer-like values, not for true_type or bitset<N>::reference. |
| concept.comparisoncommontype | concepts-01 | 1/1 | full |  |
| concept.equalitycomparable | concepts-01 | 4/4 | full | `t2`/`u2` (distinct equal objects) are identified with `t`/`u` at the level of abstract values. |
| concept.totallyordered | concepts-01 | 2/2 | full | The semantic requirements of partially-ordered-with live in [cmp.concept] (outside this unit); only its syntactic definition is included. Operators are total functions on the domain values. |
| concepts.object | concepts-01 | 3/3 | full | /2-/3 are notes; they are illustrated by checks on the toy program only. |
| concepts.callable | concepts-01 | 0/0 | none | Heading only. |
| concepts.callable.general | concepts-01 | 0/1 | partial | /1 is a one-sentence description of the subclause; only reflected by `ConceptGroup`, not counted as formalized. |
| concept.invocable | concepts-01 | 2/2 | full | `invoke` validity is the oracle `Lang.invokeResult` ([func.require]). |
| concept.regularinvocable | concepts-01 | 3/3 | full |  |
| concept.predicate | concepts-01 | 0/0 | full |  |
| concept.relation | concepts-01 | 0/0 | full |  |
| concept.equiv | concepts-01 | 1/1 | full | 'Imposes an equivalence relation on its arguments' is read as: on the disjoint union of the value sets of T and U. |
| concept.strictweakorder | concepts-01 | 3/3 | full | Same reading of 'its arguments' as for [concept.equiv]; the /3 note is fully proved (quotient construction). |
| diagnostics | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| diagnostics.general | diagnostics-01 | 1/2 | partial | Paragraph 1 is an introductory description of the clause with no formal content; the summary table of paragraph 2 is transcribed. |
| std.exceptions | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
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
| assertions | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| assertions.general | diagnostics-01 | 1/1 | full |  |
| cassert.syn | diagnostics-01 | 0/0 | full |  |
| assertions.assert | diagnostics-01 | 5/5 | full | Whether __VA_ARGS__ is a well-formed assignment-expression is an input (it belongs to [expr]); the diagnostic format is an implementation parameter. |
| errno | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| errno.general | diagnostics-01 | 1/1 | full | The remaining contents of POSIX <errno.h> are delegated to POSIX (parameter PosixErrno). |
| cerrno.syn | diagnostics-01 | 1/1 | full | The meaning of each macro is defined by POSIX and is a parameter. |
| syserr | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| syserr.general | diagnostics-01 | 1/2 | partial | Paragraph 1 is an introductory description. The recommended practice (leave error states of other libraries unchanged) attached to paragraph 2 is not formalized: other libraries' error states are not modeled. |
| system.error.syn | diagnostics-01 | 2/2 | full |  |
| syserr.errcat | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| syserr.errcat.overview | diagnostics-01 | 1/1 | full |  |
| syserr.errcat.virtuals | diagnostics-01 | 5/5 | full | The encodings of name() (ordinary literal encoding) and message() (multibyte, execution character set) are not modeled: strings are character sequences. |
| syserr.errcat.nonvirtuals | diagnostics-01 | 2/2 | full |  |
| syserr.errcat.derived | diagnostics-01 | 4/4 | full | The requirements are the fields of ErrorCategory; 'corresponds to ev' and 'is considered equivalent' are left to the program-defined class, as in the draft. |
| syserr.errcat.objects | diagnostics-01 | 4/4 | full |  |
| syserr.errcode | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| syserr.errcode.overview | diagnostics-01 | 1/1 | full |  |
| syserr.errcode.constructors | diagnostics-01 | 4/4 | full |  |
| syserr.errcode.modifiers | diagnostics-01 | 5/5 | full |  |
| syserr.errcode.observers | diagnostics-01 | 5/5 | full |  |
| syserr.errcode.nonmembers | diagnostics-01 | 2/2 | full | operator<< is modeled as the characters inserted with default stream formatting state; stream width/flags/failure states ([ostream.formatted]) and charT other than char are not modeled. |
| syserr.fmt | diagnostics-01 | 6/6 | full | Transcoding, escaping ([format.string.escaped]) and estimated width are parameters (Unicode / implementation-defined / other subclauses). No general parse/unparse round-trip theorem is proved (checked on examples only). |
| syserr.errcondition | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| syserr.errcondition.overview | diagnostics-01 | 1/1 | full |  |
| syserr.errcondition.constructors | diagnostics-01 | 4/4 | full |  |
| syserr.errcondition.modifiers | diagnostics-01 | 5/5 | full |  |
| syserr.errcondition.observers | diagnostics-01 | 4/4 | full |  |
| syserr.errcondition.nonmembers | diagnostics-01 | 1/1 | full |  |
| syserr.compare | diagnostics-01 | 5/5 | full |  |
| syserr.hash | diagnostics-01 | 1/1 | full |  |
| syserr.syserr | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| syserr.syserr.overview | diagnostics-01 | 1/2 | partial | Paragraph 2 is a note (encouragement to throw bad_alloc for out-of-memory), non-normative and not formalized. |
| syserr.syserr.members | diagnostics-01 | 8/8 | full | 'Incorporating the arguments supplied in the constructor' (paragraph 8) is captured only as NTBS-ness plus the find postconditions. |
| stacktrace | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| stacktrace.general | diagnostics-01 | 2/3 | partial | Paragraph 1 is an introductory description. 'Approximate representation' (paragraph 3) has no formal criterion in the draft; only the exact-representation ideal is defined. |
| stacktrace.syn | diagnostics-01 | 0/0 | full | The typedef-names stacktrace and pmr::stacktrace are instances of BasicStacktrace at particular allocator types and have no separate declaration. |
| stacktrace.entry | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| stacktrace.entry.overview | diagnostics-01 | 1/1 | full | 'models regular' is inherent in the value model (copies are equal) and not stated as a separate concept definition. |
| stacktrace.entry.cons | diagnostics-01 | 1/1 | full |  |
| stacktrace.entry.obs | diagnostics-01 | 3/3 | full |  |
| stacktrace.entry.query | diagnostics-01 | 6/7 | partial | Paragraph 1 is a note; it is reflected only in QueryResult having bad_alloc as the sole failure. The content of description() is unspecified and is an implementation parameter. |
| stacktrace.entry.cmp | diagnostics-01 | 1/1 | full |  |
| stacktrace.basic | diagnostics-01 | 0/0 | none | Container heading only; its content is in the subclauses below. |
| stacktrace.basic.overview | diagnostics-01 | 0/1 | partial | Paragraph 1 (satisfies the reversible, allocator-aware and sequence container requirements, with exceptions) is not formalized: the container requirement tables live in [container.requirements] and are not available to this unit. Only the synopsis (abstract state, exception specifications) and the fact that comparison differs from container comparison are modeled. |
| stacktrace.basic.cons | diagnostics-01 | 10/10 | full | Allocator selection for the copy/move operations follows [container.alloc.reqmts] and is a parameter of copyWith. |
| stacktrace.basic.obs | diagnostics-01 | 13/14 | partial | Paragraph 1 (const_iterator models random_access_iterator and meets Cpp17RandomAccessIterator) is not formalized: iterators are modeled as positions, and the iterator concepts of [iterator.requirements] are not available to this unit. |
| stacktrace.basic.cmp | diagnostics-01 | 2/2 | full |  |
| stacktrace.basic.mod | diagnostics-01 | 1/1 | full |  |
| stacktrace.basic.nonmem | diagnostics-01 | 5/6 | partial | Paragraph 3 (recommended practice: the description should include source_file() and source_line()) is not formalized; the description text is an unspecified implementation parameter. Stream state is not modeled. |
| stacktrace.format | diagnostics-01 | 4/4 | full |  |
| stacktrace.basic.hash | diagnostics-01 | 1/1 | full |  |
| debugging | diagnostics-02 | 0/0 | none |  |
| debugging.general | diagnostics-02 | 0/1 | none | Paragraph 1 only describes the scope of the subclause (functionality to introspect and interact with program execution) and has no normative content to state; the note is non-normative. |
| debugging.syn | diagnostics-02 | 0/0 | full |  |
| debugging.utility | diagnostics-02 | 5/5 | full | Semantics of breakpoint (/1) and the default is_debugger_present (/4) are implementation-defined and appear as Implementation parameters; the intent described in the notes is only illustrated by Sample.impl. 'Valid as a redeclaration of the header declaration' ([dcl.fct.def.replace]) is a Boolean input, not derived. |
| mem | memory-01 | 0/0 | none |  |
| mem.general | memory-01 | 2/2 | full |  |
| memory | memory-01 | 0/0 | none |  |
| memory.general | memory-01 | 1/1 | full |  |
| memory.syn | memory-01 | 3/3 | full | Synopsis declarations are recorded as data (section, namespace, name, kind, template-ness, freestanding status, exposition-only) rather than with full C++ parameter/return types; the signatures of entities in this unit appear in their specifications. |
| pointer.traits | memory-01 | 0/0 | none |  |
| pointer.traits.general | memory-01 | 1/1 | full |  |
| pointer.traits.types | memory-01 | 6/6 | full | Validity of qualified-ids ([temp.deduct]) is a parameter (TypeEnv); only type template arguments are modelled for the SomePointer<T, Args> form, as the draft requires. |
| pointer.traits.functions | memory-01 | 4/4 | full |  |
| pointer.traits.optmem | memory-01 | 3/3 | full |  |
| pointer.conversion | memory-01 | 3/3 | full |  |
| ptr.align | memory-01 | 12/13 | partial | Paragraph 9 (note on assume_aligned enabling optimizations without verification) is non-normative and has no declaration. The "similar types" relation of [conv.qual] is a parameter. |
| obj.lifetime | memory-01 | 10/10 | full | The object model is abstract (objects as address/type/value records); bit_cast value determination and reachability ([basic.compound]) are parameters; cv-overloads are specified once. |
| allocator.tag | memory-01 | 1/1 | full |  |
| allocator.uses | memory-01 | 0/0 | none |  |
| allocator.uses.trait | memory-01 | 1/1 | full | Cpp17BinaryTypeTrait requirements ([meta.rqmts]) are not restated; is_convertible_v is a parameter. |
| allocator.uses.construction | memory-01 | 24/24 | full | Value categories/perfect forwarding and noexcept are abstracted (arguments are opaque values classified by an oracle); is_constructible_v and uses_allocator_v are parameters; tuples of references are modelled as argument lists. |
| allocator.traits | memory-01 | 0/0 | none |  |
| allocator.traits.general | memory-01 | 1/1 | full |  |
| allocator.traits.types | memory-01 | 11/11 | full | make_unsigned_t is modelled only for integer fundamental types (not enumerations); propagate_*/is_always_equal are symbolic true_type/false_type/named types. |
| allocator.traits.members | memory-01 | 9/9 | full | constexpr-ness is not modelled; "well-formed expression" tests are Option-valued members. |
| allocator.traits.other | memory-01 | 1/1 | full |  |
| default.allocator | memory-01 | 0/0 | none |  |
| default.allocator.general | memory-01 | 1/2 | partial | Paragraph 1 (all specializations meet the allocator completeness requirements of [allocator.requirements.completeness]) is not formalized: those requirements are defined outside this unit. Constructors/assignment of the synopsis are stateless and only listed (DefaultAllocatorMember). |
| allocator.members | memory-01 | 12/12 | full | Paragraph 1: freedom from data races is recorded only as the set of member functions it applies to (no thread model); the single-total-order rule is formalized as storageHistoryOk. ::operator new/delete are modelled as call counters. |
| allocator.globals | memory-01 | 1/1 | full |  |
| specialized.addressof | memory-01 | 2/2 | full | "Constant subexpression" is modelled on a minimal expression type. |
| c.malloc | memory-01 | 9/9 | full | ISO C semantics are a parameter (CLibrary), with the C++ additions as constraints; "suitable created object" is captured only as objects created in the returned region at the returned address. |
| ptrtag | memory-01 | 0/0 | none |  |
| ptrtag.bits | memory-01 | 7/7 | full | Pointers are modelled as addresses; invalid-pointer operations are an abstract parameter. |
| ptrtag.pair | memory-01 | 0/0 | none |  |
| ptrtag.pair.general | memory-01 | 5/5 | full | The `copyable` concept is a Boolean parameter in the layout requirement. |
| ptrtag.pair.cons | memory-01 | 5/5 | full |  |
| ptrtag.pair.overalign | memory-01 | 4/4 | full |  |
| ptrtag.pair.tagops | memory-01 | 3/3 | full | reinterpret_cast/static_cast between pointer/tag types of different specializations are identities on the address/underlying-value model. |
| ptrtag.pair.accessors | memory-01 | 2/2 | full |  |
| ptrtag.pair.swap | memory-01 | 1/1 | full |  |
| ptrtag.pair.comp | memory-01 | 4/4 | full | The recommended practice for <=> (compare bit representations) is checked on examples of the typical implementation rather than proved in general; the comparison category type is Lean Ordering. |
| ptrtag.pair.get | memory-01 | 2/2 | full |  |
| smartptr | memory-01 | 0/0 | none |  |
| unique.ptr | memory-02 | 0/0 | full | No numbered paragraphs; the label only groups its subclauses. |
| unique.ptr.general | memory-02 | 4/5 | partial | /5 is a note listing typical uses of unique_ptr (non-normative); no declaration. |
| unique.ptr.dltr | memory-02 | 0/0 | full | No numbered paragraphs; content is in the nested subclauses. |
| unique.ptr.dltr.general | memory-02 | 2/2 | full |  |
| unique.ptr.dltr.dflt | memory-02 | 4/4 | full |  |
| unique.ptr.dltr.dflt1 | memory-02 | 5/5 | full |  |
| unique.ptr.single | memory-02 | 0/0 | full | No numbered paragraphs; content is in the nested subclauses. |
| unique.ptr.single.general | memory-02 | 4/5 | partial | /5 is an example about allocator_traits<X> pointer types ([allocator.requirements.general]), which the model cannot express; no declaration. The NullablePointer and Destructible requirements of /3, /4 are recorded as obligations on the ReqEnv parameter rather than defined, since the tables belong to [nullablepointer.requirements] and [utility.arg.requirements]. |
| unique.ptr.single.ctor | memory-02 | 22/22 | full | Type-system facts (is_constructible, convertibility, template argument deduction failure of /13, /16) are parameters of TypeEnv; the /14 example is checked only at the level of overload selection for the deleter parameter. |
| unique.ptr.single.dtor | memory-02 | 2/2 | full |  |
| unique.ptr.single.asgn | memory-02 | 13/13 | full |  |
| unique.ptr.single.observers | memory-02 | 9/10 | partial | /7 is a note (operator-> typically requires complete T); no declaration. noexcept(noexcept(*declval<pointer>())) of operator* is a TypeEnv parameter. |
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
| mem.composite.types | memory-04 | 0/0 | none | Heading only: no paragraphs, tables or code in this subclause itself. |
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
| mem.poly.allocator.mem | memory-05 | 18/20 | partial | The ill-formedness remarks for T being an array of unbounded bound and the notes on over-aligned types are not restated as static constraints; new_object's construction of class types with base classes / non-default constructors is abstracted into ObjectOperations rather than the core-language object model. |
| mem.poly.allocator.eq | memory-05 | 1/1 | full |  |
| mem.res.global | memory-05 | 7/7 | full | The thread-safety guarantee is stated as a linearizability-style relation on call histories and proved for sequential histories; the concurrent case is assumed, not derived from an execution model. |
| mem.res.pool | memory-05 | 0/0 | full | Introduction to the pool resource classes (overview of pooling, synchronized vs unsynchronized) has no numbered paragraphs; the shared behaviour is formalized under the following subclauses, the synchronization difference is not modeled. |
| mem.res.pool.overview | memory-05 | 2/2 | full | The unspecified block-size granularity (a size_t multiple of a power of two) is a parameter (PoolConfig.blockSizes); the 'memory used increases monotonically' remark is not stated. |
| mem.res.pool.options | memory-05 | 3/3 | full |  |
| mem.res.pool.ctor | memory-05 | 4/4 | full | The difference between synchronized_pool_resource and unsynchronized_pool_resource (internal locking) is not modeled: both are the same PoolResourceState, as the draft specifies their behaviour identically. |
| mem.res.pool.mem | memory-05 | 8/9 | partial | The rounding of the options returned by options() to an unspecified granularity is not modeled (the effective values are returned); the destructor's 'calls release()' is captured by PoolResource.destroy. |
| mem.res.monotonic.buffer | memory-05 | 0/0 | full | Introduction to monotonic_buffer_resource (overview of the single-upstream, forward-marching allocation model) has no numbered paragraphs; the behaviour is formalized under the following subclauses. |
| mem.res.monotonic.buffer.general | memory-05 | 1/1 | full |  |
| mem.res.monotonic.buffer.ctor | memory-05 | 5/5 | full |  |
| mem.res.monotonic.buffer.mem | memory-05 | 10/10 | full |  |
| allocator.adaptor | memory-05 | 0/0 | full | Introduction (overview and the scoped_allocator_adaptor model) has no numbered paragraphs; the class is modeled by ScopedAdaptor with an AllocNode describing the nesting of outer and inner allocators. |
| allocator.adaptor.syn | memory-05 | 1/1 | full | The synopsis of <scoped_allocator> is the signature set of AllocatorTraits/AllocNode/ScopedAdaptor; the exposition-only scoped_allocator_wrapper class is represented by AllocNode and the recursion limit by AllocNode.single_recursion. |
| allocator.adaptor.types | memory-05 | 4/5 | partial | The member typedefs that are inherited unchanged from allocator_traits<OuterAlloc> (pointer, size_type, difference_type, value_type, ...) are not restated individually; the nested allocator_traits<scoped_allocator_adaptor> specialisation is AllocNode.traits. |
| allocator.adaptor.cnstr | memory-05 | 7/9 | partial | The destructor (trivial) and the exact 'shall not participate in overload resolution unless is_constructible_v<OuterAlloc, const OuterAlloc&>' constraints on the converting constructor from an adaptor without inner allocators are modeled as AdaptorConstraints predicates but the ill-formed cases (default-constructibility mandates) are only partially stated. |
| allocator.adaptor.members | memory-05 | 9/11 | partial | The paragraph giving the member types of OUTERMOST_ALLOC_TRAITS(*this) and the remarks on uses-allocator construction with allocator_traits::construct being ill-formed for a converted constant allocator are not stated; uses-allocator construction is abstracted into the usesArgs parameter of construct. |
| scoped.adaptor.operators | memory-05 | 1/1 | full |  |
| meta | meta-01 | 0/0 | none |  |
| meta.general | meta-01 | 1/1 | full |  |
| intseq | meta-01 | 0/0 | none |  |
| intseq.general | meta-01 | 1/1 | full | Template argument deduction and pack expansion are modelled only for the single parameter form integer_sequence<T, I...>; the general rules belong to [temp.deduct] and [temp.variadic]. |
| intseq.intseq | meta-01 | 1/1 | full |  |
| intseq.make | meta-01 | 2/2 | full |  |
| intseq.binding | meta-01 | 3/3 | full | The structured-binding protocol itself ([dcl.struct.bind]) is modelled only as far as needed to relate tuple_size, tuple_element and get. |
| type.traits | meta-02 | 0/0 | full | Section heading only: no numbered paragraphs; its content is the subclauses below. |
| type.traits.general | meta-02 | 2/2 | full | /2 signal-safety is captured as a purity property of trait evaluation (dependence on the oracle and the type argument only), not as a model of signal handlers. |
| meta.rqmts | meta-02 | 5/5 | full | The C++ notions DefaultConstructible/CopyConstructible are modelled by Nonempty/id fields of the requirement records; /5 is a relation between the trait's value functions on two environments rather than a model of hypothetical completion. |
| meta.type.synop | meta-02 | 0/0 | full | Heading with the <type_traits> synopsis (no numbered paragraphs); every class template/alias of the synopsis is listed in synopsisEntries with its subclause. |
| meta.help | meta-02 | 1/1 | full |  |
| meta.unary | meta-02 | 0/0 | none | Section heading only: no numbered paragraphs. |
| meta.unary.general | meta-02 | 2/2 | full |  |
| meta.unary.cat | meta-02 | 3/3 | full | The category of class types (union vs class) and the kind of a member pointer are taken from TypeEnv and the member type; std::meta::info is treated as a fundamental type with category .reflection ([basic.fundamental]). |
| meta.unary.comp | meta-02 | 2/2 | full | The _v variable templates are the .value projections of the trait records; the composite traits agree with CppType.isObjectType/isScalar of CppStd.Core (isObject_agrees, isScalar_agrees). |
| meta.unary.prop | meta-02 | 10/10 | full | Expression well-formedness, noexcept and triviality are supplied by the Lang oracle (wf/noThrow/trivial on the unevaluated statements of Basic.lean); class facts (trivially copyable, standard-layout, empty via a depth-bounded recursion on bases, polymorphic, abstract, aggregate, structural, implicit lifetime, unique object representations, virtual/trivial destructor) are fields of ClassInfo in TypeEnv; T(-1) < T(0) for is_signed/is_unsigned is computed from Implementation and SignFacts; the /5 convention that declval<T>() is a trivial non-odr-use call is not modelled as an oracle property (see DeclvalConvention in Rel.lean for [meta.rel]/4). is_empty is defined with an explicit depth argument rather than by well-founded recursion on the base graph. |
| meta.unary.prop.query | meta-02 | 4/4 | full | alignof values of fundamental types and class alignments are oracle fields (Lang.alignOf, ClassInfo.alignment); rank and extent are computed from the type. |
| meta.rel | meta-02 | 6/6 | full | is_base_of/is_virtual_base_of search the base graph up to TypeEnv.depth; layout compatibility and pointer-interconvertibility are oracle fields; INVOKE well-formedness and the type of COND-RES are oracle queries; the /5 example is checked with #guard on a concrete environment. |
| meta.trans | meta-02 | 0/0 | none | Section heading only: no numbered paragraphs. |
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
| utilities | utilities-01 | 0/0 | none | No numbered paragraphs; clause heading only. |
| utilities.general | utilities-01 | 1/1 | full |  |
| utility | utilities-01 | 0/0 | none | No numbered paragraphs; heading only. |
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
| pairs | utilities-01 | 0/0 | none | No numbered paragraphs; heading only. |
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
| tuple.elem | utilities-02 | 7/8 | partial | Paragraph 8 is a note giving design rationale for get being a non-member (about the `template` keyword in dependent contexts); it has no content expressible in the model. |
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
| expected.expected | utilities-05 | 0/0 | none | Heading only: no numbered paragraphs; its content is the subclauses below. |
| expected.object.general | utilities-05 | 3/3 | full | All 3 paragraphs and the synopsis are captured. The synopsis is data (member name, parameter shape, qualifiers, explicit/noexcept/constexpr flags), not full C++ declarations; 'nested within' ([intro.object]) is modelled by the sum state plus the exposition-only representation and its invariant, not by an object/storage model. |
| expected.object.cons | utilities-05 | 47/47 | full | All paragraphs captured. Initializations ([dcl.init]) are parameters (computations in a monad), so 'direct-non-list-initializes' vs other initialization forms is not distinguished; type traits are fields of TypeEnv. |
| expected.object.dtor | utilities-05 | 2/2 | full |  |
| expected.object.assign | utilities-05 | 21/21 | full | All paragraphs captured. Returns '*this' is modelled as the returned new state; the state of *val*/*unex* after a throwing member assignment is whatever the supplied operation reports. emplace's construction is given as a value because its Constraints make it non-throwing. |
| expected.object.swap | utilities-05 | 5/5 | full | All paragraphs captured. In the exchange code, the handler path taken when a move that the selected branch assumes non-throwing does throw is modelled as 'no live member' rather than tracing the (ill-behaved) handler. |
| expected.object.obs | utilities-05 | 26/26 | full | All paragraphs captured. Pointer/reference identity is not modelled: operator-> returns the designated object, and the four ref-qualified overloads share one value-level function with the result types given separately; copy vs move of the error in value() is a parameter. |
| expected.object.monadic | utilities-05 | 32/32 | full | All paragraphs captured. invoke_result_t and well-formedness of 'U u(invoke(...))' are TypeEnv parameters; the lvalue/rvalue overload pairs share one value-level function and differ only at type level (ObjectRef). |
| expected.object.eq | utilities-05 | 6/6 | full | All paragraphs captured; the element comparisons '*x == *y' etc. are parameters, and their well-formedness is the TypeEnv field eqComparable. |
| expected.void | utilities-05 | 0/0 | none | Heading only: no numbered paragraphs; its content is the subclauses below. |
| expected.void.general | utilities-05 | 3/3 | full | All 3 paragraphs and the synopsis are captured, with the same abstraction of the synopsis as for the primary template. |
| expected.void.cons | utilities-05 | 30/30 | full | All paragraphs captured; initializations are parameters as in [expected.object.cons]. |
| expected.void.dtor | utilities-05 | 2/2 | full |  |
| expected.void.assign | utilities-05 | 14/14 | full | All paragraphs captured; '*this' is the returned state. |
| expected.void.swap | utilities-05 | 5/5 | full |  |
| expected.void.obs | utilities-05 | 15/15 | full | All paragraphs captured; reference identity and copy-vs-move of the error are abstracted as in [expected.object.obs]. |
| expected.void.monadic | utilities-05 | 28/28 | full | All paragraphs captured; invoke_result_t and declaration well-formedness are TypeEnv parameters. |
| expected.void.eq | utilities-05 | 4/4 | full |  |
| bitset | utilities-06 | 0/0 | none |  |
| bitset.syn | utilities-06 | 1/1 | full |  |
| template.bitset | utilities-06 | 0/0 | full |  |
| template.bitset.general | utilities-06 | 13/13 | full |  |
| bitset.cons | utilities-06 | 9/9 | full |  |
| bitset.members | utilities-06 | 50/50 | full |  |
| bitset.hash | utilities-06 | 1/1 | full |  |
| bitset.operators | utilities-06 | 8/8 | full |  |
| function.objects | utilities-06 | 0/0 | none |  |
| function.objects.general | utilities-06 | 1/1 | full |  |
| functional.syn | utilities-06 | 2/2 | full |  |
| func.def | utilities-06 | 7/8 | partial | Paragraph 1 ('The following definitions apply to this Clause') only introduces the definitions and has no content of its own to formalize. |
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
| arithmetic.operations | utilities-06 | 0/0 | none |  |
| arithmetic.operations.general | utilities-06 | 1/1 | full |  |
| arithmetic.operations.plus | utilities-06 | 2/2 | full |  |
| arithmetic.operations.minus | utilities-06 | 2/2 | full |  |
| arithmetic.operations.multiplies | utilities-06 | 2/2 | full |  |
| arithmetic.operations.divides | utilities-06 | 2/2 | full |  |
| arithmetic.operations.modulus | utilities-06 | 2/2 | full |  |
| arithmetic.operations.negate | utilities-06 | 2/2 | full |  |
| comparisons | utilities-06 | 0/0 | none |  |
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
| func.bind.general | utilities-07 | 0/1 | none | Index-entry-only paragraph (no normative text); the mechanism is formalized under [func.bind.bind]. |
| func.bind.isbind | utilities-07 | 2/2 | full |  |
| func.bind.isplace | utilities-07 | 2/2 | full |  |
| func.bind.bind | utilities-07 | 8/8 | full |  |
| func.bind.place | utilities-07 | 3/4 | partial | Paragraph 4 is a recommended declaration form (inline constexpr vs extern) with no semantic content to formalize. |
| func.memfn | utilities-07 | 1/1 | full |  |
| func.wrap | utilities-07 | 0/0 | full |  |
| func.wrap.general | utilities-07 | 2/3 | partial | Paragraph 3 is a permission for argument aliasing and paragraph 1 an index entry; no requirement to formalize beyond the call-wrapper model. |
| func.wrap.badcall | utilities-07 | 1/2 | partial | The virtual member const char* what() is not modelled (no exception class hierarchy in CppStd.Core). |
| func.wrap.func | utilities-07 | 0/0 | full |  |
| func.wrap.func.general | utilities-07 | 3/3 | full |  |
| func.wrap.func.con | utilities-07 | 27/31 | partial | Paragraphs 6, 8 and 16 are recommended implementation notes (small-object optimization) and paragraph 19 is an example; they carry no requirement. |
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
| unord.hash | utilities-08 | 4/5 | partial | /1 (the unordered containers use hash as the default hash function) is a cross-reference to [unord] and is not formalized. In /5 the Cpp17Hash, Cpp17DefaultConstructible, Cpp17CopyAssignable, Cpp17Swappable and transparent-comparison requirements are recorded as boolean traits/named requirements rather than expanded; 'except as noted otherwise' in /3 is a per-specialization flag. |
| bit | utilities-08 | 0/0 | full | Container subclause with no paragraphs of its own. |
| bit.general | utilities-08 | 0/1 | none | /1 is a purely descriptive sentence about the purpose of <bit>; no normative content to formalize (the header's components are enumerated under [bit.syn]). |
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
| containers | containers-01 | 0/0 | none | Heading only; no numbered paragraphs in this subclause. |
| containers.general | containers-01 | 1/2 | partial | /1 is an introductory sentence (the Clause describes components for organizing collections) with no formalizable content; /2 and Table containers.summary are data. |
| container.requirements | containers-01 | 0/0 | none | Heading only; no numbered paragraphs in this subclause. |
| container.requirements.pre | containers-01 | 3/3 | full | Complexity is modelled as a bound on an abstract count of element operations; allocator construct/destroy are abstract lifetime events, not a memory model. |
| container.requirements.general | containers-01 | 0/0 | none | Heading only; no numbered paragraphs in this subclause. |
| container.intro.reqmts | containers-01 | 2/2 | full |  |
| container.reqmts | containers-01 | 69/69 | full | Container state is abstract (element list with identities, allocator, past-the-end tag); references and pointers are identified with element identities. Requirements delegated to other clauses (Cpp17 named requirements, iterator requirements, allocator_traits) are parameters of Env/TypeReqs/AllocTraits. Exception behaviour is modelled as outcome classes, not a throw mechanism. |
| container.rev.reqmts | containers-01 | 15/15 | full | reverse_iterator is modelled minimally (a base iterator, dereference as *--base) since [reverse.iterators] is outside this unit. |
| container.opt.reqmts | containers-01 | 5/5 | full | The constexpr-iterator condition of /1 is a Boolean parameter; three_way_comparable and synth-three-way-result are parameters. |
| container.alloc.reqmts | containers-01 | 32/32 | full | allocator_traits::construct/destroy well-formedness and resulting values are parameters (ConstructModel); the notes in /2 are reflected only in docstrings. |
| container.requirements.dataraces | containers-01 | 3/3 | full | 'Considered const' is a classification of member functions; the data-race definition of [intro.races] is approximated by same-element conflicting access. /3 is a note, captured as #guard checks. |
| sequence.reqmts | containers-01 | 127/128 | partial | /3 ('the complexities of the expressions are sequence dependent') has no declaration: the specifications simply leave complexity unstated. Insert/erase effects are stated on element values and iterator indices; per-container invalidation and element-identity preservation are left to the container subclauses. Recommended practice (/13, /64) is a predicate on reallocation counts supplied as parameters. Amortized constant time (/70) is stated over an abstract cost relation. /2 operand conventions are captured as input types and preconditions rather than one declaration per bullet (u, n, Args/args have no separate declaration). |
| deque | containers-04 | 0/0 | full | The class synopsis is captured as the signatures of the member specifications listed under deque.overview, deque.cons, deque.capacity, deque.modifiers and deque.erasure; the `iterator`/`const_iterator` types are modelled as indices (DequeIterator). |
| deque.overview | containers-04 | 3/3 | full | /3 note on incomplete `T` (allocator completeness requirements) is not modelled: the element type is an arbitrary `Type u` and the allocator is an abstract type. |
| deque.cons | containers-04 | 12/12 | full |  |
| deque.capacity | containers-04 | 8/8 | full |  |
| deque.modifiers | containers-04 | 6/6 | full |  |
| deque.erasure | containers-04 | 2/2 | full |  |
| forward.list.syn | containers-04 | 0/0 | full | Synopsis captured as the signatures of the member specifications under forward.list.overview ... forward.list.erasure. |
| forward.list | containers-04 | 0/0 | full | Class synopsis captured by the member specifications of the following subclauses. |
| forward.list.overview | containers-04 | 4/5 | partial | /5 (incomplete `T` with the allocator completeness requirements) is not modelled: `T` is an arbitrary `Type u`. |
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
| unord | containers-07 | 0/0 | full |  |
| unord.general | containers-07 | 2/2 | full |  |
| unord.map.syn | containers-07 | 0/0 | full |  |
| unord.map | containers-07 | 0/0 | full |  |
| unord.map.overview | containers-07 | 4/5 | partial | /3 ('this subclause only describes operations not described in [unord.req] or with additional semantic information') is a statement about the scope of the document's prose and has no Lean content. The requirements of [container.reqmts], [container.alloc.reqmts] and [unord.req] referenced by /2 are owned by other units; /2 is captured as the list of requirement sets met, the a_uniq/a_eq choice, and the member types. Private data members and non-normative synopsis comments are not modelled. |
| unord.map.cnstr | containers-07 | 4/4 | full | Modelling notes (all paragraphs counted): the range/initializer-list sources are abstracted to a List of elements; allocator-extended copy/move constructors are specified in [unord.req], not here. |
| unord.map.elem | containers-07 | 14/14 | full | Modelling notes: references are modelled by the mapped value (Option T / Except Exn T); the default-constructed mapped value of operator[] is a parameter; the /8 and /12 precondition (find(k) well-formed with well-defined behaviour) is a predicate parameter of the spec. |
| unord.map.modifiers | containers-07 | 33/33 | full | Modelling notes: the Args... pack / M&& argument is abstracted to the mapped value it constructs; the hint iterator does not affect the abstract result; EmplaceConstructible and is_assignable_v are Prop/Bool parameters of the specs; 'the same as emplace' complexities are recorded as average constant / worst linear from [unord.req]. |
| unord.map.erasure | containers-07 | 1/1 | full |  |
| unord.multimap | containers-07 | 0/0 | full |  |
| unord.multimap.overview | containers-07 | 4/5 | partial | /3 ('this subclause only describes operations not described in [unord.req] or with additional semantic information') is a statement about the scope of the document's prose and has no Lean content. The requirements of [container.reqmts], [container.alloc.reqmts] and [unord.req] referenced by /2 are owned by other units; /2 is captured as the list of requirement sets met, the a_uniq/a_eq choice, and the member types. Private data members and non-normative synopsis comments are not modelled. |
| unord.multimap.cnstr | containers-07 | 4/4 | full |  |
| unord.multimap.modifiers | containers-07 | 4/4 | full |  |
| unord.multimap.erasure | containers-07 | 1/1 | full |  |
| unord.set.syn | containers-07 | 0/0 | full |  |
| unord.set | containers-07 | 0/0 | full |  |
| unord.set.overview | containers-07 | 4/5 | partial | /3 ('this subclause only describes operations not described in [unord.req] or with additional semantic information') is a statement about the scope of the document's prose and has no Lean content. The requirements of [container.reqmts], [container.alloc.reqmts] and [unord.req] referenced by /2 are owned by other units; /2 is captured as the list of requirement sets met, the a_uniq/a_eq choice, and the member types. Private data members and non-normative synopsis comments are not modelled. |
| unord.set.cnstr | containers-07 | 4/4 | full |  |
| unord.set.erasure | containers-07 | 1/1 | full |  |
| unord.set.modifiers | containers-07 | 5/5 | full |  |
| unord.multiset | containers-07 | 0/0 | full |  |
| unord.multiset.overview | containers-07 | 4/5 | partial | /3 ('this subclause only describes operations not described in [unord.req] or with additional semantic information') is a statement about the scope of the document's prose and has no Lean content. The requirements of [container.reqmts], [container.alloc.reqmts] and [unord.req] referenced by /2 are owned by other units; /2 is captured as the list of requirement sets met, the a_uniq/a_eq choice, and the member types. Private data members and non-normative synopsis comments are not modelled. |
| unord.multiset.cnstr | containers-07 | 4/4 | full |  |
| unord.multiset.erasure | containers-07 | 1/1 | full |  |
| container.adaptors | containers-07 | 0/0 | full |  |
| container.adaptors.general | containers-07 | 8/8 | full | Modelling notes: 'qualifies as an input iterator / allocator' and uses_allocator_v are Bool inputs (owned by [container.reqmts], [allocator.uses.trait]); /5 is stated relative to a parameter giving the underlying containers' invalidation behaviour. |
| queue.syn | containers-07 | 0/0 | full | No \pnum; the synopsis is captured as declaration data. Semantics of queue/priority_queue members are in [queue]/[priority.queue], outside this unit. |
| queue | containers-08 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| queue.defn | containers-08 | 1/1 | full | The synopsis is captured as data (MemberDecl synopsis); template-parameter semantics (sequence container requirements, allocator uses-allocator construction) are abstract parameters of SeqContainer, not derived from a C++ type system. |
| queue.cons | containers-08 | 4/4 | full | Constructors are modelled over an abstract sequence container; the requirement that the underlying container is sequence-container-like and the exception-safety guarantees (container construction semantics) are not modelled. |
| queue.cons.alloc | containers-08 | 8/8 | full | Allocator-extended constructors are modelled as participating iff uses_allocator_v is true (allocCtor returns none otherwise); the uses-allocator construction of the underlying container itself is an opaque parameter. |
| queue.mod | containers-08 | 1/1 | full |  |
| queue.ops | containers-08 | 7/7 | full | Operators are total functions on abstract values; comparison of the underlying containers is a parameter. |
| queue.special | containers-08 | 2/2 | full | Complexity is not modelled. |
| priority.queue | containers-08 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| priqueue.overview | containers-08 | 1/1 | full | The heap property is formalised with a heap model over lists (Heap.IsHeap) with a strict weak order parameter instead of a C++ heap implementation; complexity and iterator requirements are not modelled. |
| priqueue.cons | containers-08 | 8/8 | full | Constructors are modelled as make_heap/push_heap over a list representation (makeHeap); container/iterator requirements are parameters. |
| priqueue.cons.alloc | containers-08 | 13/13 | full | As for the non-allocator constructors; uses-allocator participation is modelled by allocCtor. |
| priqueue.members | containers-08 | 6/6 | full | push/pop/top/swap are specified through the heap invariants (push_isHeap, pop_isHeap, top_max) rather than operational container code; complexity is not modelled. |
| priqueue.special | containers-08 | 2/2 | full | Complexity is not modelled. |
| stack.syn | containers-08 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| stack | containers-08 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| stack.general | containers-08 | 1/1 | full | The requirement that the container meets sequence-container requirements with back/push_back/pop_back is a parameter (SeqContainer laws). |
| stack.defn | containers-08 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| stack.cons | containers-08 | 4/4 | full | See queue.cons. |
| stack.cons.alloc | containers-08 | 8/8 | full | See queue.cons.alloc. |
| stack.mod | containers-08 | 1/1 | full |  |
| stack.ops | containers-08 | 7/7 | full | See queue.ops. |
| stack.special | containers-08 | 2/2 | full | Complexity is not modelled. |
| flat.map.syn | containers-08 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| flat.map | containers-08 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| flat.map.overview | containers-08 | 6/11 | partial | Formalised: the key uniqueness (/1, StrictSorted.unique_keys: no two distinct offsets hold equivalent keys), the sorted-unique invariants (Inv, StrictSorted, keyEquiv) and the ill-formedness conditions on Key/MappedContainer value types (/8, typesWellFormed); equal key/value container sizes are a precondition of the model (Inv). Not modelled: the associative-container requirement wording (/2), exception restoration of invariants (/6), the sequence-container type constraints (/7), the undefined behaviour of non-sorted/non-unique inputs passed with sorted_unique_t, the constexpr iterator requirement (/11) and the complexity notes. |
| flat.map.defn | containers-08 | 1/1 | full | The synopsis is captured as data (MemberDecl synopsis); the exposition-only containers struct is modelled as parallel key/value lists with iterators as offsets. |
| flat.map.cons | containers-08 | 4/4 | full | Constructors are modelled as sort-then-unique (sortUnique) of the element sequence; requires a strict weak order (StrictWeakOrder comp) for the sortedness theorem. |
| flat.map.cons.alloc | containers-08 | 6/6 | full | Allocator constructors participate iff uses_allocator_v holds for both containers (allocCtor, usesAllocator). |
| flat.map.capacity | containers-08 | 2/2 | full | max_size is min of two parameters. |
| flat.map.access | containers-08 | 16/16 | full | front/back, begin/end iterator invalidation and the iterator typedefs are modelled only as offsets (begin, endPos); the requirements on iterators being random access are not modelled. The transparent overloads (at(K&&), lookup(K&&), operator[](K&&)) are modelled as constrained Option-valued operations agreeing with the ordinary overloads when the converted key has the same find result. |
| flat.map.modifiers | containers-08 | 38/38 | full | Single-element operations are specified as functions on the key/value lists, including the Returns clauses (the iterator returned by emplace/try_emplace/insert_or_assign points to the element with an equivalent key), the Effects clauses (try_emplace leaves the map unchanged, insert_or_assign assigns), the transparent try_emplace/insert_or_assign overloads, swap of the comparison objects (swapAll) and extract (empties the map, returns the containers). Not modelled: the notes/examples, the complexity/exception-safety guarantees; move-only insertion is identified with copy insertion. |
| flat.map.erasure | containers-08 | 5/5 | full | erase_if is modelled as filtering the pairs (eraseIf) with the count theorem, the preservation of the invariants (eraseIf_inv, stable) and the exact number of predicate applications (eraseIfCount: c.size()); the requirement that pred is an invocable predicate type and the complexity are not modelled. |
| mdspan.layout.stride | containers-11 | 0/0 | none |  |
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
| mdspan.accessor | containers-11 | 0/0 | none |  |
| mdspan.accessor.general | containers-11 | 3/3 | full | /3 only introduces notation (A, a, p, n, i, j); it is reflected in the parameters of AccessorPolicy. |
| mdspan.accessor.reqmts | containers-11 | 9/11 | partial | /7 and /11 ('the expression is equality preserving') have no separate declaration: access and offset are modelled as mathematical functions, which makes the property hold by construction, so they are counted as not formalized. The concepts copyable/common_reference_with/constructible_from and the is_nothrow_* traits (owned by [concepts], [meta]) appear as Boolean inputs. |
| mdspan.accessor.default | containers-11 | 0/0 | none |  |
| mdspan.accessor.default.overview | containers-11 | 4/4 | full |  |
| mdspan.accessor.default.members | containers-11 | 3/3 | full |  |
| mdspan.accessor.aligned | containers-11 | 0/0 | none |  |
| mdspan.accessor.aligned.overview | containers-11 | 6/6 | full | /6 (example) is covered only by #guard checks of the is_sufficiently_aligned dispatch condition, not by a model of mdspan or the compute functions. |
| mdspan.accessor.aligned.members | containers-11 | 10/10 | full |  |
| iterators | iterators-01 | 0/0 | none | Clause heading only: no paragraphs, tables or entities of its own within the range (its content is the two subclauses below). |
| iterators.general | iterators-01 | 2/2 | full | Paragraph 1 is a descriptive scope statement; it is captured only as the enumeration of the kinds of sequence iterated over and the subclauses that describe them. The summary table's header column is modelled with the usual blank-cell-continues-above reading. |
| iterator.synopsis | iterators-01 | 0/0 | full | No numbered paragraphs. All 152 declarations and the 3 #includes of the synopsis are recorded as structured data (kind, template parameters with constraints and defaults, requires-clauses, parameters, return types, noexcept, namespace, freestanding/exposition-only marks, cross-reference). Semantics are given only for entities the synopsis itself defines: with-reference/can-reference/dereferenceable, iter_reference_t, iter_rvalue_reference_t, iter_common_reference_t, indirect_result_t, projected_value_t, the iterator tag hierarchy, disable_sized_sentinel_for and its two specializations, the three common_type specializations for basic_const_iterator, make_const_iterator/make_const_sentinel, and default template arguments; these rest on parameters (DerefEnv, TraitEnv, CommonEnv, ExprOracle) for facts owned by other subclauses (expression typing, concept satisfaction, common_reference_t, invoke_result_t, common_type). Entities marked 'see below' (concepts, traits, customization point objects, adaptor classes, iterator operations) are declared but not specified: their specifications are in later subclauses outside this line range. The inline constexpr objects default_sentinel and unreachable_sentinel are recorded as declarations only. The types and expressions of declarations are a small local syntax, not the full C++ type system. |
| iterator.primitives | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| iterator.primitives.general | iterators-03 | 1/1 | full |  |
| std.iterator.tags | iterators-03 | 3/3 | full |  |
| iterator.operations | iterators-03 | 7/7 | full |  |
| range.iter.ops | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| range.iter.ops.general | iterators-03 | 2/2 | full |  |
| range.iter.op.advance | iterators-03 | 7/7 | full |  |
| range.iter.op.distance | iterators-03 | 4/4 | full |  |
| range.iter.op.next | iterators-03 | 4/4 | full |  |
| range.iter.op.prev | iterators-03 | 3/3 | full |  |
| predef.iterators | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| reverse.iterators | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| reverse.iterators.general | iterators-03 | 1/1 | full |  |
| reverse.iterator | iterators-03 | 2/2 | full | constexpr-ness of members is not modeled. |
| reverse.iter.requirements | iterators-03 | 2/2 | full |  |
| reverse.iter.cons | iterators-03 | 7/7 | full |  |
| reverse.iter.conv | iterators-03 | 1/1 | full |  |
| reverse.iter.elem | iterators-03 | 3/3 | full | The unspecified return type of operator[] is modeled as the underlying subscript's result type. |
| reverse.iter.nav | iterators-03 | 12/12 | full |  |
| reverse.iter.cmp | iterators-03 | 14/14 | full |  |
| reverse.iter.nonmember | iterators-03 | 7/7 | full |  |
| insert.iterators | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| insert.iterators.general | iterators-03 | 2/2 | full |  |
| back.insert.iterator | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| back.insert.iter.general | iterators-03 | 0/0 | full | Subclause has no numbered paragraph; the synopsis is modeled by BackInsertIterator and insertMemberTypes. |
| back.insert.iter.ops | iterators-03 | 7/7 | full |  |
| back.inserter | iterators-03 | 1/1 | full |  |
| front.insert.iterator | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| front.insert.iter.general | iterators-03 | 0/0 | full | Subclause has no numbered paragraph; the synopsis is modeled by FrontInsertIterator and insertMemberTypes. |
| front.insert.iter.ops | iterators-03 | 7/7 | full |  |
| front.inserter | iterators-03 | 1/1 | full |  |
| insert.iterator | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| insert.iter.general | iterators-03 | 0/0 | full | Subclause has no numbered paragraph; the synopsis is modeled by InsertIterator and insertMemberTypes. |
| insert.iter.ops | iterators-03 | 7/7 | full |  |
| inserter | iterators-03 | 1/1 | full |  |
| const.iterators | iterators-03 | 0/0 | none | Heading only: no numbered paragraphs or entities of its own; content is in its subclauses. |
| const.iterators.general | iterators-03 | 2/2 | full |  |
| const.iterators.alias | iterators-03 | 2/2 | full |  |
| const.iterators.iterator | iterators-03 | 1/1 | full | constexpr-ness of members is not modeled; member constraints are given as separate Boolean constraint definitions. |
| const.iterators.types | iterators-03 | 2/2 | full |  |
| const.iterators.ops | iterators-03 | 26/26 | full |  |
| move.iterators | iterators-04 | 0/0 | none |  |
| move.iterators.general | iterators-04 | 2/2 | full | Paragraph 2 (example) is rendered only as a range check on integer positions, not as the vector<string> move/copy program. |
| move.iterator | iterators-04 | 2/2 | full |  |
| move.iter.requirements | iterators-04 | 1/1 | full |  |
| move.iter.cons | iterators-04 | 6/6 | full |  |
| move.iter.op.conv | iterators-04 | 2/2 | full |  |
| move.iter.elem | iterators-04 | 2/2 | full |  |
| move.iter.nav | iterators-04 | 11/11 | full |  |
| move.iter.op.comp | iterators-04 | 11/11 | full |  |
| move.iter.nonmember | iterators-04 | 6/6 | full |  |
| move.sentinel | iterators-04 | 1/2 | partial | Paragraph 2 is a non-normative example (a move_if algorithm built on copy_if); copy_if and the predicate machinery belong to [alg.copy] and are not modelled, so no check is given. |
| move.sent.ops | iterators-04 | 5/5 | full |  |
| iterators.common | iterators-04 | 0/0 | none |  |
| common.iterator | iterators-04 | 1/3 | partial | Paragraph 2 is a note (no declaration needed) and paragraph 3 is an example using std::list and counted_iterator with a legacy algorithm, which the model cannot express as a check; the common-range property itself is proved in common_range under [common.iter.cmp]. |
| common.iter.types | iterators-04 | 2/2 | full |  |
| common.iter.const | iterators-04 | 7/7 | full |  |
| common.iter.access | iterators-04 | 5/5 | full |  |
| common.iter.nav | iterators-04 | 5/5 | full |  |
| common.iter.cmp | iterators-04 | 6/6 | full |  |
| common.iter.cust | iterators-04 | 4/4 | full |  |
| default.sentinel | iterators-04 | 1/1 | full |  |
| iterators.counted | iterators-04 | 0/0 | none |  |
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
| istream.iterator | iterators-04 | 0/0 | none |  |
| istream.iterator.general | iterators-04 | 2/2 | full |  |
| istream.iterator.cons | iterators-04 | 7/7 | full | Constant-expression and triviality remarks (paragraphs 3, 6, 7) are captured as functions of boolean facts about T supplied as parameters. |
| istream.iterator.ops | iterators-04 | 9/9 | full |  |
| ostream.iterator | iterators-04 | 0/0 | none |  |
| ostream.iterator.general | iterators-04 | 1/1 | full |  |
| ostream.iterator.cons.des | iterators-04 | 2/2 | full |  |
| ostream.iterator.ops | iterators-04 | 3/3 | full |  |
| istreambuf.iterator | iterators-04 | 0/0 | none |  |
| istreambuf.iterator.general | iterators-04 | 2/2 | full | 'It is impossible to assign a character via an input iterator' is reflected only by the absence of an assignment operation. |
| istreambuf.iterator.proxy | iterators-04 | 1/1 | full |  |
| istreambuf.iterator.cons | iterators-04 | 5/5 | full |  |
| istreambuf.iterator.ops | iterators-04 | 7/7 | full |  |
| ostreambuf.iterator | iterators-04 | 0/0 | none |  |
| ostreambuf.iterator.general | iterators-04 | 1/1 | full |  |
| ostreambuf.iter.cons | iterators-04 | 4/4 | full |  |
| ostreambuf.iter.ops | iterators-04 | 5/5 | full |  |
| iterator.range | iterators-05 | 23/23 | full | All 23 paragraphs have Lean content. Simplifications: constexpr-ness of the templates is not modelled; class types are described abstractly by which member calls are valid (result type, value, noexcept) rather than derived from class definitions; common_type/make_signed in ssize (/18) are modelled only for signed/unsigned integer and bool size types via a TypeEnv parameter (character and enumeration size types are left to the parameter); array overloads are modelled for lvalue arrays only; reverse_iterator and initializer_list are minimal local models. |
| ranges | ranges-01 | 0/0 | none |  |
| ranges.general | ranges-01 | 2/2 | full |  |
| ranges.syn | ranges-01 | 2/2 | full | Both numbered paragraphs are formalized. Of the synopsis, the entities specified in this unit (customization point objects, range concepts, associated type aliases, maybe-const, possibly-const-range, enable_borrowed_range specializations) are modelled; the declarations of view_interface, subrange, dangling, elements_of, ranges::to, the view classes and views:: adaptor objects, tuple_size/tuple_element specializations and from_range_t are specified in later subclauses owned by other units and have no declarations here. |
| range.access | ranges-01 | 0/0 | none |  |
| range.access.general | ranges-01 | 2/2 | full |  |
| range.access.begin | ranges-01 | 4/4 | full |  |
| range.access.end | ranges-01 | 3/4 | partial | /4 (note: the types of ranges::end(E) and ranges::begin(E) model sentinel_for) is not proved: for the array bullets it needs sentinel_for facts about pointers that are not among the Env.Lawful assumptions. |
| range.access.cbegin | ranges-01 | 1/2 | partial | /2 (note: the type models input_or_output_iterator and constant-iterator) is not proved. |
| range.access.cend | ranges-01 | 1/2 | partial | /2 (note: the types of cend/cbegin model sentinel_for) is not proved. |
| range.access.rbegin | ranges-01 | 3/4 | partial | /4 (note: the type models input_or_output_iterator) is not proved. |
| range.access.rend | ranges-01 | 3/4 | partial | /4 (note: sentinel_for relation between rend and rbegin types) is not proved. |
| range.access.crbegin | ranges-01 | 1/2 | partial | /2 (note: the type models input_or_output_iterator and constant-iterator) is not proved. |
| range.access.crend | ranges-01 | 1/2 | partial | /2 (note: sentinel_for relation between crend and crbegin types) is not proved. |
| range.prim.size | ranges-01 | 4/4 | full |  |
| range.prim.ssize | ranges-01 | 2/2 | full |  |
| range.prim.size.hint | ranges-01 | 2/2 | full |  |
| range.prim.empty | ranges-01 | 4/4 | full |  |
| range.prim.data | ranges-01 | 4/4 | full |  |
| range.prim.cdata | ranges-01 | 2/2 | full | The /2 note is proved for the as-const-pointer result type (pointer to const); that the pointee is an object type is not proved separately. |
| range.req | ranges-01 | 0/0 | none |  |
| range.req.general | ranges-01 | 2/3 | partial | /1: that the type of ranges::end models sentinel_for<S, I> is built into endCore for classes but not proved as a theorem for arrays; the sentence about the library's purpose has no formal content. /2 and /3 are overviews realized by the concept definitions. |
| range.range | ranges-01 | 6/7 | partial | /7 (example: every subrange specialization models borrowed_range) is not expressed; subrange belongs to [range.subrange] in another unit (only its enable_borrowed_range specialization is recorded in borrowedSpecializations). Iterator validity after end of lifetime in /4 is an abstract predicate parameter. |
| range.approximately.sized | ranges-01 | 2/2 | full |  |
| range.sized | ranges-01 | 4/4 | full |  |
| range.view | ranges-01 | 6/7 | partial | /3 (note: a moved-from object has O(1) destruction) is not derived; the cost model does not track moved-from states. Of the /4 examples, the iterator-pair view and the container counterexample are checked; the shared_ptr and generator examples are not. |
| range.refinements | ranges-01 | 8/8 | full | The /4 example (standard containers model common_range) is not expressed; containers are outside this unit. |
| range.utility | ranges-02 | 0/0 | none | Synopsis only (no normative paragraphs); the declared entities are modelled in the modules for the nested subclauses. |
| range.utility.general | ranges-02 | 1/1 | full |  |
| range.utility.helpers | ranges-02 | 1/1 | full |  |
| view.interface | ranges-02 | 0/0 | none | Synopsis only; the class template is modelled in the modules for view.interface.general and view.interface.members. |
| view.interface.general | ranges-02 | 2/2 | full |  |
| view.interface.members | ranges-02 | 6/6 | full |  |
| range.subrange | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.subrange.general, range.subrange.ctor and range.subrange.access. |
| range.subrange.general | ranges-02 | 1/1 | full |  |
| range.subrange.ctor | ranges-02 | 7/7 | full |  |
| range.subrange.access | ranges-02 | 10/10 | full |  |
| range.dangling | ranges-02 | 3/3 | full |  |
| range.elementsof | ranges-02 | 0/0 | full | Synopsis plus example (no normative paragraphs); the deduction guide and the yield semantics of the example are modelled. |
| range.utility.conv | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.utility.conv.general, range.utility.conv.to and range.utility.conv.adaptors. |
| range.utility.conv.general | ranges-02 | 5/5 | full |  |
| range.utility.conv.to | ranges-02 | 5/5 | full |  |
| range.utility.conv.adaptors | ranges-02 | 2/2 | full |  |
| range.factories | ranges-02 | 0/0 | none | Synopsis only; the factories are modelled in the modules for range.factories.general through range.istream.iterator. |
| range.factories.general | ranges-02 | 2/2 | full |  |
| range.empty | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.empty.overview and range.empty.view. |
| range.empty.overview | ranges-02 | 2/2 | full |  |
| range.empty.view | ranges-02 | 0/0 | full | Synopsis only (no normative paragraphs); all six static members are modelled. |
| range.single | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.single.overview and range.single.view. |
| range.single.overview | ranges-02 | 3/3 | full |  |
| range.single.view | ranges-02 | 8/8 | full |  |
| range.iota | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.iota.overview through range.iota.sentinel. |
| range.iota.overview | ranges-02 | 4/4 | full |  |
| range.iota.view | ranges-02 | 17/17 | full |  |
| range.iota.iterator | ranges-02 | 21/21 | full |  |
| range.iota.sentinel | ranges-02 | 4/4 | full |  |
| range.repeat | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.repeat.overview through range.repeat.iterator. |
| range.repeat.overview | ranges-02 | 3/3 | full |  |
| range.repeat.view | ranges-02 | 9/9 | full |  |
| range.repeat.iterator | ranges-02 | 17/17 | full |  |
| range.istream | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.istream.overview through range.istream.iterator. |
| range.istream.overview | ranges-02 | 3/3 | full | The example is modelled with a list of values in place of a real `basic_istream`. |
| range.istream.view | ranges-02 | 2/2 | full |  |
| range.istream.iterator | ranges-02 | 5/5 | full |  |
| range.adaptors | ranges-02 | 0/0 | none | Synopsis only; modelled in the modules for range.adaptors.general and range.adaptor.object. |
| range.adaptors.general | ranges-02 | 4/4 | full |  |
| range.adaptor.object | ranges-02 | 8/8 | full |  |
| range.move.wrap | ranges-02 | 2/2 | full |  |
| range.nonprop.cache | ranges-03 | 2/2 | full | constexpr-ness and the exact overload set of the special members are not modeled; the cache is modeled as an optional value with the stated differences from optional. |
| range.adaptor.helpers | ranges-03 | 0/0 | full | No numbered paragraphs. Synopsis-only helpers; tuple-transform/tuple-for-each are modeled on a heterogeneous tuple with a type-polymorphic function, perfect forwarding and noexcept are not modeled. |
| range.all | ranges-03 | 0/0 | full | No numbered paragraphs. Lists the shared range/iterator model (IterTag, RangeType, ViewType, Rng, Outcome) that the whole unit is built on. |
| range.all.general | ranges-03 | 2/2 | full | all_t alias and the noexcept/constraint propagation of expression-equivalence are captured only through the case selection. |
| range.ref.view | ranges-03 | 3/3 | full | The FUN overload-resolution test of /2 is taken as two Boolean inputs (convertibility, viability of the rvalue overload) rather than derived from an overload-resolution model; enable_borrowed_range and deduction guide are not modeled. |
| range.owning.view | ranges-03 | 2/2 | full | noexcept specifications not modeled. |
| range.as.rvalue | ranges-03 | 0/0 | none | No numbered paragraphs.  |
| range.as.rvalue.overview | ranges-03 | 3/3 | full | The example's side effect on the moved-from strings is not modeled (only the form selection and reference kinds). |
| range.as.rvalue.view | ranges-03 | 1/1 | full | move_iterator/move_sentinel are minimal local wrappers; their own semantics belong to [move.iterators]. |
| range.filter | ranges-03 | 0/0 | none | No numbered paragraphs.  |
| range.filter.overview | ranges-03 | 3/3 | full | range adaptor object (pipe syntax, [range.adaptor.object]) is outside this unit; only the call form is modeled. |
| range.filter.view | ranges-03 | 7/7 | full | The amortized-constant-time remark (/5) is modeled as the caching behavior and its invariant, not as a cost bound. |
| range.filter.iterator | ranges-03 | 15/15 | full | /1 is a note (modeled as a behavior classifier). noexcept specifications of iter_move/iter_swap, and the value_type/difference_type/reference type computations, are not modeled; iter_move/iter_swap delegate to parameters. operator-- is specified as a relation plus a fuel-bounded executable loop. |
| range.filter.sentinel | ranges-03 | 4/4 | full |  |
| range.transform | ranges-03 | 0/0 | none | No numbered paragraphs.  |
| range.transform.overview | ranges-03 | 3/3 | full | range adaptor object pipe syntax is outside this unit. |
| range.transform.view | ranges-03 | 7/7 | full | Const-qualification of the function object (invoking const F&) is represented only by the constraint inputs. |
| range.transform.iterator | ranges-03 | 20/20 | full | noexcept specification of operator* and the difference_type alias are not modeled; value_type is parameterized by remove_cvref and the invoke result type. |
| range.transform.sentinel | ranges-03 | 6/6 | full | Iterator-minus-sentinel is a parameter since the local iterator model only carries sentinel-minus-iterator. |
| range.take | ranges-03 | 0/0 | none | No numbered paragraphs.  |
| range.take.overview | ranges-03 | 3/3 | full | Evaluation-order side conditions ('indeterminately sequenced', 'evaluated only once') are recorded in docstrings only; element semantics of the forms is given for bounded arguments (plus the unbounded repeat case by its value and count); the result types U are identified by the form constructors. |
| range.take.view | ranges-03 | 2/2 | full | Integer conversions (static_cast between size and difference types) are assumed value-preserving; the element-sequence theorem is proved for the counted_iterator representation, not separately for the sized random-access iterator pair. |
| range.take.sentinel | ranges-03 | 4/4 | full | counted_iterator is a minimal local structure ([iterators.counted]). |
| range.take.while | ranges-03 | 0/0 | none | No numbered paragraphs.  |
| range.take.while.overview | ranges-03 | 3/3 | full | The istream example is modeled on a list; the 'prints 6' observation is modeled as the element after the one consumed by the failed predicate test. |
| range.take.while.view | ranges-03 | 2/2 | full |  |
| range.take.while.sentinel | ranges-03 | 3/3 | full | The Pred pointer is modeled as an optional predicate (null = none), not as an address. |
| range.drop | ranges-03 | 0/0 | none | No numbered paragraphs.  |
| range.drop.overview | ranges-03 | 3/3 | full | Evaluation-order side conditions are recorded in docstrings only; element semantics of the forms is given for bounded arguments. |
| range.drop.view | ranges-03 | 4/4 | full | The amortized-constant-time remark (/4) is modeled as caching and its invariant, not as a cost bound; integer conversions assumed value-preserving. |
| range.drop.while | ranges-03 | 0/0 | none | No numbered paragraphs.  |
| range.drop.while.overview | ranges-03 | 3/3 | full | range adaptor object pipe syntax is outside this unit. |
| range.drop.while.view | ranges-03 | 5/5 | full | The amortized-constant-time remark (/5) is modeled as caching and its invariant, not as a cost bound. |
| range.join | ranges-04 | 0/0 | none | No numbered paragraphs (heading only). |
| range.join.overview | ranges-04 | 3/3 | full |  |
| range.join.view | ranges-04 | 1/1 | full | The view_interface base class and constexpr/explicit specifiers are not modeled. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.iterator | ranges-04 | 17/17 | full | Ranges are finite lists and iterators are positions, so single-pass invalidation of input iterators is not modeled; operator-> returns the inner position. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.sentinel | ranges-04 | 3/3 | full |  |
| range.join.with | ranges-04 | 0/0 | none | No numbered paragraphs (heading only). |
| range.join.with.overview | ranges-04 | 3/3 | full | Agreement of the iterator model with the reference semantics (JoinWith.spec) is checked on examples in all four configurations, not proved in general. |
| range.join.with.view | ranges-04 | 2/2 | full | The view_interface base class and the concatable concept's definition ([range.concat.view]) are parameters, not modeled. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.with.iterator | ranges-04 | 16/16 | full | Ranges are finite lists and iterators are positions; common_reference_t conversions in operator*/iter_move are identity in the single-element-type model. Decrementing begin() with a non-empty pattern follows the 'equivalent to' code literally (it yields a pattern position) rather than being classified undefined. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.join.with.sentinel | ranges-04 | 3/3 | full |  |
| range.lazy.split | ranges-04 | 0/0 | none | No numbered paragraphs (heading only). |
| range.lazy.split.overview | ranges-04 | 3/3 | full | Agreement with the reference semantics (splitSpec) is checked on examples in every permitted configuration, not proved in general. |
| range.lazy.split.view | ranges-04 | 2/2 | full | require-constant is modeled by an optional static size; the view_interface base class is not modeled. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.lazy.split.outer | ranges-04 | 8/8 | full | Ranges are finite lists and iterators are positions; the search loop takes an explicit iteration bound (end - current). |
| range.lazy.split.outer.value | ranges-04 | 3/3 | full | The view_interface<value_type> base and the noexcept on end() are not modeled. |
| range.lazy.split.inner | ranges-04 | 8/8 | full | The noexcept-specifications of iter_move and iter_swap are not modeled; matchLoop = isPrefixOf is proved assuming == is symmetric. |
| range.split | ranges-04 | 0/0 | none | No numbered paragraphs (heading only). |
| range.split.overview | ranges-04 | 3/3 | full | Agreement with the reference semantics (splitSpec) and the split/join_with round trip are checked on examples, not proved in general. |
| range.split.view | ranges-04 | 5/5 | full | The amortized-constant-time remark (/4) is captured as the caching behavior of begin() (second call reads the cache), not as a cost model. Types named by typedef members and deduction guides are symbolic type expressions (TyExpr), not resolved C++ types; concept satisfaction is supplied as Boolean parameters (RangeInfo/ViewInfo) rather than derived. |
| range.split.iterator | ranges-04 | 5/5 | full |  |
| range.split.sentinel | ranges-04 | 2/2 | full |  |
| range.concat | ranges-05 | 0/0 | full | shared model module CppStd/U/Ranges05/Model.lean (range concepts, ViewType, Under, Pack) backing the whole unit; the sec2 paragraph itself has no text |
| range.concat.overview | ranges-05 | 2/2 | full |  |
| range.concat.view | ranges-05 | 9/9 | full |  |
| range.concat.iterator | ranges-05 | 30/43 | partial | iterator_category (/2), the base() overloads (/9), the sized_sentinel_for remarks on operator- with default_sentinel (/34, /37) and the noexcept specifications (/35, /39) are not formalized; the 'Let' paragraphs introducing notation (/26, /32) are folded into the operator specifications |
| range.counted | ranges-05 | 2/2 | full |  |
| range.common | ranges-05 | 0/0 | none |  |
| range.common.overview | ranges-05 | 4/4 | full |  |
| range.common.view | ranges-05 | 1/1 | full | const overloads of begin/end share the model of the non-const ones |
| range.reverse | ranges-05 | 0/0 | none |  |
| range.reverse.overview | ranges-05 | 3/3 | full |  |
| range.reverse.view | ranges-05 | 5/5 | full |  |
| range.as.const | ranges-05 | 0/0 | none |  |
| range.as.const.overview | ranges-05 | 3/3 | full | the optional/span/ref_view branches are modeled as adaptor kinds without per-branch element reasoning |
| range.as.const.view | ranges-05 | 1/1 | full |  |
| range.elements | ranges-05 | 0/0 | none |  |
| range.elements.overview | ranges-05 | 4/4 | full |  |
| range.elements.view | ranges-05 | 1/1 | full |  |
| range.elements.iterator | ranges-05 | 22/22 | full |  |
| range.elements.sentinel | ranges-05 | 6/6 | full |  |
| range.enumerate | ranges-05 | 0/0 | none |  |
| range.enumerate.overview | ranges-05 | 2/2 | full |  |
| range.enumerate.view | ranges-05 | 1/1 | full |  |
| range.enumerate.iterator | ranges-05 | 17/17 | full |  |
| range.enumerate.sentinel | ranges-05 | 6/6 | full |  |
| range.zip | ranges-06 | 0/0 | none | Section heading only; it has no paragraphs of its own. |
| range.zip.overview | ranges-06 | 2/2 | full |  |
| range.zip.view | ranges-06 | 3/3 | full | size(): the cast to make-unsigned-like-t<common_type_t<...>> is not modeled (sizes are naturals). Concepts on the constituent views are abstracted as Boolean trait records rather than derived from C++ types. |
| range.zip.iterator | ranges-06 | 22/22 | full | Exception specifications are captured as Boolean functions of the constituent traits; difference_type conversions are not modeled (differences are integers). |
| range.zip.sentinel | ranges-06 | 6/6 | full | Return type D (common_type of the difference types) of paragraph 4 is not modeled; differences are integers. |
| range.zip.transform | ranges-06 | 0/0 | none | Section heading only; it has no paragraphs of its own. |
| range.zip.transform.overview | ranges-06 | 3/3 | full |  |
| range.zip.transform.view | ranges-06 | 1/1 | full | movable-box<F> is modeled by the function it holds; its assignment/emptiness behavior ([range.move.wrap]) is not modeled. |
| range.zip.transform.iterator | ranges-06 | 16/16 | full | The parent pointer is modeled by the function reached through it; invoke result types are abstracted to a Boolean 'is a reference'. |
| range.zip.transform.sentinel | ranges-06 | 4/4 | full |  |
| range.adjacent | ranges-06 | 0/0 | none | Section heading only; it has no paragraphs of its own. |
| range.adjacent.overview | ranges-06 | 3/3 | full |  |
| range.adjacent.view | ranges-06 | 3/3 | full | size()/reserve_hint(): the casts between ST, CT = common_type_t<ST, size_t> and to-unsigned-like are not modeled (sizes are naturals). |
| range.adjacent.iterator | ranges-06 | 33/33 | full | Paragraphs 13 and 16 ('has well-defined behavior') are expressed through a per-range 'advanceable' predicate supplied by the range model. Exception specifications are Boolean functions of the base traits. |
| range.adjacent.sentinel | ranges-06 | 5/5 | full |  |
| range.adjacent.transform | ranges-06 | 0/0 | none | Section heading only; it has no paragraphs of its own. |
| range.adjacent.transform.overview | ranges-06 | 3/3 | full | The indeterminate sequencing of E and F in paragraph 2 is recorded as the list of permitted evaluation orders, not tied to an evaluation semantics. |
| range.adjacent.transform.view | ranges-06 | 1/1 | full | movable-box<F> is modeled by the function it holds. |
| range.adjacent.transform.iterator | ranges-06 | 15/15 | full | The parent pointer is modeled by the function reached through it; invoke result types are abstracted to a Boolean 'is a reference'. |
| range.adjacent.transform.sentinel | ranges-06 | 4/4 | full |  |
| range.chunk | ranges-07 | 0/0 | none |  |
| range.chunk.overview | ranges-07 | 2/2 | full |  |
| range.chunk.view.input | ranges-07 | 6/6 | full | Type-level synopsis details that the List/position model does not represent are not captured: constexpr/explicit specifiers, the member typedefs value_type/difference_type as C++ types, and the view_interface base. |
| range.chunk.outer.iter | ranges-07 | 9/9 | full |  |
| range.chunk.outer.value | ranges-07 | 5/5 | full |  |
| range.chunk.inner.iter | ranges-07 | 12/12 | full |  |
| range.chunk.view.fwd | ranges-07 | 4/4 | full | Type-level synopsis details that the List/position model does not represent are not captured: constexpr/explicit specifiers, the member typedefs value_type/difference_type as C++ types, and the view_interface base. |
| range.chunk.fwd.iter | ranges-07 | 25/25 | full |  |
| range.slide | ranges-07 | 0/0 | none |  |
| range.slide.overview | ranges-07 | 2/2 | full |  |
| range.slide.view | ranges-07 | 10/10 | full | Type-level synopsis details that the List/position model does not represent are not captured: constexpr/explicit specifiers, the member typedefs value_type/difference_type as C++ types, and the view_interface base. |
| range.slide.iterator | ranges-07 | 28/28 | full | /2 (singular value after an exception) is modelled only abstractly: underlying iterators are integer positions that cannot throw, so the exceptional exit is an explicit Boolean parameter of runMutating rather than derived from the underlying operations. |
| range.slide.sentinel | ranges-07 | 5/5 | full |  |
| range.chunk.by | ranges-07 | 0/0 | none |  |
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
| range.cartesian.iterator | ranges-08 | 34/35 | partial | /19 (Complexity: constant) is captured only as a closed-form evaluation (addAssignConstant) whose agreement with the /15 definition is checked by #guard on sample views, not proved in general; /13 void-returning vs iterator-returning operator++(int) are distinguished only by their requires-clauses. Tuple heterogeneity is abstracted to a list over one element type. |
| range.cache.latest | ranges-08 | 0/0 | full |  |
| range.cache.latest.overview | ranges-08 | 2/2 | full |  |
| range.cache.latest.view | ranges-08 | 5/5 | full |  |
| range.cache.latest.iterator | ranges-08 | 8/8 | full |  |
| range.cache.latest.sentinel | ranges-08 | 5/5 | full |  |
| range.as.input | ranges-08 | 0/0 | none |  |
| range.as.input.overview | ranges-08 | 2/2 | full |  |
| range.as.input.view | ranges-08 | 6/6 | full |  |
| range.as.input.iterator | ranges-08 | 11/11 | full |  |
| coro.generator | ranges-09 | 0/0 | full | Heading only (no numbered paragraphs); the declarations listed are the shared abstract machine (coroutine states, active stacks, resumption) used by the subclauses below. Coroutine bodies are modeled as state machines and resumption is fuel-bounded; the language-level coroutine transformation of [dcl.fct.def.coroutine] is assumed, not derived. |
| coroutine.generator.overview | ranges-09 | 2/2 | full | views::take is modeled directly as a bounded iteration loop rather than through a formalization of [range.take]. |
| generator.syn | ranges-09 | 0/0 | full |  |
| coro.generator.class | ranges-09 | 3/4 | partial | Paragraph 3 (specializations model view and input_range) is only recorded as a table of modeled concepts with closure under subsumption; it is not derived from definitions of the concepts, which are owned by [range.view]/[range.refinements], so it is not counted. Concepts and allocator_traits used by the Mandates are parameters (TypeEnv). view_interface base class is not modeled. |
| coro.generator.members | ranges-09 | 12/12 | full | noexcept specifications are not modeled beyond the operations being total and non-throwing in the model. |
| coro.generator.promise | ranges-09 | 22/22 | full | The unspecified awaitable types are modeled by their effects on the machine, not as types with await_ready/await_suspend/await_resume members. Paragraphs 9, 12 and 14 (yield-expression has type void) are captured only as a type-valued function over the overload set. In paragraph 11 the except_ consulted by await_resume is taken to be that of the nested generator's promise. operator new/delete (17-22) are specified on a separate abstract heap and are not threaded through the coroutine machine; allocator behavior is a parameter. |
| coro.generator.iterator | ranges-09 | 10/10 | full | static_cast<reference> is a parameter of deref; the generator object x of the preconditions is identified by its active stack. |
| algorithms | algorithms-01 | 0/0 | none | Clause heading only; no numbered paragraphs. |
| algorithms.general | algorithms-01 | 1/2 | partial | /1 is a descriptive scope statement (the Clause describes components for algorithmic operations on containers and other sequences) with no rule or definition to state; not formalized. /2 and the summary table are captured as data. |
| algorithms.requirements | algorithms-01 | 15/15 | full | All 15 paragraphs have content, with abstractions: /2 models only the function-template vs algorithm-function-object classification, not the full [alg.func.obj] rules; /6-/7 model the predicate call on (const-qualified) dereferenced iterators through an abstract call/boolean-testable interface rather than C++ expression semantics; /8's reference_wrapper remark is a note and is not modeled; /11's `b - a` is specified relationally and computed with a fuel-bounded search. |
| algorithms.parallel | algorithms-01 | 0/0 | none | Subclause heading only; its content is in the nested subclauses. |
| algorithms.parallel.defns | algorithms-01 | 4/5 | partial | /1 is a descriptive scope statement (components for operating on sequences in parallel) and is not formalized. In /3 and /5, 'specified to synchronize' and membership of a function in the four element-access kinds are inputs (Boolean fields), since they depend on the specification of every other library function. |
| algorithms.parallel.user | algorithms-01 | 1/1 | full |  |
| algorithms.parallel.exec | algorithms-01 | 10/10 | full | Executions are modeled abstractly as invocations with thread ids and time intervals; 'unordered fashion' and 'unspecified threads' are captured as the absence of constraints. Forward progress guarantees of [intro.progress] are an enumeration, not a scheduler model; /9 is a predicate on a finite trace of the invoking thread. Deadlock in the notes is illustrated by examples only. |
| algorithms.parallel.exceptions | algorithms-01 | 2/2 | full | Availability of temporary memory is an input; when both the /1 and /2 conditions arise the model lists both prescribed exits without ordering them. |
| algorithms.parallel.overloads | algorithms-01 | 4/4 | full | /2's identity of semantics is stated over an abstract argument/result relation; 'unless otherwise specified' is an explicit override parameter. /3 complexity uses functions of a single input size. |
| execpol | algorithms-01 | 0/0 | none | Subclause heading only; its content is in the nested subclauses. |
| execpol.general | algorithms-01 | 1/1 | full | 'Declared in header <execution>' is not separately modeled; the note on additional policies is modeled by ExecutionPolicy.implDefined. |
| execpol.type | algorithms-01 | 3/3 | full | UnaryTypeTrait is modeled minimally (base characteristic only), not the full [meta.rqmts] requirements. |
| execpol.seq | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.par | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.parunseq | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.unseq | algorithms-01 | 2/2 | full | Class contents are unspecified in the draft; the class is modeled as a distinct implementation-chosen class entity. |
| execpol.objects | algorithms-01 | 1/1 | full | Initializers are unspecified in the draft and not modeled. |
| algorithm.syn | algorithms-02 | 0/0 | full | The subclause has no numbered paragraphs; it is one code block (the <algorithm> synopsis, lines 804-4199). All 644 declarations in it (1 include, 9 class templates, 35 alias templates, 3 exposition-only concepts, 1 exposition-only class, 595 function templates) are modelled as structured signature data with namespace, owning subclause and freestanding annotation, together with the meaning of the freestanding annotations, execution-policy overload classification and a name-resolution/arity check. Not captured: the semantics of each algorithm (Preconditions/Effects/Returns/Complexity), which the draft gives in the later subclauses the synopsis points to, not in this range; the definitions of concepts and templates from other headers, represented only as name/arity/owner tables; 'see below' types are a marker, not resolved; the template parameters at draft line 3111 are separated by a comma the draft omits; the range overload of ranges::search_n at line 1610 is recorded as written (it names an undeclared I) and is the single declaration the scope check rejects. |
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
| string.cons | strings-02 | 36/36 | full | All 36 paragraphs have content. Approximations: allocator-thrown exceptions (bad_alloc) and element-wise construction via allocator_traits are not modeled; iterator-pair and range constructors take the already-traversed character sequence; deduction guides are captured only through their Constraints. |
| string.iterators | strings-02 | 4/4 | full | Iterators are modeled as distances from begin(); iterator category/type aliases are not modeled. |
| string.capacity | strings-02 | 19/20 | partial | Paragraph 11 (Recommended practice for resize_and_overwrite: avoid unnecessary copies/allocations, restore *(p + r) to charT()) is not formalized: it constrains implementation strategy, which the abstract value model cannot express. |
| string.access | strings-02 | 10/10 | full |  |
| string.modifiers | strings-02 | 0/0 | none | Heading only; no paragraphs. |
| string.op.append | strings-02 | 6/6 | full |  |
| string.append | strings-02 | 18/18 | full | Iterator-pair/range arguments are taken as the already-traversed character sequence. |
| string.assign | strings-02 | 17/17 | full | Iterator-pair/range arguments are taken as the already-traversed character sequence. |
| string.insert | strings-02 | 28/28 | full | When both the out_of_range and length_error conditions hold the draft gives no order; the model reports out_of_range. |
| string.erase | strings-02 | 14/14 | full |  |
| string.replace | strings-02 | 26/26 | full |  |
| string.copy | strings-02 | 1/1 | full |  |
| string.swap | strings-02 | 4/4 | full | Paragraph 4 (constant time) is recorded as a complexity-class tag only; no cost model. |
| string.ops | strings-02 | 0/0 | none | Heading only; no paragraphs. |
| string.accessors | strings-02 | 4/4 | full | Paragraph 2 (constant time) is recorded as a complexity-class tag only; pointer identity (to_address(begin())) is modeled as the pointed-to character sequence. |
| string.find | strings-02 | 4/4 | full |  |
| string.substr | strings-02 | 3/3 | full |  |
| string.compare | strings-02 | 13/13 | full | The int result is modeled by its sign (Ordering). |
| string.starts.with | strings-02 | 1/1 | full |  |
| string.ends.with | strings-02 | 1/1 | full |  |
| string.contains | strings-02 | 1/1 | full |  |
| category.numeric | text-02 | 0/0 | none | Subclause title only: no numbered paragraphs in the range. |
| category.numeric.general | text-02 | 2/3 | partial | /3 (iostream extractors and inserters delegate to num_get/num_put) concerns istream/ostream and is not modeled. |
| locale.num.get | text-02 | 0/0 | none | Class synopsis: captured by the structure NumGet ([locale.num.get.general]/1). |
| locale.num.get.general | text-02 | 1/1 | full |  |
| facet.num.get.members | text-02 | 1/1 | full |  |
| facet.num.get.virtuals | text-02 | 9/9 | full | The grammar recognisers (isIntval etc.) are executable but the equivalence of stage 2 with the grammar is not proven. |
| locale.nm.put | text-02 | 0/0 | none | Class synopsis: captured by the structure NumPut ([locale.nm.put.general]/1). |
| locale.nm.put.general | text-02 | 1/1 | full |  |
| facet.num.put.members | text-02 | 1/1 | full |  |
| facet.num.put.virtuals | text-02 | 6/6 | full | Stage 2's grouping is checked by #guard (insertThousands_c_no_grouping proved); the general grouping theorem and the printf float conversions are parameterised by Cprintf. |
| facet.numpunct | text-02 | 0/0 | none | Synopses: captured by Numpunct, numpunct_byname. |
| locale.numpunct | text-02 | 0/0 | none | Synopses: captured by Numpunct. |
| locale.numpunct.general | text-02 | 2/2 | full |  |
| facet.numpunct.members | text-02 | 4/4 | full |  |
| facet.numpunct.virtuals | text-02 | 6/6 | full | The explicit specializations' values are given as numpunctChar; the 'C' locale truth values are implementation-defined parameters of Numpunct. |
| locale.numpunct.byname | text-02 | 0/0 | full |  |
| category.collate | text-02 | 0/0 | none | Subclause title only. |
| locale.collate | text-02 | 0/0 | none | Synopses: captured by Collate. |
| locale.collate.general | text-02 | 2/2 | full |  |
| locale.collate.members | text-02 | 3/3 | full |  |
| locale.collate.virtuals | text-02 | 4/4 | full | Only the char specializations' comparison order (Char.toNat) is given as executable content; transform is axiomatised by transform_consistent/hash_consistent. |
| locale.collate.byname | text-02 | 0/0 | full |  |
| category.time | text-02 | 0/0 | none | Subclause title only. |
| category.time.general | text-02 | 1/1 | full | Captured by the signatures: members take the ios_base, iostate and fill arguments and a ctype. |
| locale.time.get | text-02 | 0/0 | none | Synopses: captured by TimeGet. |
| locale.time.get.general | text-02 | 2/2 | full |  |
| locale.time.get.members | text-02 | 10/10 | full |  |
| locale.time.get.virtuals | text-02 | 8/15 | partial | Paragraphs on the required formats of do_get_weekday/do_get_monthname (names and abbreviations), do_get_time (the 24-hour and 12-hour forms) and the C-locale dependence of do_get are represented only by the signatures of TimeGet; the exact strftime-recognised inputs of do_get are implementation-defined and left as parameters. |
| locale.time.get.byname | text-02 | 0/0 | full |  |
| locale.time.put | text-02 | 0/0 | none | Synopses: captured by TimePut. |
| locale.time.put.general | text-02 | 0/0 | none | No numbered paragraphs. |
| locale.time.put.members | text-02 | 4/4 | full |  |
| locale.time.put.virtuals | text-02 | 3/3 | full | The strftime conversion specifiers themselves are an explicit parameter (StrftimeSpec) since they are defined by the C standard. |
| locale.time.put.byname | text-02 | 0/0 | full |  |
| category.monetary | text-02 | 0/0 | none | Subclause title only. |
| category.monetary.general | text-02 | 2/2 | full |  |
| locale.money.get | text-02 | 0/0 | none | Synopses: captured by MoneyGet. |
| locale.money.get.general | text-02 | 0/0 | none | No numbered paragraphs. |
| locale.money.get.members | text-02 | 1/1 | full |  |
| locale.money.get.virtuals | text-02 | 5/5 | full | The optional symbol rule 'consumed only if other characters are needed to complete the format' is approximated by consuming the pending symbol at the end of the parse. |
| locale.money.put | text-02 | 0/0 | none | Synopses: captured by MoneyPut. |
| locale.money.put.general | text-02 | 0/0 | none | No numbered paragraphs. |
| locale.money.put.members | text-02 | 1/1 | full |  |
| locale.money.put.virtuals | text-02 | 3/3 | full | sprintf("%.0Lf") is modeled by the decimal digits of the integer units; non-integral long double values are not modeled. |
| locale.moneypunct | text-02 | 0/0 | none | Synopses: captured by Moneypunct. |
| locale.moneypunct.general | text-02 | 4/4 | full |  |
| locale.moneypunct.members | text-02 | 1/1 | full |  |
| locale.moneypunct.virtuals | text-02 | 7/7 | full | Values of the required specializations other than the patterns are implementation-defined and are fields of Moneypunct. |
| locale.moneypunct.byname | text-02 | 0/0 | full |  |
| category.messages | text-02 | 0/0 | none | Subclause title only. |
| category.messages.general | text-02 | 1/1 | full |  |
| locale.messages | text-02 | 0/0 | none | Synopses: captured by Messages. |
| locale.messages.general | text-02 | 1/1 | full |  |
| locale.messages.members | text-02 | 3/3 | full |  |
| locale.messages.virtuals | text-02 | 8/8 | full | The mappings from name to catalog and from (set, msgid) to message are explicit parameters. |
| locale.messages.byname | text-02 | 0/0 | full |  |
| re.syn | text-05 | 0/0 | full | No \pnum. Alias declarations and the class/operator signatures of this unit are modeled; the declarations of regex_match, regex_search, regex_replace, regex_iterator and regex_token_iterator belong to later subclauses ([re.alg], [re.iter]) outside this unit and are not declared here. |
| re.const | text-05 | 0/0 | none | Parent subclause with no text of its own; content is in its children. |
| re.const.general | text-05 | 1/1 | full |  |
| re.synopt | text-05 | 1/1 | full | The grammars themselves (ECMA-262, POSIX BRE/ERE, awk, grep, egrep) are named, not defined; their effects on matching are parameters of the engine. |
| re.matchflag | text-05 | 1/1 | full | Flag effects are modeled as predicates/functions over candidate matches; the matching algorithm they constrain is in [re.alg], outside this unit. |
| re.err | text-05 | 1/1 | full |  |
| re.badexp | text-05 | 3/3 | full |  |
| re.traits | text-05 | 18/18 | full | The locale facets (ctype, collate) and the implementation's class-name/collating-name tables are explicit parameters with the draft's constraints as fields; /7's typeid-based check for the standard collate_byname facet is a Boolean parameter of the facet model. |
| re.regex | text-05 | 0/0 | none | Parent subclause with no text of its own; content is in its children. |
| re.regex.general | text-05 | 3/3 | full | The internal representation and the grammar-specific conversion ([re.grammar]) are parameters (RegexEngine). |
| re.regex.construct | text-05 | 18/18 | full | Validity of a regular expression is delegated to the engine parameter; the moved-from state is an unspecified parameter. |
| re.regex.assign | text-05 | 15/15 | full |  |
| re.regex.operations | text-05 | 2/2 | full |  |
| re.regex.locale | text-05 | 2/2 | full |  |
| re.regex.swap | text-05 | 3/3 | full |  |
| re.regex.nonmemb | text-05 | 1/1 | full |  |
| re.submatch | text-05 | 0/0 | none | Parent subclause with no text of its own; content is in its children. |
| re.submatch.general | text-05 | 1/1 | full |  |
| re.submatch.members | text-05 | 10/10 | full | /8 (Cpp17Swappable) and /10 (is_nothrow_swappable_v) are carried as Boolean properties of the iterator type supplied by the caller, since iterator types are modeled only as positions in a sequence. |
| re.submatch.op | text-05 | 10/10 | full | The int returned by compare is represented by its sign; ostream insertion is parameterized by the stream's string inserter (formatting/width from [string.io] not modeled). |
| re.results | text-05 | 0/0 | none | Parent subclause with no text of its own; content is in its children. |
| re.results.general | text-05 | 3/4 | partial | /2 is only partially captured: the const sequence-container view (elements, size, empty, begin/end, operator[], get_allocator, copy/move assignment with allocator propagation) is modeled, but the full allocator-aware container and sequence container requirement tables of [container.alloc.reqmts]/[sequence.reqmts] are not restated or proved. |
| re.results.const | text-05 | 10/10 | full | Moved-from state is an unspecified parameter. |
| re.results.state | text-05 | 1/1 | full |  |
| re.results.size | text-05 | 3/3 | full | How regex_match/regex_search establish the state is in [re.alg]; modeled here by the constructors ofMatch/ofNoMatch. |
| re.results.acc | text-05 | 14/14 | full | const_iterator (implementation-defined) is modeled as an index. |
| re.results.form | text-05 | 10/10 | full | The ECMA-262 15.5.4.11 and POSIX sed replacement rules are transcribed as executable functions; references beyond the last sub-expression (implementation-defined/undefined there) are a parameter. Output iterators are modeled as the list of characters written. |
| re.results.all | text-05 | 1/1 | full |  |
| re.results.swap | text-05 | 4/4 | full |  |
| re.results.nonmember | text-05 | 1/1 | full | 'returns true only if' is read as 'if and only if'. |
| re.alg | text-06 | 0/0 | none | Heading only (no numbered paragraphs); its content is the subclauses re.except, re.alg.match, re.alg.search, re.alg.replace. |
| re.except | text-06 | 1/1 | full |  |
| re.alg.match | text-06 | 7/8 | partial | Paragraph 1 (the BidirectionalIterator concept expectation) is not modelled as a concept constraint: the character sequence is abstracted to a list and the match engine is the `Matcher` oracle. The table of /4 is `MatchEffects`; the unspecified effect on `m` when returning false (/3) is only constrained by ready/size/empty as the draft states. |
| re.alg.search | text-06 | 7/8 | partial | Paragraph 1 (the BidirectionalIterator concept expectation) is not modelled as a concept constraint; the sequence is a list and the engine is the `Matcher` oracle. |
| re.alg.replace | text-06 | 6/6 | full | `m.format(out, fmt, flags)` is left abstract as a `Formatter` (the format specification is [re.format], outside this unit); the output is modeled as the list of characters written through `out`. |
| re.iter | text-06 | 0/0 | none | Heading only (no numbered paragraphs); its content is re.regiter and re.tokiter. |
| re.regiter | text-06 | 0/0 | full | Heading with the class synopsis; the synopsis types are the `RegexIter` inductive and its members below. |
| re.regiter.general | text-06 | 2/2 | full | The iterator/customization-point and ctype requirements of /1 are represented only by `iteratorConcept`/`valueType` (the iterator concepts themselves are owned by [iterator.concepts]). |
| re.regiter.cnstr | text-06 | 2/2 | full |  |
| re.regiter.comp | text-06 | 1/1 | full |  |
| re.regiter.deref | text-06 | 2/2 | full |  |
| re.regiter.incr | text-06 | 8/8 | full | The equality operator on `value_type`/`match_results` used for the `start == last` comparison of /3 is left abstract (the `continueFrom` search and the `holdsZeroLengthMatch` case split model the algorithm). |
| re.tokiter | text-06 | 0/0 | full | Heading with the class synopsis; the synopsis types are the `TokIter` inductive and its members below. |
| re.tokiter.general | text-06 | 8/9 | partial | The notes and examples of /1–/9 (the end-of-sequence and suffix iterator examples) are not turned into executable checks: the match engine is an oracle, so no concrete example can be evaluated. |
| re.tokiter.cnstr | text-06 | 4/4 | full |  |
| re.tokiter.comp | text-06 | 1/1 | full |  |
| re.tokiter.deref | text-06 | 2/2 | full |  |
| re.tokiter.incr | text-06 | 7/7 | full |  |
| re.grammar | text-06 | 13/14 | partial | Paragraph 6 (POSIX equivalence remark) has no formal content. The ECMA-262 base grammar itself is not formalized (only the modifications); the error code thrown for invalid names is not specified by the draft and is modeled as `error_ctype`/`error_collate`; the largest code unit value of a `UnicodeEscapeSequence` is modeled as 0x10FFFF for `charT = char32_t`. |
| text.c.strings | text-06 | 0/0 | full | Heading only (no numbered paragraphs). |
| cctype.syn | text-06 | 1/1 | full | The ISO C 7.4 semantics are a parameter (`CctypeSemantics`), as the draft delegates them to the C standard. |
| cwctype.syn | text-06 | 1/1 | full | The ISO C 7.32 semantics and the values of `wint_t`, `wctrans_t`, `wctype_t` and `WEOF` are parameters (`CwctypeSemantics`). |
| cwchar.syn | text-06 | 2/2 | full | Variadic parameters are recorded by a flag rather than modelled; the ISO C 7.31 semantics are a parameter (`CwcharSemantics`). |
| cuchar.syn | text-06 | 1/1 | full | The ISO C 7.30 semantics are a parameter (`MbWcsSemantics`). |
| c.mb.wcs | text-06 | 6/6 | full | The C standard library semantics of every function (/2, /3, /4, /5 Effects) are a parameter (`MbWcsSemantics`); the data-race remarks are formalized as the `MayIntroduceDataRace` relation on pairs of calls. |
| numerics | numerics-01 | 0/0 | none | Clause heading only; no paragraphs or entities of its own. |
| numerics.general | numerics-01 | 1/2 | partial | /1 is an introductory sentence with no formalizable content. |
| numeric.requirements | numerics-01 | 4/4 | full |  |
| cfenv | numerics-01 | 0/0 | none | Subclause heading only; content is in cfenv.syn and cfenv.thread. |
| cfenv.syn | numerics-01 | 1/1 | full | Semantics of the functions are delegated to ISO C 7.6 and appear as the parameter structure CfenvSemantics with a few of its laws, not the full C specification. |
| cfenv.thread | numerics-01 | 2/2 | full |  |
| complex.numbers | numerics-01 | 0/0 | none | Subclause heading only. |
| complex.numbers.general | numerics-01 | 3/4 | partial | /1 is an introductory sentence with no formalizable content. |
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
| rand.general | numerics-01 | 3/5 | partial | /1 is introductory. /4 (calculations use mathematical real numbers) is a convention: integer calculations use Nat, but no real-number type is available without Mathlib, so it is not captured as a declaration. |
| rand.synopsis | numerics-01 | 0/0 | full |  |
| rand.req | numerics-01 | 0/0 | full | Subclause heading only. |
| rand.req.genl | numerics-01 | 3/3 | full | Whether a type meets the seed sequence / URBG / engine requirements is a parameter (RandTypeFacts) at the type level; the semantic requirements are the structures SeedSeq, URBG, Engine. |
| rand.req.seedseq | numerics-01 | 2/2 | full | Iterator ranges are modeled as the lists they denote; "depends on some or all of the bits" is captured only as functional dependence. |
| rand.req.urng | numerics-01 | 3/3 | full | "(ideally) equal probability" of results is a statistical property and is not captured. |
| rand.req.eng | numerics-01 | 17/17 | full | charT/traits/locale of streams are abstract parameters; the decimal round-trip of the textual representation is a hypothesis of Engine.extract_insert (checked on samples), not proved. |
| rand.req.adapt | numerics-01 | 10/10 | full | "Complexity shall not exceed that of the base engine" is stated per function as Adaptor.ComplexityNotExceeding rather than enforced for every member. |
| rand.req.dist | numerics-01 | 19/20 | partial | /1: that the returned values are distributed according to the associated probability function p(z) or P(z_i) (and the corresponding table rows d(g), d(g,p)) is a statistical property; only the probability function as data, the bounds, determinism and invocation-count complexity are captured. |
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
| rand.device | numerics-02 | 6/7 | partial | /6: only the range [min(), max()] and nondeterminism (operator() as a relation) are captured; 'uniformly distributed' is a probabilistic statement and is not formalized (no probability theory without Mathlib). entropy() is modelled as an exact rational rather than a double. |
| rand.util | numerics-02 | 0/0 | none | No numbered paragraphs (heading only). |
| rand.util.seedseq | numerics-02 | 16/16 | full | Cpp17 iterator requirements (/5, /8, /14) are owned by [iterator.cpp17] and modelled by a minimal local IteratorCategory. |
| rand.util.canonical | numerics-02 | 6/7 | partial | /6 is a note about the distribution of results ('as uniformly as possible'), a probabilistic statement that is not formalized. The result is modelled as an exact fraction (numerator, r^d) rather than a RealType value. |
| numarray | numerics-04 | 0/0 | none | Heading only (no paragraphs). |
| valarray.syn | numerics-04 | 6/6 | full | /2 'free of certain forms of aliasing' is captured only as address disjointness (Store.Addresses.noAlias); /3 'all const member functions are applicable to the replacement type' is modelled by a conversion to Valarray rather than member-by-member; bad_alloc (/6) is modelled as a permitted completion, not as an exception object. |
| template.valarray | numerics-04 | 0/0 | full | Heading only (no paragraphs). |
| template.valarray.overview | numerics-04 | 1/1 | full | The class synopsis is not reproduced as one table: each member is specified individually; the remark about computed-index idioms is informal. |
| valarray.cons | numerics-04 | 11/11 | full | The destructor's optional return of memory is not modelled; exceptions thrown by element constructors are not modelled. |
| valarray.assign | numerics-04 | 11/11 | full | Value of a moved-from array is left unconstrained as in the draft. |
| valarray.access | numerics-04 | 5/5 | full | Addresses are abstract natural numbers in units of sizeof(T). |
| valarray.sub | numerics-04 | 9/9 | full | The draft does not say what happens when the argument array has fewer elements than are selected; the model leaves surplus selected elements unchanged. |
| valarray.unary | numerics-04 | 2/2 | full |  |
| valarray.cassign | numerics-04 | 9/9 | full |  |
| valarray.range | numerics-04 | 3/4 | partial | /1: the Cpp17RandomAccessIterator and contiguous_iterator requirements are owned by [iterator.requirements]; they are only recorded as flags plus advance/distance on positions, not formalized in full, so /1 is not counted. |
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
| simd.general | numerics-07 | 8/9 | partial | Paragraph 1 (scope statement and note) has no formal content. Paragraph 4 (enabled/disabled) is a parameter of SimdImpl since the rules are in [simd.overview]/[simd.mask.overview]; value-preserving (paragraph 8) is given generically and decided only for integer types (floating-point value sets are not modelled). |
| simd.expos | numerics-07 | 0/0 | full | No numbered paragraphs; the synopsis concepts are formalized. static_cast validity, decltype(x + x) and default-constructibility are delegated to SimdImpl fields; the flag types are only enumerated (specified in [simd.flags]). |
| simd.expos.defn | numerics-07 | 8/8 | full | Paragraphs 6-7 (deduced-vec-t = decltype(x + x)) delegate overload resolution to SimdImpl.plusResult. |
| simd.expos.abi | numerics-07 | 5/6 | partial | Paragraph 2 consists only of a note and has no declaration. 'ABI tag' (paragraph 1) is an abstract predicate on implementation-provided types; binary representation is not modelled. |
| simd.mask.class | numerics-10 | 0/0 | none | Heading only; no paragraphs. |
| simd.mask.overview | numerics-10 | 2/2 | full | Synopsis is data (MemberDecl rows); parameter/return types of each member are carried by the per-member specifications rather than the table. /2 is recommended practice: modelled as a predicate over an implementation-defined set of native vector types. |
| simd.mask.ctor | numerics-10 | 8/8 | full |  |
| simd.mask.subscr | numerics-10 | 4/4 | full | permute ([simd.permute.dynamic]) is given a minimal local definition. |
| simd.mask.unary | numerics-10 | 3/3 | full | Result elements of +, -, ~ are mathematical integers; that the returned basic_vec specialization is enabled is not modelled (basic_vec enablement is owned by [simd.overview]). |
| simd.mask.conv | numerics-10 | 7/7 | full | Elements of the converted basic_vec<U, A> are the integer values 0/1 for every U (floating-point U not distinguished). |
| simd.mask.nonmembers | numerics-10 | 0/0 | none | Heading only; no paragraphs. |
| simd.mask.binary | numerics-10 | 2/2 | full |  |
| simd.mask.cassign | numerics-10 | 3/3 | full |  |
| simd.mask.comparison | numerics-10 | 2/2 | full |  |
| simd.mask.cond | numerics-10 | 4/4 | full |  |
| simd.mask.reductions | numerics-10 | 12/12 | full | Return values of simd-size-type are natural numbers (the signed type's width is not modelled). |
| numerics.c | numerics-10 | 0/0 | none | Heading only; no paragraphs. |
| stdckdint.h.syn | numerics-10 | 1/1 | full | The single paragraph is a cross-reference to ISO C 7.20; the synopsis (macro and three function templates) is what is formalized. |
| numerics.c.ckdint | numerics-10 | 2/2 | full | The ISO C 7.20 semantics are written out directly (exact result, wrap to type1, overflow flag) instead of being an abstract parameter; bit-precise and enumeration operand exclusions of ISO C are not modelled beyond the Mandates. |
| time.parse | time-06 | 17/17 | full | The parser models one locale (names, AM/PM, date/time representations, alternative numbers) as a parameter; %S with a precision not convertible to seconds takes its width from an implementation parameter (ParseImpl.secondsWidth); ISO week-calendar composition (%G/%V/%u) and the derivation of a time_point or calendar value from the collected fields are not computed (fields are collected and checked for completeness/range, not converted into a chrono value); the locale-delegated flags are expanded a bounded number of rounds (localeDepth) instead of via a real strftime. |
| time.hash | time-06 | 5/5 | full |  |
| ctime.syn | time-06 | 2/2 | full | clock_t/time_t and the struct definitions are taken from the C standard library (C23 7.29) and are only named, not modelled; the optional macros' values are the C standard's. |
| input.output | iostreams-01 | 0/0 | none | Clause heading only; no numbered paragraphs. |
| input.output.general | iostreams-01 | 2/2 | full |  |
| iostreams.requirements | iostreams-01 | 0/0 | none | Section heading only: no numbered paragraphs of its own; its content is the subclauses below. |
| iostream.limits.imbue | iostreams-01 | 1/1 | full |  |
| stream.types | iostreams-01 | 2/2 | full |  |
| iostreams.limits.pos | iostreams-01 | 3/3 | full |  |
| iostreams.threadsafety | iostreams-01 | 2/2 | full |  |
| iostream.forward | iostreams-01 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| iosfwd.syn | iostreams-01 | 1/1 | full |  |
| iostream.forward.overview | iostreams-01 | 9/9 | full | /8 (the note on the apparent circularity between streampos and char_traits<char>) is captured as the absence of a cycle in the pos_type graph plus the 'implementation may substitute equivalent types' permission; the example of /7 is captured by posAliases. |
| iostream.objects | iostreams-01 | 0/0 | none | Section heading only: no numbered paragraphs of its own. |
| iostream.syn | iostreams-01 | 0/0 | full | Synopsis only; the includes and the eight extern declarations are data, checked against the draft. |
| iostream.objects.overview | iostreams-01 | 7/7 | full | /6: the C standard library semantics of mixing wide and narrow operations on a FILE is a parameter (MixingSemantics / CMixing), not derived from the C standard. /7: 'synchronized' and the formatted/unformatted input and output functions of [istream]/[ostream] are parameters of StandardStreamConcurrency. |
| narrow.stream.objects | iostreams-01 | 6/6 | full | The 'otherwise the same as required for basic_ios<char>::init' clause is modelled by taking the state established by init as a parameter (InitSpec). |
| wide.stream.objects | iostreams-01 | 6/6 | full | As for the narrow objects, the basic_ios<wchar_t>::init state is a parameter (InitSpec). |
| span.streams | iostreams-07 | 0/0 | none | Section heading only ([span.streams.overview] holds its note). |
| span.streams.overview | iostreams-07 | 1/1 | full |  |
| spanstream.syn | iostreams-07 | 0/0 | full | Header synopsis: no numbered paragraphs; the declaration list (4 class templates, 4 swap functions, 8 aliases) is data. |
| spanbuf | iostreams-07 | 0/0 | none | Section heading only. |
| spanbuf.general | iostreams-07 | 2/2 | full | The exposition-only `mode` and `buf` are the `mode`/`buf` fields of `SpanBuf`. |
| spanbuf.cons | iostreams-07 | 3/3 | full | Whether the move source is empty is implementation-defined: modelled by the `emptied` Boolean parameter of `moveConstructModel`. |
| spanbuf.assign | iostreams-07 | 3/3 | full |  |
| spanbuf.members | iostreams-07 | 3/3 | full |  |
| spanbuf.virtuals | iostreams-07 | 8/8 | full | `imbue` ([spanbuf.virtuals]/9: does nothing) is not modelled as a separate declaration. |
| ispanstream | iostreams-07 | 0/0 | none | Section heading only. |
| ispanstream.general | iostreams-07 | 1/1 | full | The note on string literals (the terminating '\0' is included) is checked by a `#guard` on `SpanStream.construct`. |
| ispanstream.cons | iostreams-07 | 4/4 | full | The `ROS&&` constraints (borrowed_range, convertibility) are recorded as `RosConstraints`, not derived from a range/concept model. |
| ispanstream.swap | iostreams-07 | 2/2 | full |  |
| ispanstream.members | iostreams-07 | 5/5 | full |  |
| ospanstream | iostreams-07 | 0/0 | none | Section heading only. |
| ospanstream.general | iostreams-07 | 0/0 | full |  |
| ospanstream.cons | iostreams-07 | 2/2 | full |  |
| ospanstream.swap | iostreams-07 | 2/2 | full |  |
| ospanstream.members | iostreams-07 | 3/3 | full |  |
| spanstream | iostreams-07 | 0/0 | none | Section heading only. |
| spanstream.general | iostreams-07 | 0/0 | full |  |
| spanstream.cons | iostreams-07 | 2/2 | full |  |
| spanstream.swap | iostreams-07 | 2/2 | full |  |
| spanstream.members | iostreams-07 | 3/3 | full |  |
| file.streams | iostreams-07 | 0/0 | none | Section heading only. |
| fstream.syn | iostreams-07 | 2/3 | partial | /1 (purpose of the header) is introductory prose; /2 (declaration list) and /3 (wide-system-only overloads) are formalized. |
| file.native | iostreams-07 | 2/2 | full | Trivial copyability and `semiregular` modelling are represented by the `copy` operation with a copy-equality law for the two instances; they are not derived from a type model. |
| filebuf | iostreams-07 | 0/0 | none | Section heading only. |
| filebuf.general | iostreams-07 | 6/7 | partial | /2 (the C `FILE` restrictions: no reading unless open for reading, no writing unless open for writing, one joint file position) is inherited by reference and not modelled as a separate declaration; the joint position is implicit in the single `file` handle. |
| filebuf.cons | iostreams-07 | 4/5 | partial | The destructor (calls `close()`, see `Filebuf.closeWith`) and the move constructor are declared without a paragraph of their own; the move constructor's content is a modelling choice (`rhs` left closed). |
| filebuf.assign | iostreams-07 | 4/4 | full |  |
| filebuf.members | iostreams-07 | 12/12 | full | Table [filebuf.open.modes] is `openModeTable`; `open()` calls `clear()` on the base class on success ([filebuf.members]/2), which is not modelled here (the buffer has no `basic_ios` state). Exceptions are modelled by the `CloseOutcome.rethrow` outcome of `close()` only. |
| filebuf.virtuals | iostreams-07 | 22/22 | full | `underflow`/`overflow` are driven by a `Codecvt` parameter (the facet) and a `CStdio` parameter; `updateOutput`, `writeUnshift`, `updateInput`, `mkPos`, `fsetpos` and the `prim` of `close()` are parameters of `seekoff`/`seekpos`/`close`. The position recovery requirement of /2 is stated as one `posOf` position per converted character. Implementation-defined `sync` with a get area is `BehaviorClass.implementationDefined`. The observable checkpoint of /5 is recorded as `observableCheckpoint`, not derived from [intro.abstract]. |
| ifstream | iostreams-07 | 0/0 | none | Section heading only. |
| ifstream.general | iostreams-07 | 1/1 | full |  |
| ifstream.cons | iostreams-07 | 6/6 | full | The `filesystem::path` overloads (/3, /5) are covered by `FileName.toCstr` in `Filebuf.openWithString` and the `bufferMode` identification; `setstate(failbit)` is modelled by `IosState.setstate`. |
| ifstream.swap | iostreams-07 | 2/2 | full |  |
| ifstream.members | iostreams-07 | 6/6 | full |  |
| ofstream | iostreams-07 | 0/0 | none | Section heading only. |
| ofstream.general | iostreams-07 | 1/1 | full |  |
| ofstream.cons | iostreams-07 | 6/6 | full | The `filesystem::path` overloads (/3, /5) are covered by `FileName.toCstr` in `Filebuf.openWithString`. |
| ofstream.swap | iostreams-07 | 2/2 | full |  |
| ofstream.members | iostreams-07 | 6/6 | full |  |
| fstream | iostreams-07 | 0/0 | none | Section heading only. |
| fstream.general | iostreams-07 | 1/1 | full |  |
| fstream.cons | iostreams-07 | 6/6 | full | The `filesystem::path` overloads (/3, /5) are covered by `FileName.toCstr` in `Filebuf.openWithString`. |
| fstream.swap | iostreams-07 | 2/2 | full |  |
| fstream.members | iostreams-07 | 6/6 | full |  |
| syncstream | iostreams-08 | 0/0 | full |  |
| syncstream.syn | iostreams-08 | 1/1 | full |  |
| syncstream.syncbuf | iostreams-08 | 0/0 | none | Clause heading only; the overview paragraph describing the class is [syncstream.syncbuf.overview]/2. |
| syncstream.syncbuf.overview | iostreams-08 | 1/1 | full |  |
| syncstream.syncbuf.cons | iostreams-08 | 7/8 | partial | /4 (remarks: a copy of the allocator is used to allocate memory for the internal buffers) is only reflected by the stored `alloc` field; the allocation of internal buffers during output is not modeled. |
| syncstream.syncbuf.assign | iostreams-08 | 6/6 | full |  |
| syncstream.syncbuf.members | iostreams-08 | 7/8 | partial | /5 (remarks: may call member functions of the wrapped buffer while holding a lock uniquely associated with it) is modeled only through the nondeterministic `EmitEnv` (mutex construction failure, wrapped member functions throwing); the lock itself is not modeled. |
| syncstream.syncbuf.virtuals | iostreams-08 | 2/2 | full |  |
| syncstream.syncbuf.special | iostreams-08 | 1/1 | full |  |
| syncstream.osyncstream | iostreams-08 | 0/0 | none | Clause heading only. |
| syncstream.osyncstream.overview | iostreams-08 | 3/3 | full |  |
| syncstream.osyncstream.cons | iostreams-08 | 5/5 | full |  |
| syncstream.osyncstream.members | iostreams-08 | 5/5 | full |  |
| filesystems | iostreams-08 | 0/0 | full | Clause heading only. |
| fs.general | iostreams-08 | 5/5 | full |  |
| fs.conformance | iostreams-08 | 0/0 | none | Clause heading only. |
| fs.conformance.general | iostreams-08 | 1/1 | full |  |
| fs.conform.9945 | iostreams-08 | 3/3 | full |  |
| fs.conform.os | iostreams-08 | 2/2 | full |  |
| fs.race.behavior | iostreams-08 | 2/2 | full |  |
| fs.req | iostreams-08 | 5/5 | full |  |
| fs.filesystem.syn | iostreams-08 | 1/1 | full | The synopsis is listed as signatures; the entities themselves (path, filesystem_error, directory iterators, enumerations, operations) are specified in later units. formatter<filesystem::path, charT> and hash<filesystem::path> are only listed. |
| fs.err.report | iostreams-08 | 3/3 | full |  |
| fs.class.directory.entry | iostreams-10 | 0/0 | full | Clause heading only: the class itself is modeled by `DirectoryEntry` under [fs.class.directory.entry.general]. |
| fs.class.directory.entry.general | iostreams-10 | 3/4 | partial | /3 (note: directory_iterator may cache attributes without calling refresh) and /4 (example about cached last write times) are non-normative; the caching mechanism they illustrate is modeled by `Cache`, `DirectoryEntry.cached` and `Cache.merge`. |
| fs.dir.entry.cons | iostreams-10 | 3/3 | full |  |
| fs.dir.entry.mods | iostreams-10 | 7/7 | full | On an error the draft leaves the cached attribute values unspecified; the model stores the attributes queried before the first error (`refreshGo_spec`), which is one permitted outcome. /7 (directory_iterator shall not call refresh) is captured structurally: directory iterators build entries with `DirectoryEntry.cached` and never call `refreshGo`. |
| fs.dir.entry.obs | iostreams-10 | 32/32 | full | The error-free observers are modeled as the error-code observers composed with the shared `reportAsException` of [fs.err.report] (so every Throws paragraph is covered by the same throwing-mode theorem); the file-system functions themselves (`file_size`, `status`, ...) are parameters of `Ctx` owned by [fs.op.funcs]. |
| fs.dir.entry.io | iostreams-10 | 1/1 | full | The `operator<<` for `path` ([fs.path.io]) is a parameter `Ostream.insertPath`; only the delegation of [fs.dir.entry.io] is modeled. |
| fs.class.directory.iterator | iostreams-10 | 0/0 | full | Clause heading only: the class itself is modeled by `DirectoryIterator` under [fs.class.directory.iterator.general]. |
| fs.class.directory.iterator.general | iostreams-10 | 9/11 | partial | /8 (order of entries is unspecified) is an explicit parameter: the order is whatever the implementation's directory listing (`Ctx.readdir`) yields. /10 and /11 are notes (non-existent paths through symbolic links; files added or removed during iteration) and are not modeled. |
| fs.dir.itr.members | iostreams-10 | 11/11 | full | The copy/move constructors and destructor have no paragraphs of their own (synopsis only); copy is modeled and the move constructor shares the copy model. |
| fs.dir.itr.nonmembers | iostreams-10 | 2/3 | partial | /1 only states that these functions enable range-based for; it has no separate requirement beyond `begin`/`end`. |
| fs.class.rec.dir.itr | iostreams-10 | 0/0 | full | Clause heading only: the class itself is modeled by `RecursiveDirectoryIterator` under [fs.class.rec.dir.itr.general]. |
| fs.class.rec.dir.itr.general | iostreams-10 | 2/4 | partial | /2 (undefined behavior when `options`, `depth`, `recursion_pending`, `pop` or `disable_recursion_pending` is called on a non-dereferenceable iterator) is not modeled as a precondition: the functions are total on the model and only their values on dereferenceable iterators are specified. /4 (note: cycles make the end iterator unreachable) is non-normative and not modeled. |
| fs.rec.dir.itr.members | iostreams-10 | 25/28 | partial | /5, /6 (notes) and /29 (note) are non-normative. /26 (remarks: copies of the previous value of *this need no longer be dereferenceable or comparable) is a library fact about iterator invalidation that the functional model does not express. The copy/move constructors have no paragraphs of their own (synopsis only) and are modeled by `copy`. `follow_directory_symlink` is stored in `options` but no example directory cycle is exercised. |
| fs.rec.dir.itr.nonmembers | iostreams-10 | 2/3 | partial | /1 only states that these functions enable range-based for; it has no separate requirement beyond `begin`/`end`. |
| thread | threads-01 | 0/0 | none |  |
| thread.general | threads-01 | 1/1 | full |  |
| thread.req | threads-01 | 0/0 | none |  |
| thread.req.paramname | threads-01 | 1/1 | full |  |
| thread.req.exception | threads-01 | 2/2 | full |  |
| thread.req.native | threads-01 | 1/1 | full |  |
| thread.req.timing | threads-01 | 8/8 | full |  |
| thread.req.lockable | threads-01 | 0/0 | none |  |
| thread.req.lockable.general | threads-01 | 4/4 | full |  |
| thread.req.lockable.basic | threads-01 | 5/5 | full |  |
| thread.req.lockable.req | threads-01 | 4/4 | full |  |
| thread.req.lockable.timed | threads-01 | 7/7 | full |  |
| thread.req.lockable.shared | threads-01 | 7/7 | full |  |
| thread.req.lockable.shared.timed | threads-01 | 5/5 | full |  |
| thread.stoptoken | threads-01 | 0/0 | none |  |
| thread.stoptoken.intro | threads-01 | 6/6 | full |  |
| thread.stoptoken.syn | threads-01 | 0/0 | full |  |
| stoptoken.concepts | threads-01 | 12/12 | full | Exposition-only concepts are modeled as Lean classes with wrapper projections; the synopsis and the grammar of `stoppable-callback-for` are transcribed as Boolean syntax requirements over the type-trait oracle. |
| stoptoken | threads-01 | 0/0 | none |  |
| stoptoken.general | threads-01 | 2/2 | full |  |
| stoptoken.mem | threads-01 | 3/3 | full |  |
| stopsource | threads-01 | 0/0 | none |  |
| stopsource.general | threads-01 | 2/2 | full |  |
| stopsource.cons | threads-01 | 3/3 | full | The deleted move constructor is captured only through the copyable oracle; allocation failure is a Boolean parameter. |
| stopsource.mem | threads-01 | 5/5 | full |  |
| stopcallback | threads-01 | 0/0 | none |  |
| stopcallback.general | threads-01 | 3/3 | full |  |
| stopcallback.cons | threads-01 | 3/3 | full | The constructor is modeled on an abstract stop state store; whether a callback is invoked immediately depends on the stop state, which is a parameter. |
| stoptoken.never | threads-01 | 1/1 | full |  |
| stoptoken.inplace | threads-01 | 0/0 | none |  |
| stoptoken.inplace.general | threads-01 | 1/1 | full |  |
| stoptoken.inplace.mem | threads-01 | 5/5 | full | The lifetime notes (undefined / implementation-defined behavior after the destructor starts) are classified as BehaviorClass values parameterized by the happens-before fact, not derived from an object-lifetime model. |
| stopsource.inplace | threads-01 | 0/0 | none |  |
| stopsource.inplace.general | threads-01 | 1/1 | full |  |
| stopsource.inplace.cons | threads-01 | 2/2 | full | The deleted copy/move members of the synopsis are captured by the sole-owner reading; no separate Requirement is stated for them. |
| stopsource.inplace.mem | threads-01 | 4/4 | full |  |
| stopcallback.inplace | threads-01 | 0/0 | none |  |
| stopcallback.inplace.general | threads-01 | 2/2 | full |  |
| stopcallback.inplace.cons | threads-01 | 3/3 | full |  |
| thread.threads | threads-01 | 0/0 | none |  |
| thread.threads.general | threads-01 | 0/1 | partial | Paragraph 1 is introductory prose (components to create and manage threads) with a note on intended one-to-one mapping to operating system threads; neither states a rule that can be given content beyond the synopsis and class models. |
| thread.syn | threads-01 | 0/0 | full |  |
| thread.thread.class | threads-01 | 0/0 | none |  |
| thread.thread.class.general | threads-01 | 1/1 | full |  |
| thread.attributes | threads-01 | 0/0 | none |  |
| thread.attributes.general | threads-01 | 3/3 | full | Paragraph 3 ("may affect the new thread's behavior") is captured only as the classification implementation-defined; no model of the new thread's behavior under attributes exists. |
| thread.attributes.hint | threads-01 | 2/2 | full | The two recommended practices are parameterized by an implementation predicate (whether the name is stored) and by the character encoding function. |
| thread.attributes.size | threads-01 | 4/4 | full | The adjustment of the stack size (paragraph 2) is an unconstrained implementation parameter. |
| thread.thread.id | threads-01 | 13/14 | partial | The note in paragraph 4 (relational operators allow use as keys in associative containers) is not formalized; the permission in paragraph 3 to reuse ids of terminated threads is not modeled. |
| thread.thread.constr | threads-01 | 11/11 | full | The argument pack split (Attrs/F/FArgs) and the Constraints/Mandates are stated over the type-trait oracle; the new thread's invocation is modeled as an arbitrary function; `terminate` on uncaught exception is a Boolean classification. |
| thread.thread.destr | threads-01 | 1/1 | full |  |
| thread.thread.assign | threads-01 | 3/3 | full |  |
| thread.thread.member | threads-01 | 12/12 | full | Error-condition detection (deadlock, validity) is an explicit detection parameter; the blocking itself is not modeled as time. |
| thread.thread.static | threads-01 | 1/1 | full | The note (value is only a hint) is a parameterized recommendation. |
| thread.thread.algorithm | threads-01 | 1/1 | full |  |
| thread.jthread.class | threads-01 | 0/0 | none |  |
| thread.jthread.class.general | threads-01 | 1/1 | full |  |
| thread.jthread.cons | threads-01 | 15/15 | full | As for thread: the new thread's invocation (with or without the stop token) is an arbitrary function selected by a Boolean well-formedness parameter; the stop state allocation is an address parameter. |
| thread.jthread.mem | threads-01 | 12/12 | full | Specified by delegation to the thread member specifications via mapState; the stop source is carried unchanged. |
| thread.jthread.stop | threads-01 | 3/3 | full |  |
| thread.jthread.special | threads-01 | 1/1 | full |  |
| thread.jthread.static | threads-01 | 1/1 | full |  |
| thread.thread.this | threads-01 | 9/9 | full | Blocking durations are not modeled as time: sleep_until/sleep_for are specified through the timeout operation list of [thread.req.timing] (exceptions, return values); the wake-time formulas of [thread.req.timing] apply and are cited, not re-proved here. |
| atomics | threads-01 | 0/0 | none | Section title only; the Clause [atomics] is formalized in its own units. |
| thread.condition | threads-06 | 0/0 | full | Heading subclause without numbered paragraphs; its content ([thread.condition.general]/1-4) is formalized under that label. |
| thread.condition.general | threads-06 | 5/6 | partial | Paragraph 5 (constructor/destructor executions need not be synchronized) is only documented in the Step docstring; the unspecified total order is modelled as an AsIfOrder structure with its required properties proved, not derived from a concrete happens-before relation. |
| condition.variable.syn | threads-06 | 0/0 | full | Header synopsis (no numbered paragraphs): captured as the cv_status enumeration and the two classes' lock-state signatures. |
| thread.condition.nonmember | threads-06 | 4/5 | partial | The example in the last paragraph is not turned into a check; the precondition text of paragraph 2 is captured as the `schedule` step precondition and the sequencing before the exit notification as an ExitRun. |
| thread.condition.condvar | threads-06 | 36/41 | partial | Not captured: the notes on spurious wakeups and on the unreliability of the timeout in `wait_for`/`wait_until`, the note that the predicate overload may be called more often than the loop suggests, the implementation freedom in `native_handle_type` (only parameterized), and the untyped (free-function-level) exception guarantees (e.g. which exception propagates from a predicate). The `terminate()` remarks are recorded as `terminatesIfPostconditionFails` but not proved to follow from the model. |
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
| thread.latch | threads-06 | 0/0 | none | Heading subclause without numbered paragraphs (see thread.latch.general). |
| thread.latch.general | threads-06 | 1/1 | full |  |
| latch.syn | threads-06 | 0/0 | full | Header synopsis (no numbered paragraphs). |
| thread.latch.class | threads-06 | 16/16 | full | The 'very low probability' of a false try_wait is captured only as an allowed outcome, not as a probability. |
| thread.barrier | threads-06 | 0/0 | none | Heading subclause without numbered paragraphs (see thread.barrier.general). |
| thread.barrier.general | threads-06 | 1/1 | full |  |
| barrier.syn | threads-06 | 0/0 | full | Header synopsis (no numbered paragraphs). |
| thread.barrier.class | threads-06 | 28/29 | partial | The undefined behavior when a member other than wait is called during the completion step (paragraph 3) is not modelled, and the implementation-defined choice of whether the completion step runs when no thread calls wait is fixed to 'pending until a step' (completionPending). |
| futures | threads-07 | 0/0 | none | Heading-only label (clause title, no numbered paragraphs); the content is covered by the subclauses. |
| futures.overview | threads-07 | 1/1 | full |  |
| future.syn | threads-07 | 2/2 | full | The synopsis is captured as the `futureSynopsis` data and the member lists of each class. |
| futures.errors | threads-07 | 4/4 | full | The `is_error_code_enum` specialization is the `IsErrorCodeEnum` instance; values of `future_errc` are mapped to `errc` conditions through `errcToErrorCode`. |
| futures.future.error | threads-07 | 3/3 | full |  |
| futures.state | threads-07 | 11/11 | full | The "associated thread" of a state created by `async` is modelled as a `ThreadId` stored in the shared state and the blocking of waiting agents as the `waiters` list; the release of a state and its destruction are relations over `FutureSys`, not a scheduler. Paragraphs 9-10 (synchronization) are captured by `SynchronizesWith` in Sync.lean. |
| futures.promise | threads-07 | 30/30 | full | The `allocator_arg_t` constructor is captured through the `Option Allocator` argument; copying or moving the value `r` is modelled by `SetArg` with an optional constructor exception rather than real C++ value semantics. |
| futures.unique.future | threads-07 | 27/27 | full | The timing of `wait_for`/`wait_until` is abstracted into `FutureSys.timedWaitStep`/`finishTimedWait` with a `WaitOutcome`; no clock model is given (the draft defers to [time]). |
| futures.shared.future | threads-07 | 29/29 | full | Same abstraction of timed waits as for `future`; `shared_future` copy and move are relations on `FutureSys` reference counts. |
| futures.async | threads-07 | 8/8 | full | The choice among several applicable launch policies is modelled by `AsyncChoice`; starting a new thread is abstracted into `canStartThread`, and the evaluation of the deferred function is stated via `futureWait_deferred`. The example (paragraph 8) is non-normative and not formalized. |
| futures.task | threads-07 | 0/0 | none | Heading-only label (class template title, no numbered paragraphs); content is in futures.task.general/members/nonmembers. |
| futures.task.general | threads-07 | 2/2 | full |  |
| futures.task.members | threads-07 | 29/29 | full | The deduced type of the second deduction guide is captured by `CallableShape`/`deductionConstraint`; the `Allocator` requirements are a parameter (`Option Allocator`). |
| futures.task.nonmembers | threads-07 | 1/1 | full |  |
| saferecl | threads-08 | 0/0 | none | Section heading only ([saferecl] has no \pnum); the umbrella module CppStd.U.Threads08 ties the helper modules together into SafeReclamation. |
| saferecl.general | threads-08 | 0/1 | partial | Paragraph 1 is a descriptive scope statement ('contains safe-reclamation techniques ... to resolve access-deletion races') with no normative content; only its vocabulary (happens before, strongly happens before, data race) is formalized by the execution model. |
| saferecl.rcu | threads-08 | 0/0 | none | Section heading only; no paragraphs. |
| saferecl.rcu.general | threads-08 | 5/6 | partial | Paragraph 1 (descriptive: RCU is a synchronization mechanism for read-mostly linked data structures) has no normative content. Paragraph 5 is stated for regions of the trace model with the protection guarantee as a hypothesis (RcuProtection) of the execution, not derived from an implementation. |
| rcu.syn | threads-08 | 0/0 | full | No numbered paragraphs; the synopsis is data and each entity is specified in [saferecl.rcu.base] and [saferecl.rcu.domain]. |
| saferecl.rcu.base | threads-08 | 9/9 | full | Paragraph 6 (trivially copyable specializations when D is trivially copyable) is proved in the TriviallyCopyable model of Protectable.lean with leaf types classified by a parameter. Default-constructibility of D (paragraph 5) is a parameter of RcuDeleterTypeReqs owned by the library clauses. |
| saferecl.rcu.domain | threads-08 | 0/0 | none | Section heading only; no paragraphs. |
| saferecl.rcu.domain.general | threads-08 | 2/2 | full | The example (std::scoped_lock) is not formalized. |
| saferecl.rcu.domain.members | threads-08 | 8/8 | full | 'Calls to lock/unlock do not introduce a data race' is a predicate on the execution (no lock/unlock call is in a data race), the deadlock notes are a behavior-class statement. |
| saferecl.rcu.domain.func | threads-08 | 10/10 | full | Whether operator new is invoked for the allocation (paragraph 8) is left open: the allocation is modelled only by its bad_alloc outcome. Cpp17MoveConstructible/Cpp17Destructible (paragraph 7) are parameters of RcuRetireReqs. |
| saferecl.hp | threads-08 | 0/0 | none | Section heading only; no paragraphs. |
| saferecl.hp.general | threads-08 | 7/7 | full | Paragraph 7 (unspecified bound on possibly-reclaimable objects) is captured only as the behavior class 'unspecified' with an implementation-provided bound function; no bound is derived. The print_name/update_name example (paragraph 8) is stated for the protect loop and a conforming reclaimer. |
| hazard.pointer.syn | threads-08 | 0/0 | full | No numbered paragraphs; the synopsis is data and each entity is specified in [saferecl.hp.base] and [saferecl.hp.holder]. |
| saferecl.hp.base | threads-08 | 7/7 | full | Default-constructibility of D (paragraph 3) is a parameter of HpDeleterTypeReqs owned by the library clauses. 'May reclaim possibly-reclaimable objects' (paragraph 7) is the ConformingReclaimer obligation on the resulting reclamation record. |
| saferecl.hp.holder | threads-08 | 0/0 | full | Section heading only; the class synopsis is data (HazardPointerMembers). |
| saferecl.hp.holder.general | threads-08 | 1/1 | full |  |
| saferecl.hp.holder.ctor | threads-08 | 5/6 | partial | Paragraph 6 ('Returns *this') is not formalized: there is no model of reference identity for the returned object. |
| saferecl.hp.holder.mem | threads-08 | 15/15 | full | Complexity 'constant' is a Complexity tag on reset_protection(ptr) (the no-argument overload performs the same single state update) and on swap; no cost model is defined. |
| saferecl.hp.holder.nonmem | threads-08 | 7/7 | full |  |
| exec | exec-01 | 0/0 | full | Clause heading only: the summary table is captured by execSummary. |
| exec.general | exec-01 | 9/9 | full |  |
| exec.queryable | exec-01 | 0/0 | none | Section heading only. |
| exec.queryable.general | exec-01 | 6/6 | full |  |
| exec.queryable.concept | exec-01 | 2/2 | full |  |
| exec.async.ops | exec-01 | 14/14 | full |  |
| execution.syn | exec-01 | 4/4 | full |  |
| exec.queries | exec-01 | 0/0 | none | Section heading only. |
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
| exec.recv | exec-01 | 0/0 | none | Section heading only. |
| exec.recv.concepts | exec-01 | 9/9 | full |  |
| exec.set.value | exec-01 | 1/1 | full |  |
| exec.set.error | exec-01 | 1/1 | full |  |
| exec.set.stopped | exec-01 | 1/1 | full |  |
| exec.opstate | exec-01 | 0/0 | none | Section heading only. |
| exec.opstate.general | exec-01 | 3/3 | full |  |
| exec.opstate.start | exec-01 | 2/2 | full |  |
| exec.snd | exec-01 | 0/0 | none | Section heading only. |
| exec.snd.general | exec-01 | 6/6 | full | The [exec.snd.general]/3 example (then(sndr, fn) domains) is not turned into a check. |
| exec.snd.expos | exec-01 | 59/61 | partial | [exec.snd.expos]/18 (note: product-type is pseudo-code) and /44 (whether basic-sender is an aggregate is unspecified) not formalized. |
| exec.snd.concepts | exec-02 | 8/9 | partial | /4 (Remarks on sender concepts) is non-normative and only reflected in the sender-in-Env definition; the note in /1 is not modelled. |
| exec.awaitable | exec-02 | 6/6 | full | Facts about `co_await` operands ([expr.await]) are parameters of AwaiterInfo rather than derived; the example in /2 is not checked. |
| exec.domain.indeterminate | exec-02 | 4/4 | full |  |
| exec.domain.default | exec-02 | 8/8 | full | Recursion of transform-recurse is bounded by an explicit fuel parameter instead of being unbounded; user-defined domains' transform_sender/apply_sender are parameters. |
| exec.snd.transform | exec-02 | 5/5 | full |  |
| exec.snd.apply | exec-02 | 4/4 | full |  |
| exec.getcomplsigs | exec-02 | 5/5 | full | The algorithm is bounded by fuel; dependent-sender detection is a parameter of TypeInfo. |
| exec.connect | exec-02 | 6/6 | full | The coroutine mechanics of operation-state-task ([expr.await]) are abstracted into a start/destroy flag model. |
| exec.factories | exec-02 | 0/0 | none |  |
| exec.schedule | exec-02 | 3/3 | full |  |
| exec.just | exec-02 | 2/2 | full |  |
| exec.read.env | exec-02 | 5/5 | full | Well-formedness and type of `Q()(env)` are a parameter of readEnvCheckTypes. |
| exec.adapt | exec-02 | 0/0 | none |  |
| exec.adapt.general | exec-02 | 3/4 | partial | /1 is an introductory sentence with no content; the /3 bullet on the completion scheduler/domain queries is parameterized by the algorithm (AdaptorImpl.completionScheduler/completionDomain) rather than derived from the algorithm's semantics; the /3 recommendation is non-normative. |
| exec.adapt.obj | exec-02 | 5/5 | full | Perfect forwarding call wrappers ([func.require]) are modelled by their target object, bound arguments and call pattern only. |
| exec.write.env | exec-02 | 5/5 | full |  |
| exec.unstoppable | exec-02 | 2/2 | full |  |
| exec.starts.on | exec-02 | 5/5 | full | The noexcept clause of the lambda is not modelled as a value; the /5 behaviour is a predicate on traces (agents of start and completions), not a derived property of the transform. |
| exec.continues.on | exec-02 | 11/12 | partial | /6 (objects of state-type can initialize a structured binding) is a statement about the local class with no rule of its own; noexcept of connect(schedule(sch), receiver_t{nullptr}) is a parameter. |
| exec.schedule.from | exec-02 | 1/1 | full |  |
| exec.on | exec-02 | 8/8 | full | The /7 and /8 behaviours are predicates on traces (agents, transfers, closure invocation) and do not check that the forwarded datums equal the child's. |
| exec.then | exec-02 | 6/6 | full |  |
| exec.let | exec-02 | 15/16 | partial | The let-state constructor and the inner receiver's member functions are modelled by the state record and letImpl rather than as a class; noexcept of connect is a parameter. |
| exec.bulk | exec-02 | 9/10 | partial | The /7 behaviour is a predicate on traces; the execution policy's parallelization permissions are carried, not modelled; /8 is a note. |
| exec.when.all | exec-02 | 19/19 | full | Atomic operations (exchange, compare_exchange_strong) are modelled by their sequential outcome; the stop callback type is not modelled beyond engagement. |
| exec.coro.util | exec-04 | 0/0 | full | Container subclause without numbered paragraphs; the exposition-only entities of its subclauses are formalized under their own labels. |
| exec.as.awaitable | exec-04 | 8/8 | full | The `co_await` expression itself ([expr.await]) is taken from CppStd.Exec02's AwaiterInfo vocabulary rather than re-derived; `await_suspend` results are modeled as the three cases without evaluating coroutine frame details. |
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
| uaxid | uax31-01 | 0/0 | none | Annex heading only; no numbered paragraphs. |
| uaxid.general | uax31-01 | 1/1 | full |  |
| uaxid.def | uax31-01 | 0/0 | none | Section heading only (R1 Default identifiers); its content is [uaxid.def.general] and [uaxid.def.stable]. |
| uaxid.def.general | uax31-01 | 2/2 | full | The Unicode property assignments (XID_Start, XID_Continue, ID_Compat_Math_Start/Continue) are parameters; the coincidence of the UAX 31 profile with the [lex.name] grammar is proved under the explicit Unicode facts in UnicodeFacts rather than from the Unicode Character Database. |
| uaxid.def.stable | uax31-01 | 2/2 | full | The guarantee that XID_Start/XID_Continue are stable is itself Unicode data (hypothesis of XidStability), not derived. |
| uaxid.immutable | uax31-01 | 2/2 | full | 'Fixing the set of code points allowed in identifiers' is formalized as fixing the four lexical classes (IdentifierClassesFixed); fixing the allowed code-point set alone is shown (movedStartVersions) not to fix the set of identifiers. |
| uaxid.pattern | uax31-01 | 2/2 | full | Pattern_Syntax is a parameter; the concrete non-conformance of C++ syntax characters with the default Pattern_Syntax set is not computed (only the hypothesis-form lemma is given). Ignorable format controls (UAX31-R3a-2) are not modelled; C++'s syntax character set is the operator/punctuator spelling characters only. |
| uaxid.eqn | uax31-01 | 2/2 | full | Normalization Form C itself is a parameter (owned by UAX 15); only idempotence and nfc [] = [] are assumed. |
| uaxid.eqci | uax31-01 | 1/1 | full | Case folding is a parameter; that 'A' folds with 'a' and that the ASCII letters are in NFC are hypotheses of the example theorem. |
| uaxid.filter | uax31-01 | 2/2 | full |  |
| uaxid.filterci | uax31-01 | 1/1 | full |  |
| uaxid.hashtag | uax31-01 | 1/1 | full | hashtagProfile omits the Extended_Pictographic and Emoji_Component properties of UAX31-R8-1; the absence of '#' from C++ identifiers is proved under the Unicode fact that U+0023 has none of the four identifier properties. |
| ifndr | ifndr-01 | 0/0 | none | Annex preamble (title only, no numbered paragraphs); the entries are formalized under their subclause labels. |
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
