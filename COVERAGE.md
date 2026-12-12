# Coverage

Self-reported by each unit's author; see `coverage/*.json`.

- Units integrated: 42/146
- Subclauses: 783 full, 59 partial, 2661 none (of 3503)
- Numbered paragraphs captured: 4748/4812
- Units not integrated: intro-01, lex-01, basic-01, basic-02, basic-03, basic-04, basic-05, expressions-01, expressions-02, expressions-03, expressions-04, expressions-05, statements-01, declarations-01, declarations-02, declarations-03, declarations-04, modules-01, classes-01, classes-02, classes-03, overloading-01, overloading-02, templates-01, templates-02, templates-03, templates-05, exceptions-01, preprocessor-01, preprocessor-02, lib-intro-01, lib-intro-02, support-01, support-02, support-03, memory-03, memory-05, meta-02, meta-03, meta-04, utilities-07, containers-02, containers-03, containers-04, containers-05, containers-06, containers-08, containers-09, containers-10, containers-12, iterators-02, ranges-02, ranges-05, algorithms-03, algorithms-04, algorithms-05, algorithms-06, strings-01, strings-03, text-01, text-02, text-03, text-04, text-06, numerics-03, numerics-06, numerics-08, numerics-09, time-01, time-02, time-03, time-04, time-05, time-06, iostreams-01, iostreams-02, iostreams-03, iostreams-04, iostreams-05, iostreams-06, iostreams-07, iostreams-08, iostreams-09, iostreams-10, iostreams-11, threads-01, threads-02, threads-03, threads-04, threads-05, threads-06, threads-07, threads-08, exec-01, exec-02, exec-03, exec-04, limits-01, compatibility-01, compatibility-02, future-01, uax31-01, ub-01, ifndr-01

| Subclause | Unit | Paragraphs | Status | Gaps |
|---|---|---|---|---|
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
| class.compare | classes-04 | 0/0 | full |  |
| class.compare.default | classes-04 | 5/5 | full | Overload resolution, expression validity/typing and access checking are parameters (Semantics) owned by [over.match]/[expr]/[class.access]; /1 'name lookups and access checks ... from a context equivalent to its function-body' is captured only as the ResolutionContext passed to those parameters. /4 note on the implicit exception specification is not modelled. /5 models bit-fields and anonymous-union members only through hasVariantMembers. |
| class.eq | classes-04 | 4/4 | full | Placeholder return type deduction is a local model of [dcl.type.auto.deduct] restricted to a prvalue operand; side effects of element comparisons are modelled only by evaluation order/count (evalEq). |
| class.spaceship | classes-04 | 6/6 | full | static_cast convertibility and comparison category recognition are Semantics parameters; the /1 note (ill-formed when usable candidates do not meet the requirements of the defined expression) is non-normative and not modelled. |
| class.compare.secondary | classes-04 | 4/4 | full | The form of the rewritten expression is taken from [over.match.oper] via Candidate.rewritten; the second overload resolution is modelled with the 'usable' notion of [class.compare.default]/3 (built-in validity when the <=> result is not of class type). |
| temp.spec | templates-04 | 0/0 | none | Section heading only: no numbered paragraphs of its own; its content is the four subclauses below. |
| temp.spec.general | templates-04 | 8/8 | full |  |
| temp.inst | templates-04 | 18/19 | partial | /17 is a note that only points to [temp.point] for the definition of the point of instantiation; it has no content to state. Semantic facts owned by other subclauses (whether a context requires a complete type, overload resolution outcomes, constant evaluation, constraint satisfaction) enter as explicit Boolean/function parameters rather than being computed from a C++ AST. |
| temp.explicit | templates-04 | 13/13 | full | The implementation-dependent class data mentioned in the note of /9 is not modeled. Correspondence of an explicit instantiation's declaration to the template (/6) is modeled for the declared type only; [class.dtor] destructor selection (/11) is a parameter. |
| temp.expl.spec | templates-04 | 18/19 | partial | /8 (the 'placement of explicit specialization declarations' paragraph and its limerick) states no rule of its own, only that the rules 'above and below' depend on relative positioning; those rules are formalized under /4-/7 and [temp.spec.general]/5, so /8 has no separate declaration. The scopes in which a primary template may be defined (/3) are a parameter owned by [dcl.meaning]/[class.mem]/[temp.mem]. |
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
| meta | meta-01 | 0/0 | none |  |
| meta.general | meta-01 | 1/1 | full |  |
| intseq | meta-01 | 0/0 | none |  |
| intseq.general | meta-01 | 1/1 | full | Template argument deduction and pack expansion are modelled only for the single parameter form integer_sequence<T, I...>; the general rules belong to [temp.deduct] and [temp.variadic]. |
| intseq.intseq | meta-01 | 1/1 | full |  |
| intseq.make | meta-01 | 2/2 | full |  |
| intseq.binding | meta-01 | 3/3 | full | The structured-binding protocol itself ([dcl.struct.bind]) is modelled only as far as needed to relate tuple_size, tuple_element and get. |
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
