import CppStd.Compatibility.Part01.Core
import CppStd.Compatibility.Part01.Headers
import CppStd.Compatibility.Part01.PpNumber
import CppStd.Compatibility.Part01.Cpp17

/-!
# [diff.cpp11] C++ and ISO C++ 2011
-/

namespace CppStd.Compatibility.Part01

/-! ## [diff.cpp11.lex] [lex]: lexical conventions -/

/-- Expansion of the example's `#define M(x, ...) __VA_ARGS__`: the arguments
after the first, pasted with commas ([cpp.replace]); a call with fewer than
two arguments is an error. -/
def expandM (args : List (List String)) : Status × List String :=
  match args with
  | _ :: rest => (.defined, (rest.intersperse [","]).flatten)
  | [] => (.illFormed, [])

/-- The example `int x[2] = { M(1'2,3'4, 5) };` under revision `r`. -/
def macroMExample (r : Revision) : Status × List String :=
  expandM (splitMacroArgs (lexPp r "1'2,3'4, 5".toList))

/- [diff.cpp11.lex] [lex.ppnumber]: `pp-number` can contain single quotes as
digit separators; the macro invocation produces `{ 5 }` in C++ 2011 and
`{ 3'4, 5 }` now. -/
#guard macroMExample .cpp11 == (.defined, ["5"])
#guard macroMExample .current == (.defined, ["3'4", ",", "5"])
#guard (lexPp .cpp11 "1'2,3'4, 5".toList) == ["1", "'2,3'", "4", ",", "5"]
#guard (lexPp .current "1'2,3'4, 5".toList) == ["1'2", ",", "3'4", ",", "5"]

/-! ## [diff.cpp11.basic] [basic]: basics -/

/-- A deallocation function declaration as in the example of
[basic.stc.dynamic.deallocation]: whether it is a class member and its
parameter list. -/
structure DeallocationDecl where
  /-- Whether the declaration is a class member. -/
  isMember : Bool
  /-- Whether the second parameter is `std::size_t` (a sized deallocator). -/
  sized : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether the declaration matches a predefined usual (non-placement)
deallocation function ([basic.stc.dynamic.deallocation]): `operator
delete(void*)` or, since this revision, `operator delete(void*, std::size_t)`
when declared globally. -/
def matchesUsualDeallocation (r : Revision) (d : DeallocationDecl) : Bool :=
  !d.isMember && (!d.sized || .cpp11 < r)

/-- [diff.cpp11.basic] [basic.stc.dynamic.deallocation]: a new usual
(non-placement) deallocator; the C++ 2011 program declaring a global
placement allocation function and a matching deallocation function
`operator delete(void*, std::size_t) noexcept` is ill-formed since this
revision if the deallocation function matches a predefined usual
deallocation function ([basic.stc.dynamic.deallocation]). -/
def placementDeallocationStatus (r : Revision) (d : DeallocationDecl) : Status :=
  if matchesUsualDeallocation r d then .illFormed else .defined

#guard placementDeallocationStatus .cpp11 ⟨false, true⟩ == .defined
#guard placementDeallocationStatus .current ⟨false, true⟩ == .illFormed
#guard placementDeallocationStatus .current ⟨true, true⟩ == .defined
#guard placementDeallocationStatus .current ⟨false, false⟩ == .illFormed

/-! ## [diff.cpp11.expr] [expr]: expressions -/

/-- The state of `s` in the example of [expr.cond]. -/
structure SObj where
  x : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The call `(cond ? s : throw 0).mf()`: in C++ 2011 the conditional
expression was a prvalue (the lvalue-to-rvalue conversion of `s` created a
temporary) so `mf()` modified the temporary; since this revision the
expression is the lvalue `s` and `s.x` is modified. -/
def conditionalThrowCall (r : Revision) (s : SObj) : SObj × Nat :=
  if r ≤ .cpp11 then (s, 2) else (⟨2⟩, 2)

#guard (conditionalThrowCall .cpp11 ⟨1⟩).1 == ⟨1⟩
#guard (conditionalThrowCall .current ⟨1⟩).1 == ⟨2⟩
#guard (conditionalThrowCall .cpp11 ⟨1⟩).2 == 2

/-- The type of `true ? "" : throw 0`: `const char*` in C++ 2011 (array-to-
pointer conversion of the other operand) and `const char[1]` since this
revision ([expr.cond]/6: a throw expression as the second or third operand
keeps the type and value category of the other operand). -/
def conditionalThrowType (r : Revision) : CppType :=
  if r ≤ .cpp11 then .pointer (.mk .c (.array (.mk {} (.fundamental .char)) (some 1)))
  else .array (.mk .c (.fundamental .char)) (some 1)

/-- `sizeof` of the type, under an implementation where `char` is one byte
and pointers are `p` bytes: `sizeof(const char*)` vs `sizeof(const char[1])` = 1. -/
def sizeofOf (r : Revision) (pointerSize : Nat) : Nat :=
  match conditionalThrowType r with
  | .pointer _ => pointerSize
  | .array _ (some n) => n
  | _ => 0

#guard sizeofOf .cpp11 8 == 8
#guard sizeofOf .current 8 == 1

theorem conditionalThrowType_ne : conditionalThrowType .cpp11 ≠ conditionalThrowType .current := by
  simp [conditionalThrowType, show (Revision.cpp11 ≤ Revision.cpp11) from by decide,
    show ¬(Revision.current ≤ Revision.cpp11) from by decide]

/-! ## [diff.cpp11.dcl.dcl] [dcl]: declarations -/

/-- The implicit cv-qualification of a non-static member function declared
`constexpr` ([dcl.constexpr]): implicitly `const` in C++ 2011. -/
def constexprMemberCv (r : Revision) : CV :=
  if r ≤ .cpp11 then .c else CV.none

/-- Whether two member function declarations with the same parameter list
declare the same member function (same cv-qualification of the function type). -/
def sameMemberFunction (r : Revision) (_constexprDeclared : Bool) (otherCv : CV) : Bool :=
  constexprMemberCv r == otherCv

/-- [diff.cpp11.dcl.dcl] [dcl.constexpr]: `constexpr` non-static member
functions are not implicitly `const` member functions; the example declares
`const int& f() const` and `int& f()` in C++ 2011 and the same member function
twice with different return types now. -/
def constexprMemberStatus (r : Revision) (returnTypesDiffer : Bool) : Status :=
  if sameMemberFunction r true CV.none then (if returnTypesDiffer then .illFormed else .defined)
  else .defined

#guard constexprMemberCv .cpp11 == .c
#guard constexprMemberCv .current == CV.none
#guard constexprMemberStatus .cpp11 true == .defined
#guard constexprMemberStatus .current true == .illFormed
#guard constexprMemberStatus .current false == .defined

/-- The example's `S { int m = 1; }` with a default member initializer. -/
def aggS11 : ClassDesc := ⟨0, 0, false, false, 0, true⟩

/-- [diff.cpp11.dcl.dcl] [dcl.init.aggr]: classes with default member
initializers can be aggregates; `S b{a}` performs aggregate initialization
now (initializing `m` from `a` via `operator int()`) and used the copy
constructor in C++ 2011. -/
def aggInitKind (r : Revision) : Status × String :=
  if isAggregate r aggS11 then (.defined, "aggregate initialization") else (.defined, "copy constructor")

#guard isAggregate .cpp11 aggS11 == false
#guard isAggregate .current aggS11 == true
#guard aggInitKind .cpp11 == (.defined, "copy constructor")
#guard aggInitKind .current == (.defined, "aggregate initialization")

/-! ## [diff.cpp11.library], [diff.cpp11.input.output] -/

/-- [diff.cpp11.library] [headers]: the header `<shared_mutex>` is new. -/
def cpp11HeadersEntry : DiffEntry := ⟨.cpp11, ["headers"], .newFeature, .mayBeIllFormed, false⟩

#guard headerStatus .cpp11 "shared_mutex" == .absent
#guard headerStatus .cpp14 "shared_mutex" == .defined

/-- [diff.cpp11.input.output] [c.files]: `gets` is not defined. -/
def getsStatus (r : Revision) : Status :=
  if r ≤ .cpp11 then .defined else .absent

#guard getsStatus .cpp11 == .defined
#guard getsStatus .current == .absent

/-! ## Entries of [diff.cpp11] -/

/-- The entries listed under [diff.cpp11], in draft order. -/
def cpp11Entries : List DiffEntry :=
  [ ⟨.cpp11, ["lex.ppnumber"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp11, ["basic.stc.dynamic.deallocation"], .newFeature, .illFormed, false⟩,
    ⟨.cpp11, ["expr.cond"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp11, ["dcl.constexpr"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp11, ["dcl.init.aggr"], .relaxation, .mayChangeMeaning, true⟩,
    cpp11HeadersEntry,
    ⟨.cpp11, ["c.files"], .removal, .removed, false⟩ ]

theorem cpp11Entries_count : cpp11Entries.length = 7 := by decide
theorem cpp11Entries_since : ∀ e ∈ cpp11Entries, e.since = .cpp11 := by decide

end CppStd.Compatibility.Part01
