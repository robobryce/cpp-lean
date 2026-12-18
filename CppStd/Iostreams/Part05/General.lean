import CppStd.Iostreams.Part05.Model

/-!
# [output.streams.general], [ostream] and [ostream.general]

The header `<ostream>`, the synopsis of `basic_ostream`, the two groups of
output functions, their common exception rule and the deleted overloads.

Draft: `source/iostreams.tex`, lines 5897–6085.
-/

namespace CppStd.Iostreams.Part05

/-! ## [output.streams.general] -/

/-- The kinds of entities the header `<ostream>` defines
([output.streams.general]/1): a class template, function templates that
control output to a stream buffer, and a function template that inserts into
stream rvalues ([ostream.rvalue]). -/
inductive OstreamHeaderEntity where
  /-- `basic_ostream<charT, traits>`. -/
  | basicOstream
  /-- `operator<<` and the character inserter function templates of
  [ostream.inserters.character]. -/
  | outputFunctionTemplate
  /-- `template<class Ostream, class T> Ostream&& operator<<(Ostream&&, const T&)`
  ([ostream.rvalue]). -/
  | rvalueInserter
  deriving Repr, DecidableEq

/-- The contents of the header `<ostream>` ([output.streams.general]/1). -/
def ostreamHeader : List OstreamHeaderEntity :=
  [.basicOstream, .outputFunctionTemplate, .rvalueInserter]

/-- The header `<ostream>` defines a function template that inserts into
stream rvalues. -/
theorem ostreamHeader_has_rvalueInserter : OstreamHeaderEntity.rvalueInserter ∈ ostreamHeader := by
  decide

/-- The header `<ostream>` defines a class template. -/
theorem ostreamHeader_has_basicOstream : OstreamHeaderEntity.basicOstream ∈ ostreamHeader := by
  decide

/-! ## [ostream.general]: the synopsis -/

/-- The character types that can be `charT` of a stream or the type of an
argument to a character inserter ([basic.fundamental]/11). -/
inductive CharType where
  | char | wcharT | char8T | char16T | char32T
  deriving Repr, DecidableEq, Inhabited

namespace CharType

/-- The corresponding fundamental type. -/
def fundamental : CharType → Fundamental
  | char => .char | wcharT => .wcharT | char8T => .char8T | char16T => .char16T | char32T => .char32T

theorem fundamental_isCharacter (c : CharType) : c.fundamental.isCharacter = true := by
  cases c <;> decide

/-- The character types for which `basic_ostream<charT, traits>` is
instantiated by the synopsis's deleted overloads ([ostream.general]/1). -/
def canBeStreamCharType : CharType → Bool
  | char | wcharT => true
  | _ => false

end CharType

/-- What the synopsis says about an `operator<<` overload
([ostream.general]/1): declared, declared `= delete`, or not declared at all. -/
inductive OverloadStatus where
  /-- Declared and not deleted. -/
  | provided
  /-- Declared `= delete`. -/
  | deleted
  /-- No such function is declared. -/
  | absent
  deriving Repr, DecidableEq, Inhabited

/-- The synopsis's rule for `operator<<(basic_ostream<charT, traits>&, C)`
where `C` is a character type: the `charT` and `char` overloads are provided;
the listed pairs are deleted; nothing else is declared. -/
def characterInserterStatus (streamChar arg : CharType) : OverloadStatus :=
  if streamChar = arg then .provided
  else if arg = .char then .provided
  else if streamChar.canBeStreamCharType then .deleted
  else .absent

/-- The synopsis's rule for `operator<<(basic_ostream<charT, traits>&, const C*)`. -/
def characterPointerInserterStatus (streamChar arg : CharType) : OverloadStatus :=
  characterInserterStatus streamChar arg

/-- Table of the deleted character inserters ([ostream.general]/1):
`(charT, argument type)`. -/
def deletedCharacterInserters : List (CharType × CharType) :=
  [(.char, .wcharT), (.char, .char8T), (.char, .char16T), (.char, .char32T),
   (.wcharT, .char8T), (.wcharT, .char16T), (.wcharT, .char32T)]

theorem characterInserterStatus_deleted_iff (streamChar arg : CharType) :
    characterInserterStatus streamChar arg = .deleted ↔
      (streamChar, arg) ∈ deletedCharacterInserters := by
  simp only [characterInserterStatus]
  by_cases h₁ : streamChar = arg
  · simp only [h₁, ite_true, reduceCtorEq, false_iff]
    cases arg <;> decide
  · by_cases h₂ : arg = .char
    · simp only [h₂, ite_true, reduceCtorEq, false_iff]
      cases streamChar <;> decide
    · by_cases h₃ : streamChar.canBeStreamCharType = true
      · simp only [h₁, h₂, h₃, ite_true, ite_false, reduceCtorEq, true_iff]
        cases streamChar <;> cases arg <;> simp_all [CharType.canBeStreamCharType, deletedCharacterInserters]
      · simp only [h₁, h₂, h₃, Bool.false_eq_true, ite_false]
        cases streamChar <;> cases arg <;> simp_all [CharType.canBeStreamCharType, deletedCharacterInserters]

/-- For the two character types with `basic_ostream` instantiations named in
the synopsis (`char` and `wchar_t`), every character-type argument either has
a provided or a deleted overload: none is `absent`. -/
theorem characterInserterStatus_ne_absent {streamChar : CharType}
    (h : streamChar.canBeStreamCharType = true) (arg : CharType) :
    characterInserterStatus streamChar arg ≠ .absent := by
  by_cases h₁ : streamChar = arg <;> by_cases h₂ : arg = .char <;> simp [characterInserterStatus, h, h₁, h₂]

/-- The provided overloads are exactly the `charT` and `char` ones. -/
theorem characterInserterStatus_provided_iff (streamChar arg : CharType) :
    characterInserterStatus streamChar arg = .provided ↔ streamChar = arg ∨ arg = .char := by
  simp only [characterInserterStatus]
  by_cases h₁ : streamChar = arg
  · simp [h₁]
  · by_cases h₂ : arg = .char
    · simp [h₂]
    · simp only [h₁, h₂, ite_false, reduceCtorEq]
      split <;> simp

/-- [ostream.general]/5: the deleted overloads prevent formatting characters as
integers and strings as pointers: for the deleted pairs the status is
`deleted`, so the expression is ill-formed rather than selecting an integral
or pointer conversion. -/
theorem deleted_overloads_prevent (streamChar arg : CharType)
    (h : (streamChar, arg) ∈ deletedCharacterInserters) :
    characterInserterStatus streamChar arg = .deleted ∧
    characterPointerInserterStatus streamChar arg = .deleted := by
  rw [show characterInserterStatus streamChar arg = .deleted from
      (characterInserterStatus_deleted_iff streamChar arg).2 h, characterPointerInserterStatus]
  exact ⟨rfl, (characterInserterStatus_deleted_iff streamChar arg).2 h⟩

/-- Using a deleted overload makes the program ill-formed (a deleted function
can only be declared, not used). -/
def conformanceOfInserterUse (streamChar arg : CharType) : Conformance :=
  if characterInserterStatus streamChar arg = .deleted then .illFormed else .wellFormed

theorem conformanceOfInserterUse_deleted {streamChar arg : CharType}
    (h : (streamChar, arg) ∈ deletedCharacterInserters) :
    conformanceOfInserterUse streamChar arg = .illFormed := by
  simp [conformanceOfInserterUse, deleted_overloads_prevent streamChar arg h]

/-! ## [ostream.general]/1: extended floating-point types -/

/-- The parameter types of the arithmetic inserters of [ostream.inserters.arithmetic]
that are not extended floating-point types. -/
def arithmeticInserterParams : List Fundamental :=
  [.bool, .short, .unsignedShort, .int, .unsignedInt, .long, .unsignedLong,
   .longLong, .unsignedLongLong, .float, .double, .longDouble]

theorem arithmeticInserterParams_nodup : arithmeticInserterParams.Nodup := by decide

/-- [ostream.general]/1: when a function has a parameter of type
*extended-floating-point-type*, the implementation provides overloads for all
cv-unqualified extended floating-point types. For the member `operator<<`,
the overload exists for each of the listed standard types and for every
extended floating-point type. -/
def hasArithmeticInserter (t : Fundamental) : Bool :=
  t ∈ arithmeticInserterParams ||
    (match t with
    | .extFloat _ => true
    | _ => false)

theorem hasArithmeticInserter_extFloat (i : Nat) : hasArithmeticInserter (.extFloat i) = true := by
  simp [hasArithmeticInserter]

theorem hasArithmeticInserter_iff (t : Fundamental) :
    hasArithmeticInserter t = true ↔ t ∈ arithmeticInserterParams ∨ ∃ i, t = .extFloat i := by
  cases t <;> simp [hasArithmeticInserter]

/-- Every cv-unqualified extended floating-point type has an arithmetic
inserter. -/
theorem hasArithmeticInserter_of_isFloatingPoint {t : Fundamental}
    (h : t.isFloatingPoint = true) (h' : t ≠ .float) (h'' : t ≠ .double)
    (h3 : t ≠ .longDouble) : hasArithmeticInserter t = true := by
  cases t with
  | extFloat i => exact hasArithmeticInserter_extFloat i
  | _ => simp_all [Fundamental.isFloatingPoint]

/-! ## [ostream.general]/2: member function signatures -/

/-- The member functions of `basic_ostream` in the synopsis
([ostream.general]/1). -/
inductive OstreamMember where
  /-- `explicit basic_ostream(basic_streambuf*)` ([ostream.cons]). -/
  | ctor
  /-- `basic_ostream(basic_ostream&&)` ([ostream.cons]). -/
  | moveCtor
  /-- `virtual ~basic_ostream()` ([ostream.cons]). -/
  | dtor
  /-- `operator=(basic_ostream&&)` ([ostream.assign]). -/
  | moveAssign
  /-- `swap(basic_ostream&)` ([ostream.assign]). -/
  | swap
  /-- `operator<<(basic_ostream& (*pf)(basic_ostream&))` ([ostream.inserters]). -/
  | manipInserter
  /-- `operator<<(basic_ios& (*pf)(basic_ios&))` ([ostream.inserters]). -/
  | iosManipInserter
  /-- `operator<<(ios_base& (*pf)(ios_base&))` ([ostream.inserters]). -/
  | iosBaseManipInserter
  /-- The arithmetic inserters ([ostream.inserters.arithmetic]). -/
  | arithmeticInserter
  /-- `operator<<(basic_streambuf*)` ([ostream.inserters]). -/
  | streambufInserter
  /-- `operator<<(nullptr_t)` ([ostream.inserters]). -/
  | nullptrInserter
  /-- `put(char_type)` ([ostream.unformatted]). -/
  | put
  /-- `write(const char_type*, streamsize)` ([ostream.unformatted]). -/
  | write
  /-- `flush()` ([ostream.unformatted]). -/
  | flush
  /-- `tellp()` ([ostream.seeks]). -/
  | tellp
  /-- `seekp(pos_type)` ([ostream.seeks]). -/
  | seekpPos
  /-- `seekp(off_type, ios_base::seekdir)` ([ostream.seeks]). -/
  | seekpOff
  deriving Repr, DecidableEq

/-- All member function signatures of `basic_ostream` ([ostream.general]/2:
the class "defines a number of member function signatures that assist in
formatting and writing output to output sequences controlled by a stream
buffer"). -/
def basicOstreamMembers : List OstreamMember :=
  [.ctor, .moveCtor, .dtor, .moveAssign, .swap, .manipInserter, .iosManipInserter,
   .iosBaseManipInserter, .arithmeticInserter, .streambufInserter, .nullptrInserter,
   .put, .write, .flush, .tellp, .seekpPos, .seekpOff]

theorem basicOstreamMembers_nodup : basicOstreamMembers.Nodup := by decide

/-- The two groups of output functions of [ostream.general]/3. -/
inductive OutputFunctionKind where
  /-- Formatted output functions (inserters) ([ostream.formatted]). -/
  | formatted
  /-- Unformatted output functions ([ostream.unformatted]). -/
  | unformatted
  deriving Repr, DecidableEq, Inhabited

/-- [ostream.general]/3: which members belong to the two groups of output
functions. The manipulator inserters are excluded explicitly ([ostream.inserters]);
lifecycle and seek members are not output functions (the seek members use the
`sentry` but generate no output). -/
def outputFunctionKind : OstreamMember → Option OutputFunctionKind
  | .manipInserter | .iosManipInserter | .iosBaseManipInserter => none
  | .arithmeticInserter | .nullptrInserter => some .formatted
  | .streambufInserter => some .unformatted
  | .put | .write | .flush => some .unformatted
  | _ => none

theorem outputFunctionKind_total (m : OstreamMember) :
    (outputFunctionKind m).isSome ∨ m ∈
      [.ctor, .moveCtor, .dtor, .moveAssign, .swap, .manipInserter,
       .iosManipInserter, .iosBaseManipInserter, .tellp, .seekpPos, .seekpOff] := by
  cases m <;> decide

/-! ## [ostream.general]/3: generating characters, virtual members -/

/-- The virtual members of `basic_streambuf` ([streambuf.virt.locales],
[streambuf.virt.buffer], [streambuf.virt.get], [streambuf.virt.pbackfail],
[streambuf.virt.put], [streambuf.virt.seekoff], [streambuf.virt.seekpos]). -/
inductive StreambufVirtual where
  | imbue | setbuf | seekoff | seekpos | sync | showmanyc | underflow | uflow
  | pbackfail | xsgetn | overflow | xsputn
  deriving Repr, DecidableEq, Inhabited

/-- The virtual members of `rdbuf()` that an output function may invoke
([ostream.general]/3): `overflow()`, `xsputn()`, `sync()`. -/
def allowedVirtual : StreambufVirtual → Bool
  | .overflow | .xsputn | .sync => true
  | _ => false

/-- [ostream.general]/3: an output function shall not invoke any virtual
member of `rdbuf()` except `overflow()`, `xsputn()` and `sync()`. -/
def invokesOnlyAllowedVirtuals (calls : List StreambufVirtual) : Prop :=
  ∀ v ∈ calls, allowedVirtual v = true

theorem invokesOnlyAllowedVirtuals_cons {v : StreambufVirtual} {calls}
    (h : invokesOnlyAllowedVirtuals (v :: calls)) : allowedVirtual v = true :=
  h v (List.mem_cons_self ..)

theorem invokesOnlyAllowedVirtuals_nil : invokesOnlyAllowedVirtuals [] := by
  intro v hv; cases hv

theorem invokesOnlyAllowedVirtuals_append {a b} :
    invokesOnlyAllowedVirtuals (a ++ b) ↔ invokesOnlyAllowedVirtuals a ∧
      invokesOnlyAllowedVirtuals b := by
  constructor
  · intro h
    exact ⟨fun v hv => h v (List.mem_append_left _ hv), fun v hv => h v (List.mem_append_right _ hv)⟩
  · rintro ⟨h₁, h₂⟩ v hv
    rcases List.mem_append.mp hv with h | h
    · exact h₁ v h
    · exact h₂ v h

/-- The requirement of [ostream.general]/3 as a `CppStd.Requirement`. -/
def virtualMemberRequirement (calls : List StreambufVirtual) : Requirement where
  holds := invokesOnlyAllowedVirtuals calls
  onViolation := .illFormed

/-- Both groups of output functions generate output characters by actions
equivalent to calling `rdbuf()->sputc(int_type)` ([ostream.general]/3): the
common generation action, inserting a sequence one character at a time and
stopping at the first failure. Returns the number of characters generated and
the updated buffer. -/
def insertChars {charT SB : Type} (ops : StreambufOps charT SB) (sb : SB) :
    List charT → Outcome (Nat × SB)
  | [] => .ok (0, sb)
  | c :: cs =>
    match ops.sputc sb c with
    | .error e => .error e
    | .ok none => .ok (0, sb)
    | .ok (some sb') =>
      match insertChars ops sb' cs with
      | .error e => .error e
      | .ok (n, sb'') => .ok (n + 1, sb'')

theorem insertChars_nil {charT SB : Type} (ops : StreambufOps charT SB) (sb : SB) :
    insertChars ops sb [] = .ok (0, sb) := rfl

/-- Characters that can all be stored are all generated: the count is the
length of the sequence. -/
theorem insertChars_length (ops : StreambufOps charT SB)
    (h : ∀ sb c, ∃ sb', ops.sputc sb c = .ok (some sb')) :
    ∀ sb cs, ∃ sb', insertChars ops sb cs = .ok (cs.length, sb') := by
  intro sb cs
  induction cs generalizing sb with
  | nil => exact ⟨sb, rfl⟩
  | cons c cs ih =>
    obtain ⟨sb', h'⟩ := h sb c
    rw [insertChars, h']
    simp only
    obtain ⟨sb'', h''⟩ := ih sb'
    rw [h'']
    exact ⟨sb'', rfl⟩

/-- Generation stops at the first character that cannot be stored. -/
theorem insertChars_stops_at_failure (ops : StreambufOps charT SB) (sb : SB) (c : charT)
    (cs : List charT) (h : ops.sputc sb c = .ok none) :
    insertChars ops sb (c :: cs) = .ok (0, sb) := by
  rw [insertChars, h]

/-- An exception from `sputc` propagates out of the generation action. -/
theorem insertChars_error (ops : StreambufOps charT SB) (sb : SB) (c : charT)
    (cs : List charT) (e : Exn) (h : ops.sputc sb c = .error e) :
    insertChars ops sb (c :: cs) = .error e := by
  rw [insertChars, h]

/-! ## [ostream.general]/4: exceptions from called functions -/

variable {charT Loc SB : Type}

/-- [ostream.general]/4: if a function called by an output function throws,
then unless explicitly noted otherwise the output function sets `badbit` in
the error state. If `badbit` is set in `exceptions()`, the exception is
rethrown without completing the actions; otherwise nothing is thrown and the
function proceeds as if the called function had returned a failure
indication. -/
def handleCalledException (s : OstreamState charT Loc SB) (e : Exn) :
    Outcome (OstreamState charT Loc SB) :=
  if IosState.has s.exceptions IosState.badbit then
    .error e
  else
    .ok (s.setStateDirect IosState.badbit)

theorem handleCalledException_error_iff (s : OstreamState charT Loc SB) (e : Exn) :
    handleCalledException s e = .error e ↔ IosState.has s.exceptions IosState.badbit = true := by
  simp only [handleCalledException]
  cases h : IosState.has s.exceptions IosState.badbit <;> simp [h]

theorem handleCalledException_ok_of (s : OstreamState charT Loc SB) (e : Exn)
    (h : ¬ IosState.has s.exceptions IosState.badbit) :
    handleCalledException s e = .ok (s.setStateDirect IosState.badbit) := by
  simp only [handleCalledException, Bool.not_eq_true] at h ⊢
  simp [h]

/-- If the exception is not rethrown, the stream has `badbit` set and keeps
its buffer. -/
theorem handleCalledException_sets_badbit (s : OstreamState charT Loc SB) (e : Exn)
    (h : ¬ IosState.has s.exceptions IosState.badbit) :
    ∃ s' : OstreamState charT Loc SB, handleCalledException s e = .ok s' ∧
      s'.rdstate = s.rdstate ||| IosState.badbit ∧ s'.rdbuf = s.rdbuf := by
  refine ⟨_, handleCalledException_ok_of s e h, rfl, rfl⟩

/-- Whether the exception is rethrown. -/
theorem handleCalledException_isError_iff (s : OstreamState charT Loc SB) (e : Exn) :
    Outcome.isError (handleCalledException s e) = true ↔
      IosState.has s.exceptions IosState.badbit = true := by
  simp only [Outcome.isError, handleCalledException]
  cases h : IosState.has s.exceptions IosState.badbit <;> simp [h]

end CppStd.Iostreams.Part05
