import CppStd.Text.Part05.Traits
/-!
# [re.regex]: class template `basic_regex`
-/

namespace CppStd.Text.Part05

/-- [re.regex.general]/2: what the draft leaves unspecified or defines
elsewhere about a regular expression object: the internal representation
("It is not specified what form this representation takes"), and the
grammar-dependent conversion and matching ([re.grammar], [re.alg], owned by
later subclauses). -/
structure RegexEngine (C : Type) (L : LocaleEnv C) where
  /-- The internal representation (the "finite state machine"). -/
  Compiled : Type
  /-- Converting a sequence of `charT` to the internal representation,
  interpreted according to the flags and using the traits object; or the
  error code reported when the sequence is not a valid regular expression
  (or resources are insufficient). -/
  compile : RegexTraits L → List C → SyntaxOptionType → Except ErrorType Compiled
  /-- The number of marked sub-expressions within the expression. -/
  markCount : Compiled → Nat
  /-- The character sequences the expression matches. -/
  Matches : Compiled → List C → Prop

/-- [re.regex.general]/1–/2, synopsis: the abstract state of a
`basic_regex<charT, traits>` object. -/
structure BasicRegex {C : Type} {L : LocaleEnv C} (E : RegexEngine C L) where
  /-- [re.regex.locale]/1: `traits_inst`, the stored instance of `traits`. -/
  traits : RegexTraits L
  /-- [re.regex.operations]/2: the flags passed to the constructor or to
  the last call to `assign`. -/
  storedFlags : SyntaxOptionType
  /-- The internal representation; `none` when the object "does not match
  any character sequence" ([re.regex.construct]/1, [re.regex.locale]/1). -/
  expr : Option E.Compiled

namespace BasicRegex
variable {C : Type} {L : LocaleEnv C} {E : RegexEngine C L}

/-- [re.regex.general] synopsis: `static constexpr flag_type icase =
regex_constants::icase;` and the ten other member constants: each equals
the namespace-scope constant of the same name. -/
def flagConstant (I : SyntaxOptionImpl) (o : SyntaxOption) : SyntaxOptionType := I.elem o

/-- [re.regex.general] synopsis: the default argument
`flag_type f = regex_constants::ECMAScript`. -/
def defaultFlags (I : SyntaxOptionImpl) : SyntaxOptionType := flagConstant I .ECMAScript

/-- [re.regex.operations]/1: `mark_count()`: "the number of marked
sub-expressions within the regular expression". -/
def markCount (r : BasicRegex E) : Nat :=
  match r.expr with
  | some c => E.markCount c
  | none => 0

/-- [re.regex.operations]/2: `flags()`: "a copy of the regular expression
syntax flags that were passed to the object's constructor or to the last
call to `assign`". -/
def flags (r : BasicRegex E) : SyntaxOptionType := r.storedFlags

/-- The character sequences that the regular expression object matches. -/
def Matches (r : BasicRegex E) (s : List C) : Prop := ∃ c, r.expr = some c ∧ E.Matches c s

/-- [re.regex.construct]/1, [re.regex.locale]/1: "`*this` does not match
any character sequence". -/
def MatchesNothing (r : BasicRegex E) : Prop := ∀ s, ¬ r.Matches s

/-- [re.regex.construct]/5, /9, /14, /17: "is a valid regular expression",
relative to the traits object and flags in use. -/
def IsValidRegex (E : RegexEngine C L) (tr : RegexTraits L) (s : List C)
    (f : SyntaxOptionType) : Prop :=
  ∃ c, E.compile tr s f = .ok c

/-! ### [re.regex.construct] -/

/-- [re.regex.construct]/1: `basic_regex()`. The traits instance is
default-initialized (so uses the global locale); the value of `flags()` is
not specified by the draft and is a parameter. -/
def ctorDefault (globalLocale : L.Locale) (unspecifiedFlags : SyntaxOptionType := 0) :
    BasicRegex E :=
  ⟨RegexTraits.ctor globalLocale, unspecifiedFlags, none⟩

/-- [re.regex.construct]/1: *Postconditions*: "`*this` does not match any
character sequence." -/
theorem ctorDefault_matchesNothing (g : L.Locale) (f : SyntaxOptionType) :
    (ctorDefault (E := E) g f).MatchesNothing := by
  intro s ⟨c, h, _⟩
  cases h

/-- [re.regex.construct]/12–/14 (and, through them, /3–/5, /7–/9, /15–/17,
/18): construction from a character sequence: "The object's internal finite
state machine is constructed from the regular expression contained in the
sequence of characters ..., and interpreted according to the flags specified
in `f`"; throws `regex_error` if the sequence is not a valid regular
expression ([re.regex.general]/3). -/
def ctorSeq (E : RegexEngine C L) (globalLocale : L.Locale) (s : List C)
    (f : SyntaxOptionType) : Throwing (BasicRegex E) :=
  let tr := RegexTraits.ctor globalLocale
  match E.compile tr s f with
  | .ok c => .ok ⟨tr, f, some c⟩
  | .error e => .error (RegexError.ctor e)

/-- [re.regex.construct]/12–/14: `explicit basic_regex(const
basic_string<charT, ST, SA>& s, flag_type f = ECMAScript)`. -/
def ctorString (E : RegexEngine C L) (g : L.Locale) (s : List C) (f : SyntaxOptionType) :
    Throwing (BasicRegex E) := ctorSeq E g s f

/-- [re.regex.construct]/15–/17: `basic_regex(ForwardIterator first,
ForwardIterator last, flag_type f = ECMAScript)`, with `s` the sequence
`[first, last)`. The deduction guide of the synopsis (deducing `charT` as the
iterator's value type) corresponds to `C` being inferred from `s`. -/
def ctorRange (E : RegexEngine C L) (g : L.Locale) (s : List C) (f : SyntaxOptionType) :
    Throwing (BasicRegex E) := ctorSeq E g s f

/-- [re.regex.construct]/18: `basic_regex(initializer_list<charT> il,
flag_type f = ECMAScript)`: "Same as `basic_regex(il.begin(), il.end(), f)`". -/
def ctorInitList (E : RegexEngine C L) (g : L.Locale) (il : List C) (f : SyntaxOptionType) :
    Throwing (BasicRegex E) := ctorRange E g il f

/-- [re.regex.construct]/2: *Preconditions* of `basic_regex(const charT* p,
flag_type f)`: "`[p, p + char_traits<charT>::length(p))` is a valid range";
`p` is given as the characters from `p` to the end of its array. -/
def ctorPtrPre [DecidableEq C] (nul : C) (p : List C) : Bool := hasTerminator nul p

/-- [re.regex.construct]/3–/5: `explicit basic_regex(const charT* p,
flag_type f = ECMAScript)`: constructed from the sequence
`[p, p + char_traits<charT>::length(p))`. -/
def ctorPtr [DecidableEq C] (E : RegexEngine C L) (g : L.Locale) (nul : C) (p : List C)
    (f : SyntaxOptionType) : Throwing (BasicRegex E) := ctorSeq E g (ntbs nul p) f

/-- [re.regex.construct]/6: *Preconditions* of `basic_regex(const charT* p,
size_t len, flag_type f)`: "`[p, p + len)` is a valid range". -/
def ctorPtrLenPre (p : List C) (len : Nat) : Bool := len ≤ p.length

/-- [re.regex.construct]/7–/9: `basic_regex(const charT* p, size_t len,
flag_type f = ECMAScript)`: constructed from the sequence `[p, p + len)`. -/
def ctorPtrLen (E : RegexEngine C L) (g : L.Locale) (p : List C) (len : Nat)
    (f : SyntaxOptionType) : Throwing (BasicRegex E) := ctorSeq E g (p.take len) f

/-- [re.regex.construct]/4, /8, /13, /16: *Postconditions*: "`flags()`
returns `f`. `mark_count()` returns the number of marked sub-expressions
within the expression"; and the object is the conversion of `s`. -/
theorem ctorSeq_ok (g : L.Locale) (s : List C) (f : SyntaxOptionType) (r : BasicRegex E)
    (h : ctorSeq E g s f = .ok r) :
    r.flags = f ∧ ∃ c, E.compile (RegexTraits.ctor g) s f = .ok c ∧ r.expr = some c ∧
      r.markCount = E.markCount c := by
  unfold ctorSeq at h
  simp only at h
  split at h
  · rename_i c hc
    cases h
    exact ⟨rfl, c, hc, rfl, rfl⟩
  · cases h

/-- [re.regex.construct]/5, /9, /14, /17: *Throws*: `regex_error` exactly
when the sequence is not a valid regular expression. -/
theorem ctorSeq_throws_iff (g : L.Locale) (s : List C) (f : SyntaxOptionType) :
    (∃ e, ctorSeq E g s f = .error e) ↔ ¬ IsValidRegex E (RegexTraits.ctor g) s f := by
  simp only [ctorSeq, IsValidRegex]
  cases hc : E.compile (RegexTraits.ctor g) s f <;> simp

/-- [re.regex.general]/3, [re.regex.construct]/5: the exception thrown
carries the engine's error code. -/
theorem ctorSeq_error_code (g : L.Locale) (s : List C) (f : SyntaxOptionType) (e : RegexError)
    (h : ctorSeq E g s f = .error e) :
    E.compile (RegexTraits.ctor g) s f = .error e.code := by
  unfold ctorSeq at h
  simp only at h
  split at h
  · cases h
  · rename_i e' he
    cases h
    exact he

/-- [re.regex.construct]/10: `basic_regex(const basic_regex& e)`. -/
def ctorCopy (e : BasicRegex E) : BasicRegex E := e

/-- [re.regex.construct]/10: *Postconditions*: "`flags()` and
`mark_count()` return `e.flags()` and `e.mark_count()`, respectively." -/
theorem ctorCopy_post (e : BasicRegex E) :
    (ctorCopy e).flags = e.flags ∧ (ctorCopy e).markCount = e.markCount := ⟨rfl, rfl⟩

/-- [re.regex.construct]/11, [re.regex.assign]/2: the postcondition of the
move constructor and move assignment: `flags()` and `mark_count()` return
the values that `e.flags()` and `e.mark_count()` had before the operation.
Nothing is required of `e` afterwards beyond being "in a valid state with
unspecified value". -/
def MovePost (eBefore result : BasicRegex E) : Prop :=
  result.flags = eBefore.flags ∧ result.markCount = eBefore.markCount

/-- [re.regex.construct]/11: `basic_regex(basic_regex&& e) noexcept`: the
pair is (the new object, the state of `e` afterwards); the latter is the
implementation's unspecified choice `residue`. -/
def ctorMove (e residue : BasicRegex E) : BasicRegex E × BasicRegex E := (e, residue)

/-- [re.regex.construct]/11: *Postconditions* of the move constructor. -/
theorem ctorMove_post (e residue : BasicRegex E) : MovePost e (ctorMove e residue).1 :=
  ⟨rfl, rfl⟩

/-! ### [re.regex.assign] -/

/-- The outcome of an assignment that may throw: the state of `*this`
afterwards and the exception, if any. *Returns*: `*this` (the first
component) when no exception is thrown. -/
abbrev AssignResult (E : RegexEngine C L) := BasicRegex E × Option RegexError

/-- [re.regex.assign]/1: `operator=(const basic_regex& e)`. -/
def opAssignCopy (_r e : BasicRegex E) : BasicRegex E := e

/-- [re.regex.assign]/1: *Postconditions*. -/
theorem opAssignCopy_post (r e : BasicRegex E) :
    (opAssignCopy r e).flags = e.flags ∧ (opAssignCopy r e).markCount = e.markCount :=
  ⟨rfl, rfl⟩

/-- [re.regex.assign]/2: `operator=(basic_regex&& e) noexcept`: the pair is
(`*this` afterwards, `e` afterwards), `e` being left "in a valid state with
unspecified value" `residue`. -/
def opAssignMove (_r e residue : BasicRegex E) : BasicRegex E × BasicRegex E := (e, residue)

/-- [re.regex.assign]/2: *Postconditions*. -/
theorem opAssignMove_post (r e residue : BasicRegex E) :
    MovePost e (opAssignMove r e residue).1 := ⟨rfl, rfl⟩

/-- [re.regex.assign]/10–/13: `assign(const basic_string<charT, ST, SA>& s,
flag_type f = ECMAScript)`: "Assigns the regular expression contained in the
string `s`, interpreted according the flags specified in `f`. If an
exception is thrown, `*this` is unchanged." *Throws* `regex_error` if `s`
is not a valid regular expression. -/
def assignString (r : BasicRegex E) (s : List C) (f : SyntaxOptionType) : AssignResult E :=
  match E.compile r.traits s f with
  | .ok c => ({ r with storedFlags := f, expr := some c }, none)
  | .error e => (r, some (RegexError.ctor e))

/-- [re.regex.assign]/10: "If an exception is thrown, `*this` is
unchanged." -/
theorem assignString_throw_unchanged (r : BasicRegex E) (s : List C) (f : SyntaxOptionType)
    (e : RegexError) (h : (assignString r s f).2 = some e) : (assignString r s f).1 = r := by
  unfold assignString at h ⊢
  split
  · rename_i c hc; rw [hc] at h; cases h
  · rfl

/-- [re.regex.assign]/11: *Postconditions*: "If no exception is thrown,
`flags()` returns `f` and `mark_count()` returns the number of marked
sub-expressions within the expression." -/
theorem assignString_ok (r : BasicRegex E) (s : List C) (f : SyntaxOptionType)
    (h : (assignString r s f).2 = none) :
    (assignString r s f).1.flags = f ∧
    ∃ c, E.compile r.traits s f = .ok c ∧ (assignString r s f).1.expr = some c ∧
      (assignString r s f).1.markCount = E.markCount c := by
  simp only [assignString] at h ⊢
  cases hc : E.compile r.traits s f with
  | ok c => exact ⟨rfl, c, rfl, rfl, rfl⟩
  | error e => rw [hc] at h; cases h

/-- [re.regex.assign]/13: *Throws*: `regex_error` exactly when `s` is not a
valid regular expression. -/
theorem assignString_throws_iff (r : BasicRegex E) (s : List C) (f : SyntaxOptionType) :
    (assignString r s f).2.isSome = true ↔ ¬ IsValidRegex E r.traits s f := by
  simp only [assignString, IsValidRegex]
  cases hc : E.compile r.traits s f <;> simp

/-- [re.regex.assign]/6: `assign(const basic_regex& e)`: "Equivalent to:
`return *this = e;`". -/
def assignCopy (r e : BasicRegex E) : BasicRegex E := opAssignCopy r e

/-- [re.regex.assign]/7: `assign(basic_regex&& e) noexcept`: "Equivalent
to: `return *this = std::move(e);`". -/
def assignMove (r e residue : BasicRegex E) : BasicRegex E × BasicRegex E :=
  opAssignMove r e residue

/-- [re.regex.assign]/8: `assign(const charT* p, flag_type f = ECMAScript)`:
"Equivalent to: `return assign(string_type(p), f);`". -/
def assignPtr [DecidableEq C] (r : BasicRegex E) (nul : C) (p : List C)
    (f : SyntaxOptionType) : AssignResult E := assignString r (ntbs nul p) f

/-- [re.regex.assign]/9: `assign(const charT* p, size_t len, flag_type f =
ECMAScript)`: "Equivalent to: `return assign(string_type(p, len), f);`". -/
def assignPtrLen (r : BasicRegex E) (p : List C) (len : Nat) (f : SyntaxOptionType) :
    AssignResult E := assignString r (p.take len) f

/-- [re.regex.assign]/14: `assign(InputIterator first, InputIterator last,
flag_type f = ECMAScript)`: "Equivalent to: `return
assign(string_type(first, last), f);`". -/
def assignRange (r : BasicRegex E) (s : List C) (f : SyntaxOptionType) : AssignResult E :=
  assignString r s f

/-- [re.regex.assign]/15: `assign(initializer_list<charT> il, flag_type f =
ECMAScript)`: "Equivalent to: `return assign(il.begin(), il.end(), f);`". -/
def assignInitList (r : BasicRegex E) (il : List C) (f : SyntaxOptionType) : AssignResult E :=
  assignRange r il f

/-- [re.regex.assign]/3: `operator=(const charT* p)`: "Equivalent to:
`return assign(p);`" (so with the default flags `ECMAScript`). -/
def opAssignPtr [DecidableEq C] (I : SyntaxOptionImpl) (r : BasicRegex E) (nul : C)
    (p : List C) : AssignResult E := assignPtr r nul p (defaultFlags I)

/-- [re.regex.assign]/4: `operator=(initializer_list<charT> il)`:
"Equivalent to: `return assign(il.begin(), il.end());`". -/
def opAssignInitList (I : SyntaxOptionImpl) (r : BasicRegex E) (il : List C) : AssignResult E :=
  assignRange r il (defaultFlags I)

/-- [re.regex.assign]/5: `operator=(const basic_string<charT, ST, SA>& s)`:
"Equivalent to: `return assign(s);`". -/
def opAssignString (I : SyntaxOptionImpl) (r : BasicRegex E) (s : List C) : AssignResult E :=
  assignString r s (defaultFlags I)

/-- [re.regex.assign]/3–/5, /8–/9, /14–/15: every sequence-taking
assignment is `assign(string_type(...), f)` on the designated characters. -/
theorem assign_family [DecidableEq C] (I : SyntaxOptionImpl) (r : BasicRegex E) (nul : C)
    (p : List C) (len : Nat) (f : SyntaxOptionType) :
    assignPtr r nul p f = assignString r (ntbs nul p) f ∧
    assignPtrLen r p len f = assignString r (p.take len) f ∧
    assignInitList r p f = assignString r p f ∧
    opAssignPtr I r nul p = assignString r (ntbs nul p) (I.elem .ECMAScript) ∧
    opAssignInitList I r p = assignString r p (I.elem .ECMAScript) ∧
    opAssignString I r p = assignString r p (I.elem .ECMAScript) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- [re.regex.assign]/3–/5 with [re.synopt]/1: the default flags select the
ECMAScript grammar, whatever the implementation's bit assignment. -/
theorem defaultFlags_grammar (I : SyntaxOptionImpl) :
    I.test (defaultFlags I) .ECMAScript = true := by
  simpa [defaultFlags, flagConstant, BitmaskImpl.set] using I.test_set_self 0 .ECMAScript

/-! ### [re.regex.locale] -/

/-- [re.regex.locale]/1: `imbue(loc)`: "Returns the result of
`traits_inst.imbue(loc)` ... After a call to `imbue` the `basic_regex`
object does not match any character sequence." The pair is (return value,
new state). -/
def imbue (r : BasicRegex E) (loc : L.Locale) : L.Locale × BasicRegex E :=
  let (old, tr) := r.traits.imbue loc
  (old, { r with traits := tr, expr := none })

/-- [re.regex.locale]/2: `getloc()`: "Returns the result of
`traits_inst.getloc()`". -/
def getloc (r : BasicRegex E) : L.Locale := r.traits.getloc

/-- [re.regex.locale]/1: after `imbue` the object matches nothing, and the
call returns the previous locale. -/
theorem imbue_post (r : BasicRegex E) (loc : L.Locale) :
    (r.imbue loc).2.MatchesNothing ∧ (r.imbue loc).1 = r.getloc ∧
    (r.imbue loc).2.getloc = loc := by
  refine ⟨?_, rfl, rfl⟩
  intro s ⟨c, h, _⟩
  cases h

/-- [re.regex.locale]/2 with [re.traits]/18: a default-constructed object
reports the global locale in effect at construction. -/
theorem getloc_ctorDefault (g : L.Locale) (f : SyntaxOptionType) :
    (ctorDefault (E := E) g f).getloc = g := rfl

/-! ### [re.regex.swap], [re.regex.nonmemb] -/

/-- [re.regex.swap]/1: `void swap(basic_regex& e)`: "Swaps the contents of
the two regular expressions." Input and output are (`*this`, `e`). -/
def swap (p : BasicRegex E × BasicRegex E) : BasicRegex E × BasicRegex E := (p.2, p.1)

/-- [re.regex.swap]/2: *Postconditions*: "`*this` contains the regular
expression that was in `e`, `e` contains the regular expression that was in
`*this`." -/
theorem swap_post (a b : BasicRegex E) : (swap (a, b)).1 = b ∧ (swap (a, b)).2 = a := ⟨rfl, rfl⟩

/-- [re.regex.swap]/2: swapping twice restores both objects. -/
theorem swap_swap (p : BasicRegex E × BasicRegex E) : swap (swap p) = p := rfl

/-- [re.regex.swap]/3: *Complexity*: "Constant time." -/
def swapComplexity : ComplexityBound := .constantTime

/-- [re.regex.nonmemb]/1: `swap(basic_regex& lhs, basic_regex& rhs)`:
"Calls `lhs.swap(rhs)`." -/
def nonMemberSwap (lhs rhs : BasicRegex E) : BasicRegex E × BasicRegex E := swap (lhs, rhs)

end BasicRegex

/-! ### A sample engine, for checks -/

namespace Sample

/-- A toy engine: the "expression" is a literal, valid when its parentheses
balance; marked sub-expressions are the `(`s. Used only to exercise the
specification. -/
def engine : RegexEngine Char env where
  Compiled := List Char
  compile := fun _ s _ =>
    let depth := s.foldl (fun (d : Option Nat) c =>
      match d with
      | none => none
      | some n => if c == '(' then some (n + 1)
                  else if c == ')' then (if n == 0 then none else some (n - 1)) else some n)
      (some 0)
    if depth == some 0 then .ok s else .error .error_paren
  markCount := fun s => s.count '('
  Matches := fun c s => s = c.filter fun ch => ch != '(' && ch != ')'

/-- Abbreviation used by the checks below; not a draft entity. -/
private abbrev SI := sampleSyntaxImpl
/-- Abbreviation used by the checks below; not a draft entity. -/
private def mk (s : String) := BasicRegex.ctorString engine () s.toList (BasicRegex.defaultFlags SI)

#guard (mk "(a)(b)").toOption.map (·.markCount) == some 2
#guard (mk "(a)(b)").toOption.map (·.flags) == some (SI.elem .ECMAScript)
#guard match mk "(a" with | .error e => e.code == .error_paren | .ok _ => false
#guard (BasicRegex.ctorDefault (E := engine) ()).markCount == 0
#guard BasicRegex.ctorPtrPre '\x00' "ab\x00".toList && !BasicRegex.ctorPtrPre '\x00' "ab".toList
#guard BasicRegex.ctorPtrLenPre "abc".toList 3 && !BasicRegex.ctorPtrLenPre "abc".toList 4
#guard (BasicRegex.ctorPtr engine () '\x00' "(x)\x00(y".toList 0).toOption.map (·.markCount) == some 1
#guard (BasicRegex.ctorPtrLen engine () "(x)(y".toList 3 0).toOption.map (·.markCount) == some 1
-- [re.regex.assign]/10: a failed `assign` leaves the object unchanged.
#guard match mk "(a)" with
  | .ok r => let (r', ex) := r.assignString ")".toList 0
             ex.map (·.code) == some .error_paren && r'.markCount == 1 && r'.flags == r.flags
  | .error _ => false
#guard match mk "(a)" with
  | .ok r => let (r', ex) := BasicRegex.opAssignString SI r "((b))c".toList
             ex.isNone && r'.markCount == 2
  | .error _ => false
-- [re.regex.locale]/1: after `imbue`, there are no marked sub-expressions left.
#guard match mk "(a)" with
  | .ok r => (r.imbue ()).2.markCount == 0
  | .error _ => false

end Sample

end CppStd.Text.Part05
