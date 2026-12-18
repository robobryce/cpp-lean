import CppStd.Support.Part02.New

/-!
# [alloc.errors] Storage allocation errors, [new.handler]
-/

namespace CppStd.Support.Part02

/-! ## [exception]/1–2: the model of a standard exception class -/

/-- A standard library class derived from `exception` ([exception]/1–2): it
has publicly accessible non-throwing default constructor, copy constructor and
copy assignment operator (unless the synopsis shows other constructors) and
a `what()` whose return value is an implementation-defined NTBS. -/
structure ExceptionClass where
  /-- Name of the class. -/
  name : String
  /-- Names of the direct base classes. -/
  bases : List String
  /-- The implementation-defined NTBS returned by `what()`. -/
  what : String
  deriving Repr, DecidableEq, Inhabited

/-- The standard exception classes whose types of thrown objects are defined
in [support.dynamic], [support.rtti] and [support.exception]. -/
inductive StdExceptionName where
  /-- `std::exception` ([exception]). -/
  | exception
  /-- `std::bad_alloc` ([bad.alloc]). -/
  | bad_alloc
  /-- `std::bad_array_new_length` ([new.badlength]). -/
  | bad_array_new_length
  /-- `std::bad_cast` ([bad.cast]). -/
  | bad_cast
  /-- `std::bad_typeid` ([bad.typeid]). -/
  | bad_typeid
  /-- `std::bad_exception` ([bad.exception]). -/
  | bad_exception
  deriving Repr, DecidableEq, Inhabited

/-- The direct base classes of each standard exception class, as shown by
the class definitions of this clause. -/
def StdExceptionName.bases : StdExceptionName → List StdExceptionName
  | .exception => []
  | .bad_alloc => [.exception]
  | .bad_array_new_length => [.bad_alloc]
  | .bad_cast => [.exception]
  | .bad_typeid => [.exception]
  | .bad_exception => [.exception]

/-- The distance from `exception` in the class hierarchy of this clause. -/
def StdExceptionName.depth : StdExceptionName → Nat
  | .exception => 0
  | .bad_array_new_length => 2
  | _ => 1

/-- The name of the class as written in C++. -/
def StdExceptionName.name : StdExceptionName → String
  | .exception => "exception"
  | .bad_alloc => "bad_alloc"
  | .bad_array_new_length => "bad_array_new_length"
  | .bad_cast => "bad_cast"
  | .bad_typeid => "bad_typeid"
  | .bad_exception => "bad_exception"

/-- Derivation from `exception` with a fuel: after `depth n` steps every
chain of base classes has been exhausted. -/
def StdExceptionName.derivesAux : Nat → StdExceptionName → Bool
  | 0, n => n == .exception
  | fuel + 1, n => n == .exception || n.bases.any (StdExceptionName.derivesAux fuel)

/-- The deepest class of this clause is `bad_array_new_length`, two derivations
below `exception`. -/
theorem StdExceptionName.depth_le_two (n : StdExceptionName) : n.depth ≤ 2 := by cases n <;> decide

/-- Whether the class derives, directly or indirectly, from `exception`: a
search with fuel 2, which covers every chain of the hierarchy
(`depth_le_two`). -/
def StdExceptionName.derivesFromException (n : StdExceptionName) : Bool :=
  StdExceptionName.derivesAux 2 n

#guard StdExceptionName.bad_array_new_length.derivesFromException = true
#guard StdExceptionName.bad_cast.derivesFromException = true
#guard StdExceptionName.exception.derivesFromException = true

/-- The implementation-defined `what()` of each standard exception class. -/
def StdExceptionName.what : StdExceptionName → String
  | .exception => "std::exception"
  | .bad_alloc => "std::bad_alloc"
  | .bad_array_new_length => "std::array_new_length"
  | .bad_cast => "std::bad_cast"
  | .bad_typeid => "std::bad_typeid"
  | .bad_exception => "std::bad_exception"

/-- The `ExceptionClass` model of a standard exception class. -/
def StdExceptionName.toClass (n : StdExceptionName) : ExceptionClass :=
  { name := n.name, bases := n.bases.map StdExceptionName.name, what := n.what }

/-- [exception]/2: copying an object of a standard exception class preserves
`what()` (the postcondition `strcmp(lhs.what(), rhs.what()) == 0`), so the
copy of a class is the class itself. -/
def ExceptionClass.copy (c : ExceptionClass) : ExceptionClass := c

theorem ExceptionClass.copy_what (c : ExceptionClass) : (copy c).what = c.what := rfl

/-! ## [bad.alloc] Class `bad_alloc` -/

/-- [bad.alloc]/1, [new.badlength]/1, [bad.cast]/1, [bad.typeid]/1,
[bad.exception]/1: the kinds of error the implementation reports by
throwing a standard exception class. -/
inductive ThrownFor where
  /-- A failure to allocate storage ([bad.alloc]/1). -/
  | allocationFailure
  /-- An attempt to allocate an array of size less than zero or greater than
  an implementation-defined limit ([new.badlength]/1). -/
  | arrayLength
  /-- The execution of an invalid `dynamic_cast` expression ([bad.cast]/1). -/
  | invalidDynamicCast
  /-- A null pointer in a `typeid` expression ([bad.typeid]/1). -/
  | nullPointerInTypeid
  /-- The currently active exception object fails to copy
  ([bad.exception]/1). -/
  | copyFailure
  deriving Repr, DecidableEq, Inhabited

/-- The class whose objects are thrown to report each kind of error. -/
def ThrownFor.thrownType : ThrownFor → StdExceptionName
  | .allocationFailure => .bad_alloc
  | .arrayLength => .bad_array_new_length
  | .invalidDynamicCast => .bad_cast
  | .nullPointerInTypeid => .bad_typeid
  | .copyFailure => .bad_exception

/-- Every class thrown to report an error derives from `exception`, as the
class definitions `class X : public exception` require. -/
theorem ThrownFor.thrownType_derivesFromException (f : ThrownFor) :
    f.thrownType.derivesFromException = true := by cases f <;> rfl

/-- [bad.alloc]/2: `bad_alloc::what()` returns an implementation-defined
NTBS. -/
def badAllocWhat : ExceptionClass → String := ExceptionClass.what

#guard (StdExceptionName.bad_alloc.toClass).bases == ["exception"]

/-! ## [new.badlength] Class `bad_array_new_length` -/

/-- The implementation-defined maximum size of an allocated object
([expr.new], [implimits]). -/
structure NewLengthLimit where
  /-- The limit. -/
  maxObjectSize : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [new.badlength]/1: `bad_array_new_length` is thrown for an attempt to
allocate an array of size less than zero or greater than the
implementation-defined maximum size of an allocated object. -/
def throwsBadArrayNewLength (lim : NewLengthLimit) (n : Int) : Bool :=
  n < 0 || (lim.maxObjectSize : Int) < n

#guard throwsBadArrayNewLength ⟨16⟩ (-1) = true
#guard throwsBadArrayNewLength ⟨16⟩ 17 = true
#guard throwsBadArrayNewLength ⟨16⟩ 16 = false
#guard throwsBadArrayNewLength ⟨16⟩ 0 = false

theorem throwsBadArrayNewLength_of_nonneg_le {lim : NewLengthLimit} {n : Nat}
    (h : n ≤ lim.maxObjectSize) : throwsBadArrayNewLength lim n = false := by
  simp [throwsBadArrayNewLength, Int.ofNat_lt, h]

/-- [new.badlength]/2: `bad_array_new_length::what()` returns an
implementation-defined NTBS; the class derives from `bad_alloc`. -/
theorem bad_array_new_length_base : (StdExceptionName.bad_array_new_length.toClass).bases = ["bad_alloc"] := by decide

/-! ## [new.handler] Type `new_handler` -/

/-- [new.handler]/1: `new_handler` is the type of a handler function to be
called by `operator new` or `operator new[]` when they cannot satisfy a
request for additional storage: in the default loop it is only called after
an attempt has failed. -/
theorem DefaultAlloc.handler_called_after_failure (attempt : Attempt σ)
    (handler : Handler σ) (req : AllocRequest) (array : Bool) {s : σ} {r : CallResult σ}
    (h : DefaultAlloc attempt handler req array s r) {s' : σ} (hr : r = .throwsBadAlloc s') :
    attempt s' req = none ∧ handler s' = .throwsBadAlloc := by
  induction h with
  | noHandler a h => injection hr with e; subst e; exact ⟨a, h⟩
  | handlerReturns _ _ _ ih => exact ih hr
  | success a => cases hr
  | handlerStops a h => cases hr

/-- [new.handler]/2 (Required): a `new_handler` shall perform one of the
following: make more storage available and return; throw `bad_alloc` or a
class derived from it; terminate without returning. Every handler step is
one of these. -/
theorem HandlerStep.cases (h : HandlerStep σ) :
    (∃ s', h = .returned s') ∨ h = .throwsBadAlloc ∨ h = .doesNotReturn := by
  cases h with
  | returned s' => exact Or.inl ⟨s', rfl⟩
  | throwsBadAlloc => exact Or.inr (Or.inl rfl)
  | doesNotReturn => exact Or.inr (Or.inr rfl)

/-! ## [set.new.handler] `set_new_handler`, [get.new.handler] `get_new_handler` -/

/-- The current `new_handler` of a program: a null pointer value or a
handler function. -/
structure NewHandlerState (σ : Type) where
  /-- The current `new_handler`. -/
  handler : Option (Handler σ)

/-- [set.new.handler]/3 (Remarks): the initial `new_handler` is a null
pointer. -/
def initialNewHandlerState (σ : Type) : NewHandlerState σ := ⟨none⟩

/-- [set.new.handler]/1–2: establishes `new_p` as the current
`new_handler` and returns the previous `new_handler`. -/
def setNewHandler (s : NewHandlerState σ) (new_p : Option (Handler σ)) :
    NewHandlerState σ × Option (Handler σ) := (⟨new_p⟩, s.handler)

/-- [get.new.handler]/1: returns the current `new_handler` (which can be a
null pointer value). -/
def getNewHandler (s : NewHandlerState σ) : Option (Handler σ) := s.handler

/-- The returned value is the previous handler. -/
theorem setNewHandler_returns_previous (s : NewHandlerState σ) (h : Option (Handler σ)) :
    (setNewHandler s h).2 = getNewHandler s := rfl

/-- After `set_new_handler(p)`, `get_new_handler()` is `p`. -/
theorem getNewHandler_setNewHandler (s : NewHandlerState σ) (h : Option (Handler σ)) :
    getNewHandler (setNewHandler s h).1 = h := rfl

/-- Round trip: setting twice returns each previous handler in turn. -/
theorem setNewHandler_setNewHandler (s : NewHandlerState σ) (h₁ h₂ : Option (Handler σ)) :
    setNewHandler (setNewHandler s h₁).1 h₂ = (⟨h₂⟩, h₁) := rfl

/-- [new.delete.single]/3: the default allocation loop uses the current
handler; a null `new_handler` is the `nullHandler` that throws `bad_alloc`. -/
theorem currentHandler_initial (σ : Type) : currentHandler σ (initialNewHandlerState σ).handler = nullHandler σ := rfl

theorem currentHandler_set (σ : Type) (h : Handler σ) :
    currentHandler σ (some h) = h := rfl

end CppStd.Support.Part02
