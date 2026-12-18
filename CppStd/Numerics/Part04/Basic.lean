import CppStd.Core

/-!
# [numarray] Numeric arrays — shared vocabulary and [valarray.syn]

The abstract model used by the whole unit:

* a `valarray<T>` *value* is a finite sequence of `T` (`Valarray T`);
* the operations the draft requires of `T` ("the indicated operator can be
  applied to operands of type `T`") are supplied by an `ElementType T`
  parameter; an operation that is not available makes the instantiation
  ill-formed (*Mandates*);
* the outcome of a call whose preconditions can fail is an `Outcome`.
-/

namespace CppStd.Numerics.Part04

/-! ## Outcomes of library calls -/

/-- Outcome of evaluating a library call ([structure.specifications]/3):
a result, undefined behavior (a violated *Preconditions* element), or a
contract violation (a violated *Hardened preconditions* element in a hardened
implementation). -/
inductive Outcome (α : Type) where
  | ok (a : α)
  | undefined
  | contractViolation
  deriving Repr, DecidableEq

namespace Outcome

/-- The behavior class of an outcome ([defns.undefined]). A contract
violation is defined behavior (the contract-violation handler runs). -/
def behavior {α : Type} : Outcome α → BehaviorClass
  | .undefined => .undefined
  | _ => .defined

/-- The result, when there is one. -/
def result? {α : Type} : Outcome α → Option α
  | .ok a => some a
  | _ => none

/-- Apply a function to the result. -/
def map {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .ok a => .ok (f a)
  | .undefined => .undefined
  | .contractViolation => .contractViolation

/-- Sequence two calls. -/
def bind {α β : Type} (o : Outcome α) (f : α → Outcome β) : Outcome β :=
  match o with
  | .ok a => f a
  | .undefined => .undefined
  | .contractViolation => .contractViolation

/-- A *Preconditions* element ([structure.specifications]/3.3): if the
condition does not hold the behavior is undefined. -/
def expects {α : Type} (c : Bool) (k : Outcome α) : Outcome α :=
  if c then k else .undefined

/-- A *Hardened preconditions* element ([structure.specifications]/3.4): in a
hardened implementation a violation is a contract violation, otherwise the
behavior is undefined. -/
def hardExpects {α : Type} (hardened : Bool) (c : Bool) (k : Outcome α) : Outcome α :=
  if c then k else if hardened then .contractViolation else .undefined

/-- [structure.specifications]/3: Supporting lemma for the preceding declaration (`expects_true`). -/
theorem expects_true {α : Type} (k : Outcome α) : expects true k = k := rfl
/-- [structure.specifications]/3: Supporting lemma for the preceding declaration (`expects_false`). -/
theorem expects_false {α : Type} (k : Outcome α) : expects false k = .undefined := rfl

/-- A hardened precondition never yields undefined behavior by itself in a
hardened implementation. -/
theorem hardExpects_hardened_defined {α : Type} (c : Bool) (a : α) :
    (hardExpects true c (.ok a)).behavior = .defined := by
  cases c <;> rfl

end Outcome

/-- A *Mandates* element ([structure.specifications]/3.2): the program is
ill-formed if the condition does not hold. -/
def mandates (c : Bool) : Conformance :=
  if c then .wellFormed else .illFormed

/-- [structure.specifications]/3: Supporting lemma for the preceding declaration (`mandates_wellFormed_iff`). -/
theorem mandates_wellFormed_iff (c : Bool) : mandates c = .wellFormed ↔ c = true := by
  cases c <;> simp [mandates]

/-! ## Operators applied element-wise -/

/-- The ten binary operators that [valarray.syn], [valarray.cassign] and
[valarray.binary] lift to arrays: `* / % + - ^ & | << >>`. -/
inductive BinaryOp where
  | mul | div | mod | add | sub | xor | and | or | shl | shr
  deriving Repr, DecidableEq

/-- All binary operators, in synopsis order ([valarray.syn]). -/
def BinaryOp.all : List BinaryOp :=
  [.mul, .div, .mod, .add, .sub, .xor, .and, .or, .shl, .shr]

/-- The spelling of the operator. -/
def BinaryOp.spelling : BinaryOp → String
  | .mul => "*" | .div => "/" | .mod => "%" | .add => "+" | .sub => "-"
  | .xor => "^" | .and => "&" | .or => "|" | .shl => "<<" | .shr => ">>"

/-- The spelling of the corresponding compound assignment ([valarray.cassign]). -/
def BinaryOp.compoundSpelling (o : BinaryOp) : String := o.spelling ++ "="

/-- [structure.specifications]/3: Supporting lemma for the preceding declaration (`BinaryOp.mem_all`). -/
theorem BinaryOp.mem_all (o : BinaryOp) : o ∈ BinaryOp.all := by
  cases o <;> decide

/-- The eight operators of [valarray.comparison] ("Logical operators"):
`== != < > <= >= && ||`, each producing `valarray<bool>`. -/
inductive LogicalOp where
  | eq | ne | lt | gt | le | ge | land | lor
  deriving Repr, DecidableEq

/-- All logical operators, in the order of [valarray.comparison]. -/
def LogicalOp.all : List LogicalOp := [.eq, .ne, .lt, .gt, .le, .ge, .land, .lor]

/-- The spelling of the operator. -/
def LogicalOp.spelling : LogicalOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .land => "&&" | .lor => "||"

/-- [structure.specifications]/3: Supporting lemma for the preceding declaration (`LogicalOp.mem_all`). -/
theorem LogicalOp.mem_all (o : LogicalOp) : o ∈ LogicalOp.all := by
  cases o <;> decide

/-- The unary operators of [valarray.unary] that produce `valarray<T>`:
`+ - ~`. (`!` produces `valarray<bool>` and is modelled separately.) -/
inductive UnaryOp where
  | plus | minus | compl
  deriving Repr, DecidableEq

/-- The one-argument functions of [valarray.transcend]. -/
inductive UnaryFn where
  | abs | acos | asin | atan | cos | cosh | exp | log | log10 | sin | sinh | sqrt | tan | tanh
  deriving Repr, DecidableEq

/-- All one-argument functions, in synopsis order. -/
def UnaryFn.all : List UnaryFn :=
  [.abs, .acos, .asin, .atan, .cos, .cosh, .exp, .log, .log10, .sin, .sinh, .sqrt, .tan, .tanh]

/-- The two-argument functions of [valarray.transcend]: `atan2`, `pow`. -/
inductive BinaryFn where
  | atan2 | pow
  deriving Repr, DecidableEq

/-- The operations on the element type `T` that the clause refers to.
`none` means that the operator (function) cannot be applied to operands of
type `T`, or that its result is not `T` (`bool`) and cannot be unambiguously
implicitly converted to it; then the *Mandates* elements of the members
that use it are violated. The semantics of the operations themselves are
owned by [expr] / [c.math] / the user's overloads and are parameters here. -/
structure ElementType (T : Type) where
  /-- `T()`: the value-initialized element ([dcl.init]); used by
  `valarray(size_t)`, `shift` and `resize`. -/
  valueInit : T
  /-- `a @ b` converted to `T` ([valarray.binary]/1). -/
  binary : BinaryOp → Option (T → T → T)
  /-- `a @= b`: the new value of `a` ([valarray.cassign]/1, /6;
  [valarray.members]/5 for `+=`). -/
  compound : BinaryOp → Option (T → T → T)
  /-- `a @ b` converted to `bool` ([valarray.comparison]/1). -/
  logical : LogicalOp → Option (T → T → Bool)
  /-- `@a` converted to `T` ([valarray.unary]/1). -/
  unary : UnaryOp → Option (T → T)
  /-- `!a` converted to `bool` ([valarray.unary]/1). -/
  lnot : Option (T → Bool)
  /-- The unique function found by an unqualified call `f(a)`
  ([valarray.transcend]/1). -/
  unaryFn : UnaryFn → Option (T → T)
  /-- The unique function found by an unqualified call `f(a, b)`
  ([valarray.transcend]/1). -/
  binaryFn : BinaryFn → Option (T → T → T)

/-! ## The abstract value of an array -/

/-- [template.valarray.overview]/1: `valarray<T>` is a one-dimensional smart
array, with elements numbered sequentially from zero; a representation of
the mathematical concept of an ordered set of values. -/
structure Valarray (T : Type) where
  /-- The elements, element `0` first. -/
  elems : List T
  deriving Repr, DecidableEq

namespace Valarray
variable {T : Type}

/-- [valarray.members]/3 `size()`: the number of elements in the array. -/
def size (v : Valarray T) : Nat := v.elems.length

/-- The element numbered `i`, if it exists. -/
def get? (v : Valarray T) (i : Nat) : Option T := v.elems[i]?

/-- [valarray.members]/3: Supporting lemma for the preceding declaration (`ext`). -/
@[ext] theorem ext {a b : Valarray T} (h : a.elems = b.elems) : a = b := by
  cases a; cases b; simp_all

/-- Element-wise image. -/
def map {U : Type} (f : T → U) (v : Valarray T) : Valarray U := ⟨v.elems.map f⟩

/-- Element-wise combination of corresponding elements. -/
def zipWith {U V : Type} (f : T → U → V) (a : Valarray T) (b : Valarray U) : Valarray V :=
  ⟨List.zipWith f a.elems b.elems⟩

/-- [valarray.members]/3: Supporting lemma for the preceding declaration (`size_map`). -/
@[simp] theorem size_map {U : Type} (f : T → U) (v : Valarray T) : (v.map f).size = v.size := by
  simp [map, size]

/-- [valarray.members]/3: Supporting lemma for the preceding declaration (`size_zipWith`). -/
theorem size_zipWith {U V : Type} (f : T → U → V) (a : Valarray T) (b : Valarray U)
    (h : a.size = b.size) : (zipWith f a b).size = a.size := by
  simp only [size] at h
  simp [zipWith, size, h]

/-- [valarray.members]/3: Supporting lemma for the preceding declaration (`get?_map`). -/
theorem get?_map {U : Type} (f : T → U) (v : Valarray T) (i : Nat) :
    (v.map f).get? i = (v.get? i).map f := by
  simp [map, get?]

/-- [valarray.members]/3: Supporting lemma for the preceding declaration (`get?_zipWith`). -/
theorem get?_zipWith {U V : Type} (f : T → U → V) (a : Valarray T) (b : Valarray U) (i : Nat)
    (x : T) (y : U) (hx : a.get? i = some x) (hy : b.get? i = some y) :
    (zipWith f a b).get? i = some (f x y) := by
  simp only [get?] at hx hy
  simp [zipWith, get?, List.getElem?_zipWith, hx, hy]

end Valarray

/-! ## [valarray.syn] Header `<valarray>` synopsis -/

/-- Kinds of entity declared by the header ([valarray.syn]/1). -/
inductive EntityKind where
  | classTemplate | class_ | functionTemplate
  deriving Repr, DecidableEq

/-- [valarray.syn]/1: the header defines five class templates (`valarray`,
`slice_array`, `gslice_array`, `mask_array`, `indirect_array`) and two
classes (`slice`, `gslice`). -/
def headerClasses : List (String × EntityKind) :=
  [("valarray", .classTemplate), ("slice", .class_), ("slice_array", .classTemplate),
   ("gslice", .class_), ("gslice_array", .classTemplate), ("mask_array", .classTemplate),
   ("indirect_array", .classTemplate)]

#guard (headerClasses.filter (·.2 == .classTemplate)).length == 5
#guard (headerClasses.filter (·.2 == .class_)).length == 2

/-- Kind of a parameter of a non-member function template of the synopsis. -/
inductive ParamKind where
  /-- `const valarray<T>&` -/
  | array
  /-- `const typename valarray<T>::value_type&` -/
  | value
  /-- `valarray<T>&` (only `swap`) -/
  | mutableArray
  deriving Repr, DecidableEq

/-- Result type of a non-member function template of the synopsis. -/
inductive ResultKind where
  | valarrayT | valarrayBool | void
  deriving Repr, DecidableEq

/-- One function template declaration of the synopsis ([valarray.syn]). -/
structure Signature where
  name : String
  params : List ParamKind
  result : ResultKind
  isNoexcept : Bool := false
  deriving Repr, DecidableEq

/-- The three overloads `(array, array)`, `(array, value)`, `(value, array)`
in which every binary operation of the synopsis is declared. -/
def binaryOverloads (name : String) (result : ResultKind) : List Signature :=
  [⟨name, [.array, .array], result, false⟩,
   ⟨name, [.array, .value], result, false⟩,
   ⟨name, [.value, .array], result, false⟩]

/-- [valarray.syn]: the non-member function templates declared by the
header, in the order of the synopsis: `swap`; the ten binary operators; the
eight logical operators (`&&`, `||` first, then the comparisons); and the
transcendentals. -/
def synopsis : List Signature :=
  [⟨"swap", [.mutableArray, .mutableArray], .void, true⟩]
  ++ BinaryOp.all.flatMap (fun o => binaryOverloads ("operator" ++ o.spelling) .valarrayT)
  ++ [LogicalOp.land, .lor, .eq, .ne, .lt, .gt, .le, .ge].flatMap
       (fun o => binaryOverloads ("operator" ++ o.spelling) .valarrayBool)
  ++ ["abs", "acos", "asin", "atan"].map (fun n => ⟨n, [.array], .valarrayT, false⟩)
  ++ binaryOverloads "atan2" .valarrayT
  ++ ["cos", "cosh", "exp", "log", "log10"].map (fun n => ⟨n, [.array], .valarrayT, false⟩)
  ++ binaryOverloads "pow" .valarrayT
  ++ ["sin", "sinh", "sqrt", "tan", "tanh"].map (fun n => ⟨n, [.array], .valarrayT, false⟩)

#guard synopsis.length == 1 + 30 + 24 + 14 + 6
#guard (synopsis.filter (·.result == .valarrayBool)).length == 24
#guard (synopsis.filter (·.isNoexcept)).map (·.name) == ["swap"]

/-- [valarray.syn]/3: any function returning a `valarray<T>` is permitted to
return an object of another type (a *replacement type*), provided all the
const member functions of `valarray<T>` other than `begin` and `end` are
also applicable to this type. Here applicability is realized by `eval`: the
array value the object stands for, on which every const member acts
([valarray.syn]/5 requires that a `valarray<T>` be constructible from it).
The type shall not add more than two levels of template nesting over the
most deeply nested argument type. -/
structure ReplacementType (T : Type) where
  /-- Objects of the replacement type. -/
  Carrier : Type
  /-- The `valarray<T>` an object converts to ([valarray.syn]/5). -/
  eval : Carrier → Valarray T
  /-- Levels of template nesting added over the most deeply nested argument
  type. -/
  addedNesting : Nat
  /-- [valarray.syn]/3: "shall not add more than two levels". -/
  addedNesting_le : addedNesting ≤ 2

/-- `valarray<T>` itself is trivially a permitted return type. -/
def ReplacementType.self (T : Type) : ReplacementType T :=
  ⟨Valarray T, id, 0, by decide⟩

/-- [valarray.syn]/3: a const member function of `valarray<T>` (given as a
function of the array value) applied to a replacement-type object. -/
def ReplacementType.applyConst {T α : Type} (R : ReplacementType T)
    (member : Valarray T → α) (r : R.Carrier) : α := member (R.eval r)

/-- [valarray.syn]/4: the type of an argument of an added overload. -/
inductive ArgType where
  | constValarrayRef | replacement
  deriving Repr, DecidableEq

/-- [valarray.syn]/4: the overloads an implementation with replacement types
shall provide for a function taking `n` arguments of type
`const valarray<T>&` (`n = 1` or `n = 2`): every combination of
`const valarray<T>&` and replacement types. -/
def requiredOverloads : Nat → List (List ArgType)
  | 0 => [[]]
  | n + 1 => (requiredOverloads n).flatMap
      (fun rest => [ArgType.constValarrayRef :: rest, ArgType.replacement :: rest])

#guard requiredOverloads 1 == [[.constValarrayRef], [.replacement]]
#guard (requiredOverloads 2).length == 4

/-- [valarray.syn]/4: there are `2^n` required overloads. -/
theorem requiredOverloads_length (n : Nat) : (requiredOverloads n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : ∀ l : List (List ArgType),
        (l.flatMap (fun rest => [ArgType.constValarrayRef :: rest, ArgType.replacement :: rest])).length
          = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, ih]; omega
    simp [requiredOverloads, this, ih, Nat.pow_succ]; omega

/-- [valarray.syn]/4: every combination occurs. -/
theorem mem_requiredOverloads (as : List ArgType) : as ∈ requiredOverloads as.length := by
  induction as with
  | nil => simp [requiredOverloads]
  | cons a as ih =>
    simp only [List.length_cons, requiredOverloads, List.mem_flatMap]
    exact ⟨as, ih, by cases a <;> simp⟩

/-- [valarray.syn]/4: the added overload of a one-argument function
`f(const valarray<T>&)` for a replacement type is "identical": it computes
what `f` computes on the array the argument stands for. -/
def liftUnary {T α : Type} (R : ReplacementType T) (f : Valarray T → α) : R.Carrier → α :=
  fun r => f (R.eval r)

/-- [valarray.syn]/4: the added overloads of a two-argument function for
every combination of `const valarray<T>&` and replacement types. -/
def liftBinary {T α : Type} (R₁ R₂ : ReplacementType T) (f : Valarray T → Valarray T → α) :
    R₁.Carrier → R₂.Carrier → α :=
  fun a b => f (R₁.eval a) (R₂.eval b)

/-- [valarray.syn]/5: an implementation shall allow a `valarray<T>` to be
constructed from a replacement type. -/
def Valarray.ofReplacement {T : Type} (R : ReplacementType T) (r : R.Carrier) : Valarray T :=
  R.eval r

/-- With `valarray<T>` itself as the "replacement", the added overloads are
the original functions. -/
theorem liftBinary_self {T α : Type} (f : Valarray T → Valarray T → α) :
    liftBinary (ReplacementType.self T) (ReplacementType.self T) f = f := rfl

/-- Result of a library function of this subclause as far as exceptions are
concerned ([valarray.syn]/6). -/
inductive Completion (α : Type) where
  | returns (a : α)
  /-- Exits via an exception of type `bad_alloc` ([bad.alloc]). -/
  | throwsBadAlloc
  deriving Repr, DecidableEq

/-- [valarray.syn]/6: these library functions are permitted to throw a
`bad_alloc` exception if there are not sufficient resources available to
carry out the operation; the exception is not mandated. A completion is
conforming iff it returns the specified result or (only when resources are
insufficient) throws `bad_alloc`. -/
def Completion.Conforming {α : Type} (specified : α) (sufficientResources : Prop) :
    Completion α → Prop
  | .returns a => a = specified
  | .throwsBadAlloc => ¬ sufficientResources

/-- [valarray.syn]/6: returning the specified result always conforms (the
exception is not mandated). -/
theorem Completion.returns_conforming {α : Type} (a : α) (p : Prop) :
    Completion.Conforming a p (.returns a) := rfl

/-- [valarray.syn]/6: with sufficient resources the function returns its
specified result. -/
theorem Completion.eq_returns_of_sufficient {α : Type} {a : α} {p : Prop} {c : Completion α}
    (h : Completion.Conforming a p c) (hp : p) : c = .returns a := by
  cases c with
  | returns b => simp [Completion.Conforming] at h; simp [h]
  | throwsBadAlloc => exact absurd hp h

end CppStd.Numerics.Part04
