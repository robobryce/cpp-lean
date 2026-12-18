import CppStd.Expressions.Part04.Common

/-!
# New and delete ([expr.new], [expr.delete])
-/

namespace CppStd.Expressions.Part04

variable (P : ExprParams)

/-! ### [expr.new] New -/

/-- [expr.new]/1: the forms of a `new-expression`. -/
structure NewExpr where
  /-- Whether the expression begins with a unary `::`. -/
  global : Bool
  /-- The placement arguments (`new-placement`), if any. -/
  placement : List TypedExpr
  /-- The allocated type (`new-type-id` or `nofun-type-id`). -/
  allocated : QualType
  /-- Whether a `new-initializer` is present. -/
  initializer : Bool

/-- Not an abstract class type or an array thereof ([expr.new]/1). -/
def notAbstractArray (P : ExprParams) : QualType → Bool
  | .mk _ (.class_ c) => !P.isAbstract c
  | .mk _ (.array e _) => notAbstractArray P e
  | _ => true

def NewExpr.allocatedTypeValid (P : ExprParams) (e : NewExpr) : Bool :=
  P.isCompleteObject e.allocated && notAbstractArray P e.allocated

/-- [expr.new]/2: if a placeholder type appears in the type-specifier-seq,
the allocated type is the type deduced for the variable `x` in the invented
declaration `T init x;`. -/
def NewExpr.deduceAllocatedType (deduce : QualType → Bool → Option QualType) (e : NewExpr) :
    Option QualType := deduce e.allocated e.initializer

/-- [expr.new]/3: the `new-type-id` is the longest possible sequence of
`new-declarator`s: in `new T[n][m]` the type is "array of `n` arrays of `m`
`T`". -/
def NewExpr.longestDeclarator (dims : List Nat) (T : QualType) : QualType :=
  dims.foldr (fun n acc => .mk {} (.array acc (some n))) T

theorem longestDeclarator_cons (d : Nat) (dims : List Nat) (T : QualType) :
    NewExpr.longestDeclarator (d :: dims) T = .mk {} (.array (NewExpr.longestDeclarator dims T) (some d)) :=
  rfl

/-- [expr.new]/4: the attribute-specifier-seq in a `noptr-new-declarator`
appertains to the associated array type. -/
structure NoptrNewDeclarator where
  /-- The array bound (omitted for an array of unknown bound). -/
  bound : Option Nat
  /-- Attributes appertaining to the array type. -/
  attributes : List String

/-- [expr.new]/5: every constant-expression in a `noptr-new-declarator` shall
be a converted constant expression of type `std::size_t` whose value is
greater than zero. -/
def NewExpr.boundsValid (e : NewExpr) : Bool :=
  match e.allocated.ty with
  | .array _ (some n) => 0 < n
  | _ => true

/-- [expr.new]/6: if the type denotes an array of unknown bound, the
`new-initializer` shall not be omitted; the allocated object is an array with
`n` elements where `n` is the number of initial elements supplied. -/
def NewExpr.unknownBoundValid (e : NewExpr) : Bool :=
  match e.allocated.ty with
  | .array _ none => e.initializer
  | _ => true

def NewExpr.elementCount (initializers : List α) : Nat := initializers.length

/-- [expr.new]/7: the value of the expression in a `noptr-new-declarator` is
invalid if it is negative before conversion to `std::size_t`, if the size of
the allocated object would exceed the implementation limit, or if the number
of initializers exceeds the number of elements. -/
def NewExpr.arrayLengthInvalid (maxAllocSize : Nat) (sizeOf : QualType → Nat)
    (rawValue : Int) (elements : Nat) (initializers : Nat) : Bool :=
  rawValue < 0 || sizeOf (.mk {} (.array (.unqual (.fundamental .int)) (some elements)))
      > maxAllocSize || initializers > elements

/-- [expr.new]/7: if the value is invalid after converting to `std::size_t`:
the program is ill-formed if the expression is a potentially evaluated core
constant expression; otherwise an allocation function is not called and the
`new-expression` yields the null pointer value or throws
`std::bad_array_new_length`. -/
inductive InvalidLengthOutcome where
  /-- The expression is a potentially evaluated core constant expression. -/
  | illFormed
  /-- The allocation function has a non-throwing exception specification: the
  value of the `new-expression` is the null pointer value. -/
  | nullPointer
  /-- Otherwise the `new-expression` terminates by throwing
  `std::bad_array_new_length`. -/
  | throws
  deriving DecidableEq, Repr

/-- [expr.new]/7: when the value of the expression is zero, the allocation
function is called to allocate an array with no elements (the length is not
invalid). -/
theorem NewExpr.zeroLengthValid (maxAllocSize : Nat) (sizeOf : QualType → Nat)
    (h0 : sizeOf (.mk {} (.array (.unqual (.fundamental .int)) (some 0))) = 0) :
    ¬ NewExpr.arrayLengthInvalid maxAllocSize sizeOf 0 0 0 := by
  unfold NewExpr.arrayLengthInvalid
  rw [h0]
  simp

/-- [expr.new]/8: if the allocated type is an array, the new-initializer is a
braced-init-list or a parenthesized expression-list and the expression is
potentially evaluated and not a core constant expression, the semantic
constraints of initializing a hypothetical element of the array are checked. -/
inductive HypotheticalElementInit where
  /-- The new-initializer is a braced-init-list: the hypothetical element is
  copy-initialized from an empty initializer list. -/
  | copyFromEmptyList
  /-- Otherwise: the hypothetical element is value-initialized. -/
  | valueInitialized
  deriving DecidableEq, Repr

/-- [expr.new]/9: objects created by a `new-expression` have dynamic storage
duration. -/
def NewExpr.storageDuration : StorageDuration := .dynamic

/-- [expr.new]/10: when the allocated type is "array of `N` `T`", the
`new-expression` yields a prvalue of type "pointer to `T`" that points to the
initial element (if any) of the array; otherwise it is a prvalue of type
"pointer to `T`" that points to the object created. -/
def NewExpr.resultType (e : NewExpr) : QualType :=
  match e.allocated.ty with
  | .array t _ => .mk {} (.pointer t)
  | t => .mk {} (.pointer (.mk {} t))

/-- [expr.new]/10: the result is a prvalue. -/
def NewExpr.result (e : NewExpr) : TypedExpr := ⟨e.resultType, .prvalue⟩

theorem NewExpr.result_prvalue (e : NewExpr) : e.result.isPrvalue := rfl

theorem NewExpr.result_array (t : QualType) (n : Option Nat) (e : NewExpr)
    (h : e.allocated.ty = .array t n) : e.resultType.ty = .pointer t := by
  simp only [NewExpr.resultType, h]
  rfl

def NewExpr.resultCategory : ValueCategory := .prvalue

/-- [expr.new]/11: the names of the allocation and deallocation functions
called by a `new-expression`. -/
inductive AllocFunctionName where
  /-- `operator new` / `operator delete` for a non-array allocated type. -/
  | single
  /-- `operator new[]` / `operator delete[]` for an array allocated type. -/
  | array
  deriving DecidableEq, Repr

/-- [expr.new]/11: the allocated type is an array type if and only if the
array forms are used. -/
def AllocFunctionName.ofAllocatedType (q : QualType) : AllocFunctionName :=
  match q.ty with
  | .array _ _ => .array
  | _ => .single

theorem ofAllocatedType_array (e : QualType) (n : Option Nat) :
    AllocFunctionName.ofAllocatedType (.mk {} (.array e n)) = .array := rfl

/-- Where a name is looked up ([expr.new]/12, /27; [expr.delete]/8). -/
inductive LookupScope where
  /-- The scope of a class. -/
  | classScope (c : EntityId)
  /-- The global scope. -/
  | globalScope
  deriving DecidableEq, Repr

def NewExpr.allocationLookupScope (e : NewExpr) : LookupScope :=
  if !e.global then
    match e.allocated.ty with
    | .class_ c => .classScope c
    | .array (.mk _ (.class_ c)) _ => .classScope c
    | _ => .globalScope
  else .globalScope

/-- [expr.new]/13: an implementation is allowed to omit a call to a
replaceable global allocation function; the storage is then provided by the
implementation or by extending the allocation of another new-expression. -/
inductive AllocationSource where
  /-- The allocation function was called. -/
  | called (name : AllocFunctionName)
  /-- The call was omitted; storage provided by the implementation. -/
  | providedByImplementation
  /-- Storage provided by extending the allocation of another
  new-expression. -/
  | extended
  deriving DecidableEq, Repr

/-- [expr.new]/13–14: whether the implementation omits the call to a
replaceable global allocation function. Outside constant expressions this is
an implementation choice; during the evaluation of a constant expression a
call to a replaceable allocation function is always omitted. -/
def AllocationOmission.decision (replaceable isConstantExpression implementationOmits : Bool) :
    Bool :=
  replaceable && (isConstantExpression || implementationOmits)

/-- [expr.new]/14: in a constant expression a replaceable allocation call is
always omitted. -/
theorem AllocationOmission.alwaysInConstantExpression (implementationOmits : Bool) :
    AllocationOmission.decision true true implementationOmits = true := by simp [AllocationOmission.decision]

/-- [expr.new]/14: a non-replaceable allocation function is never omitted. -/
theorem AllocationOmission.neverNonReplaceable (isC omits : Bool) :
    AllocationOmission.decision false isC omits = false := by simp [AllocationOmission.decision]

/-- [expr.new]/15: the implementation may extend the allocation of a
new-expression `e1` to provide storage for `e2` if the storage would be
provided for `e2` were the allocation not extended, and `e1` and `e2` satisfy
the conditions on evaluation and lifetimes stated in the draft. -/
def AllocationExtension.permitted (_e1 _e2 : NewExpr) (wouldProvideStorage : Bool)
    (dependenciesSatisfied : Bool) : Bool :=
  wouldProvideStorage && dependenciesSatisfied

/-- [expr.new]/16: the new-expression passes the amount of space requested
to the allocation function as the first argument of type `std::size_t`; that
argument shall be no less than the size of the object being created, and it
may be greater only if the object is an array and the allocation function is
not a non-allocating form. -/
def AllocationCall.sizeArgumentValid (requested : Nat) (sizeOfAllocated : Nat)
    (isArray : Bool) (nonAllocating : Bool) : Prop :=
  sizeOfAllocated ≤ requested ∧ (sizeOfAllocated < requested → isArray && !nonAllocating)

/-- [expr.new]/16: for arrays of `char`, `unsigned char` and `std::byte`, the
difference between the result of the new-expression and the address returned
by the allocation function is an integral multiple of the strictest
fundamental alignment requirement of any object type whose size is no greater
than the size of the array being created. -/
def AllocationCall.offsetAligned (offset : Nat) (strictestAlignment : Nat) : Prop :=
  strictestAlignment ∣ offset

/-- [expr.new]/17: when the allocation has been extended, the size argument to
the allocation call shall be no greater than the sum of the sizes for the
omitted calls, plus the size for the extended call had it not been extended,
plus any padding necessary to align the allocated objects. -/
def ExtendedAllocation.sizeArgumentValid (sumOfOmitted : Nat) (extended : Nat)
    (padding : Nat) (argument : Nat) : Prop :=
  argument ≤ sumOfOmitted + extended + padding

/-- [expr.new]/18: the new-placement syntax is used to supply additional
arguments to an allocation function; such an expression is called a placement
new-expression. -/
def NewExpr.isPlacement (e : NewExpr) : Bool := !e.placement.isEmpty

theorem isPlacement_iff (e : NewExpr) : e.isPlacement = true ↔ e.placement ≠ [] := by
  cases h : e.placement <;> simp [NewExpr.isPlacement, h]

/-- [expr.new]/19: overload resolution is performed on a function call whose
first argument is the amount of space requested (of type `std::size_t`), whose
next argument is the type's alignment (of type `std::align_val_t`) if the
allocated object type has new-extended alignment, and whose remaining
arguments are the new-placement arguments. -/
def AllocationCall.arguments (P : ExprParams) (_size : Nat) (allocated : QualType)
    (placement : List TypedExpr) : List QualType :=
  [.unqual (.fundamental P.sizeT)] ++
  (if P.hasExtendedAlignment allocated then [.unqual (.fundamental .metaInfo)] else []) ++
  placement.map (·.ty)
where
  _unused := ()

/-- [expr.new]/19: if no matching function is found, the alignment argument
is removed (if the type has new-extended alignment) or an alignment argument
is added (otherwise) and overload resolution is performed again. -/
def AllocationCall.retryArguments (P : ExprParams) (_size : Nat) (allocated : QualType)
    (placement : List TypedExpr) : List QualType :=
  [.unqual (.fundamental P.sizeT)] ++
  (if P.hasExtendedAlignment allocated then [] else [.unqual (.fundamental .metaInfo)]) ++
  placement.map (·.ty)

/-- [expr.new]/21: if the allocation function is a non-allocating form that
returns null, the behavior is undefined; otherwise, if the allocation
function returns null, initialization shall not be done, the deallocation
function shall not be called, and the value of the new-expression shall be
null. -/
inductive AllocationResult where
  /-- The allocation function returned a non-null pointer. -/
  | storage (address : Nat)
  /-- The allocation function returned null. -/
  | null
  deriving DecidableEq, Repr

def AllocationResult.nonAllocatingNull (isNonAllocating : Bool) (r : AllocationResult) : Bool :=
  isNonAllocating && r == .null

def AllocationResult.initDone (r : AllocationResult) : Bool :=
  match r with
  | .storage _ => true
  | .null => false

/-- [expr.new]/23: initialization kind of the allocated object: a new-expression
that creates an object of type `T` initializes that object by
default-initialization if the new-initializer is omitted, and otherwise by
direct-initialization according to the new-initializer. -/
inductive NewInitialization where
  /-- The new-initializer is omitted: default-initialized. -/
  | defaultInitialized
  /-- Otherwise: direct-initialization. -/
  | directInitialized
  deriving DecidableEq, Repr

def NewExpr.initialization (e : NewExpr) : NewInitialization :=
  if e.initializer then .directInitialized else .defaultInitialized

/-- [expr.new]/24: the invocation of the allocation function is sequenced
before the evaluations of expressions in the new-initializer; initialization
of the allocated object is sequenced before the value computation of the
new-expression. -/
def NewExpr.sequencing (alloc initializer valueComputation : Nat) : Prop :=
  alloc < initializer ∧ initializer < valueComputation

/-- [expr.new]/25: if the new-expression creates an array of objects of class
type, the destructor is potentially invoked. -/
def NewExpr.dtorPotentiallyInvoked (e : NewExpr) : Bool :=
  match e.allocated.ty with
  | .array (.mk _ (.class_ _)) _ => true
  | _ => false

/-- [expr.new]/26: if any part of the object initialization terminates by
throwing an exception and a suitable deallocation function can be found, the
deallocation function is called to free the memory, after which the exception
continues to propagate; if no unambiguous matching deallocation function can
be found, the memory is not freed. -/
inductive InitExceptionOutcome where
  /-- A matching deallocation function was found and called. -/
  | deallocatedAndPropagates
  /-- No unambiguous matching deallocation function: memory is not freed. -/
  | propagatesWithoutFree
  deriving DecidableEq, Repr

/-- [expr.new]/27: if the new-expression does not begin with a unary `::` and
the allocated type is a class type `T` or array thereof, a search is performed
for the deallocation function's name in the scope of `T`; otherwise, or if
nothing is found, in the global scope. -/
def NewExpr.deallocationLookupScope (e : NewExpr) : LookupScope :=
  e.allocationLookupScope

/-- A deallocation function candidate ([expr.new]/28–29). -/
structure DeallocationFunction where
  /-- Parameter-type-list (ignoring the first parameter). -/
  params : List QualType
  /-- Associated constraints satisfied. -/
  constraintsSatisfied : Bool
  /-- Deleted. -/
  deleted : Bool
  /-- Accessible from the point where the new-expression appears. -/
  accessible : Bool
  /-- Whether it is a usual deallocation function. -/
  usual : Bool

/-- [expr.new]/28: the matching deallocation function (if any) shall be
non-deleted and accessible from the point where the new-expression appears. -/
def MatchingDeallocation (_e : NewExpr) (selected : DeallocationFunction → Bool) : Prop :=
  ∀ f, selected f → !f.deleted ∧ f.accessible

/-- [expr.new]/29: for a placement allocation function, the matching
deallocation function is selected as follows: template candidates are replaced
by their specializations; candidates whose parameter-type-list is not identical
to that of the allocation function (ignoring the first parameters) are removed;
candidates whose constraints are not satisfied are removed; if exactly one
function remains it is selected, otherwise no deallocation function is
selected. -/
def PlacementDeallocation.select (sameParams : List QualType → List QualType → Bool)
    (candidates : List DeallocationFunction) (allocParams : List QualType) :
    Option DeallocationFunction :=
  let kept := candidates.filter (fun f => sameParams f.params allocParams && f.constraintsSatisfied)
  match kept with
  | [f] => some f
  | _ => none

/-- [expr.new]/29: if a usual deallocation function is selected by the
placement process, the program is ill-formed. -/
def PlacementDeallocation.selectionWellFormed
    (sameParams : List QualType → List QualType → Bool)
    (candidates : List DeallocationFunction) (allocParams : List QualType) : Prop :=
  ∀ f, PlacementDeallocation.select sameParams candidates allocParams = some f → f.usual = false

theorem selectionWellFormed_of_no_usual (sameParams : List QualType → List QualType → Bool)
    (candidates : List DeallocationFunction)
    (allocParams : List QualType) (h : ∀ f ∈ candidates, f.usual = false) :
    PlacementDeallocation.selectionWellFormed sameParams candidates allocParams := by
  intro f hsel
  unfold PlacementDeallocation.select at hsel
  have hk : (candidates.filter (fun f => sameParams f.params allocParams && f.constraintsSatisfied)) = [f] := by
    cases h : (candidates.filter (fun f => sameParams f.params allocParams && f.constraintsSatisfied)) with
    | nil => rw [h] at hsel; simp at hsel
    | cons x xs =>
      cases xs with
      | nil =>
        rw [h] at hsel
        cases hsel
        simp
      | cons y ys => rw [h] at hsel; simp at hsel
  have hmem := (List.mem_filter.mp (by rw [hk]; exact List.mem_singleton_self f)).1
  exact h f hmem


/-- [expr.new]/31: if a new-expression calls a deallocation function, it
passes the value returned from the allocation function call as the first
argument (of type `void*`); a placement deallocation function is passed the
same additional arguments as were passed to the placement allocation
function. -/
def DeallocationCall.arguments (result : AllocationResult) (placement : List TypedExpr) :
    List QualType :=
  (match result with
    | .storage _ => [.unqual (.pointer (.unqual (.fundamental .void)))]
    | .null => []) ++ placement.map (·.ty)

/-! ### [expr.delete] Delete -/

/-- [expr.delete]/1: the two forms of a delete-expression. -/
inductive DeleteExpr where
  /-- `delete cast-expression` (single-object delete expression). -/
  | single (global : Bool) (operand : TypedExpr)
  /-- `delete[] cast-expression` (array delete expression). -/
  | array (global : Bool) (operand : TypedExpr)

/-- [expr.delete]/1: whenever the `delete` keyword is immediately followed by
empty square brackets, it shall be interpreted as an array delete expression. -/
def parseDelete (global : Bool) (bracketsFollow : Bool) (o : TypedExpr) : DeleteExpr :=
  if bracketsFollow then .array global o else .single global o

theorem parseDelete_brackets (global : Bool) (o : TypedExpr) :
    parseDelete global true o = DeleteExpr.array global o := by simp [parseDelete]

theorem parseDelete_noBrackets (global : Bool) (o : TypedExpr) :
    parseDelete global false o = DeleteExpr.single global o := by simp [parseDelete]

/-- [expr.delete]/1: if the operand is of class type, it is contextually
implicitly converted to a pointer to object type and the converted operand is
used in place of the original operand; otherwise it shall be a prvalue of
pointer to object type. The delete-expression has type `void`. -/
def DeleteExpr.convertedOperand (e : DeleteExpr) (contextualToPointer : TypedExpr → Option TypedExpr) :
    Option TypedExpr :=
  match e with
  | .single _ o | .array _ o =>
      if o.ty.ty.isClass then contextualToPointer o
      else if o.isPrvalue && match o.ty.ty with
        | .pointer p => p.ty.isObjectType
        | _ => false then some o else none

def DeleteExpr.resultType : QualType := .unqual (.fundamental .void)

/-- [expr.delete]/2: in a single-object delete expression, the value of the
operand may be a null pointer value, a pointer value that resulted from a
previous non-array new-expression, or a pointer to a base class subobject of
an object created by such a new-expression; otherwise the behavior is
undefined. -/
inductive SingleDeleteOperand where
  /-- A null pointer value. -/
  | null
  /-- A pointer value that resulted from a previous non-array new-expression. -/
  | fromNew
  /-- A pointer to a base class subobject of an object created by such a
  new-expression. -/
  | baseSubobject
  /-- None of the above: undefined behavior. -/
  | other
  deriving DecidableEq, Repr

/-- [expr.delete]/2: in an array delete expression, the value of the operand
may be a null pointer value or a pointer value that resulted from a previous
array new-expression whose allocation function was not a non-allocating
form; otherwise the behavior is undefined. -/
inductive ArrayDeleteOperand where
  /-- A null pointer value. -/
  | null
  /-- A pointer value that resulted from a previous array new-expression whose
  allocation function was not a non-allocating form. -/
  | fromArrayNew
  /-- None of the above: undefined behavior. -/
  | other
  deriving DecidableEq, Repr

def SingleDeleteOperand.defined (o : SingleDeleteOperand) : Bool := o != .other
def ArrayDeleteOperand.defined (o : ArrayDeleteOperand) : Bool := o != .other

/-- [expr.delete]/3: in a single-object delete expression, if the static type
of the object to be deleted is not similar to its dynamic type and the
selected deallocation function is not a destroying operator delete, the static
type shall be a base class of the dynamic type and shall have a virtual
destructor; otherwise the behavior is undefined. -/
def SingleDelete.dynamicTypeValid (similar _static _dynamic : Bool) (destroyingDelete : Bool)
    (staticIsBaseOfDynamic : Bool) (virtualDtor : Bool) : Prop :=
  similar ∨ destroyingDelete ∨ (staticIsBaseOfDynamic ∧ virtualDtor)

/-- [expr.delete]/3: in an array delete expression, if the dynamic type of
the object to be deleted is not similar to its static type, the behavior is
undefined. -/
def ArrayDelete.dynamicTypeValid (similar : Bool) : Prop := similar

/-- [expr.delete]/4: if the object being deleted has incomplete class type at
the point of deletion, the program is ill-formed. -/
def DeleteExpr.incompleteIllFormed (P : ExprParams) (operand : TypedExpr) : Bool :=
  match operand.ty.ty with
  | .pointer (.mk _ (.class_ c)) => !P.classComplete c
  | _ => false

/-- [expr.delete]/5: if the value of the operand is not a null pointer value
and the selected deallocation function is not a destroying operator delete,
evaluating the delete-expression invokes the destructor (if any) for the
object or the elements of the array being deleted; the destructor shall be
accessible. In the case of an array, the elements are destroyed in order of
decreasing address. -/
def DeleteExpr.invokesDestructors (isNull : Bool) (destroyingDelete : Bool) : Bool :=
  !isNull && !destroyingDelete

/-- [expr.delete]/5: the elements of an array are destroyed in reverse order
of the completion of their constructors. -/
def ArrayDelete.destructionOrder (n : Nat) : List Nat := (List.range n).reverse

theorem destructionOrder_reverse (n : Nat) : ArrayDelete.destructionOrder n = (List.range n).reverse := rfl

/-- [expr.delete]/6: if the value of the operand is not a null pointer value,
then a deallocation function is called if the allocation call was not omitted
and the allocation was not extended (passing the value returned from the
allocation call), or if the allocation was extended and the delete-expressions
for every other pointer value produced by the extended new-expression have
been evaluated; otherwise no deallocation function is called. If the operand
is a null pointer value, it is unspecified whether a deallocation function is
called. -/
inductive DeallocationDecision where
  /-- Allocation not omitted and not extended: call with the allocation
  value. -/
  | call (allocationValue : Nat)
  /-- Allocation extended and all other delete-expressions evaluated: call
  with the value of the extended allocation call. -/
  | callExtended (allocationValue : Nat)
  /-- Otherwise, no deallocation function is called. -/
  | noCall
  /-- Null pointer value: unspecified. -/
  | unspecified
  deriving DecidableEq, Repr

def DeleteExpr.deallocationDecision (isNull : Bool) (source : AllocationSource)
    (othersDeleted : Bool) (allocationValue : Nat) : DeallocationDecision :=
  if isNull then .unspecified
  else match source with
    | .called _ => .call allocationValue
    | .extended => if othersDeleted then .callExtended allocationValue else .noCall
    | .providedByImplementation => .noCall

/-- [expr.delete]/7: if a deallocation function is called, it is
`operator delete` for a single-object delete expression or `operator
delete[]` for an array delete expression. -/
def DeleteExpr.deallocationFunctionName : DeleteExpr → AllocFunctionName
  | .single _ _ => .single
  | .array _ _ => .array

/-- [expr.delete]/8: if the `delete` keyword is not preceded by a unary `::`
and the type of the operand is a pointer to a (possibly cv-qualified) class
type `T` or array thereof: for a single-object delete expression, if the
operand is a pointer to `cv T` and `T` has a virtual destructor, the
deallocation function is the one selected at the point of definition of the
dynamic type's virtual destructor; otherwise a search is performed for the
deallocation function's name in the scope of `T`. Otherwise, or if nothing is
found, the name is looked up in the global scope; declarations other than
usual deallocation functions are discarded. -/
def DeleteExpr.deallocationLookup (_P : ExprParams) (e : DeleteExpr)
    (hasVirtualDestructor : EntityId → Bool) : LookupScope :=
  if e matches DeleteExpr.single false _ then
    match e with
    | .single _ o =>
        match o.ty.ty with
        | .pointer (.mk _ (.class_ c)) =>
            if hasVirtualDestructor c then .classScope c else .classScope c
        | _ => .globalScope
    | _ => .globalScope
  else
    match e with
    | .single _ o | .array _ o =>
        match o.ty.ty with
        | .pointer p =>
            match p.ty with
            | .class_ c => .classScope c
            | .array (.mk _ (.class_ c)) _ => .classScope c
            | _ => .globalScope
        | _ => .globalScope

/-- [expr.delete]/9: the deallocation function to be called is selected by
eliminating non-destroying operator deletes if any destroying operator delete
exists, preferring functions with (resp. without) an alignment parameter
according to whether the type has new-extended alignment, selecting a unique
remaining function, then for class scope preferring the function without a
`size_t` parameter, then for array delete of a class with non-trivial
destructor selecting the function with a `size_t` parameter, and otherwise
leaving the choice unspecified. -/
inductive SizedPreference where
  /-- The function without a `std::size_t` parameter is selected. -/
  | unsized
  /-- The function with a `std::size_t` parameter is selected. -/
  | sized
  /-- Unspecified which is selected. -/
  | unspecified
  deriving DecidableEq, Repr

/-- A deallocation function candidate for the selection process. -/
structure DeallocationCandidate where
  /-- Destroying operator delete. -/
  destroying : Bool
  /-- Has a parameter of type `std::align_val_t`. -/
  aligned : Bool
  /-- Has a parameter of type `std::size_t`. -/
  sized : Bool
  deriving DecidableEq, Repr

/-- [expr.delete]/9: step 1: destroying operator deletes eliminate the others. -/
def DeallocationSelection.step1 (cs : List DeallocationCandidate) : List DeallocationCandidate :=
  if cs.any (·.destroying) then cs.filter (·.destroying) else cs

/-- [expr.delete]/9: step 2: functions with (resp. without) an alignment
parameter are preferred according to whether the type has new-extended
alignment. -/
def DeallocationSelection.step2 (extendedAlignment : Bool) (cs : List DeallocationCandidate) :
    List DeallocationCandidate :=
  let preferred := cs.filter (fun c => c.aligned == extendedAlignment)
  if !preferred.isEmpty then preferred else cs

/-- [expr.delete]/9: step 3: if exactly one function remains, it is selected. -/
def DeallocationSelection.step3 (cs : List DeallocationCandidate) : Option DeallocationCandidate :=
  match cs with
  | [c] => some c
  | _ => none

/-- [expr.delete]/9: steps 4–6. -/
def DeallocationSelection.sizedPreference (classScope : Bool) (complete : Bool)
    (isArrayDeleteOfClassWithNonTrivialDtor : Bool) : SizedPreference :=
  if classScope then .unsized
  else if complete && isArrayDeleteOfClassWithNonTrivialDtor then .sized
  else .unspecified

theorem sizedPreference_classScope (_c : Bool) (complete isArray : Bool) :
    DeallocationSelection.sizedPreference true complete isArray = .unsized := by
  simp [DeallocationSelection.sizedPreference]

/-- [expr.delete]/9: unless the deallocation function is selected at the
point of definition of the dynamic type's virtual destructor, the selected
deallocation function shall be accessible from the point where the
delete-expression appears. -/
def DeleteExpr.selectedFunctionAccessible (accessible : Bool) (fromVirtualDtor : Bool) : Prop :=
  accessible ∨ fromVirtualDtor

/-- [expr.delete]/10: for a single-object delete expression, the deleted
object is the object `A` pointed to by the operand if the static type of `A`
does not have a virtual destructor, and the most-derived object of `A`
otherwise; for an array delete expression, the deleted object is the array
object. -/
inductive DeletedObject where
  /-- The object pointed to by the operand. -/
  | pointedTo
  /-- The most-derived object of the pointed-to object. -/
  | mostDerived
  /-- The array object. -/
  | array
  deriving DecidableEq, Repr

def SingleDelete.deletedObject (staticHasVirtualDtor : Bool) : DeletedObject :=
  if staticHasVirtualDtor then .mostDerived else .pointedTo

/-- [expr.delete]/10: the deallocation function is called with the address of
the deleted object (suitably adjusted for the array allocation overhead in an
array delete expression) as its first argument; a destroying operator delete
receives an unspecified `std::destroying_delete_t` argument; an alignment
parameter receives the alignment of the type; a size parameter receives the
size of the deleted object (plus allocation overhead for arrays). -/
def DeallocationCall.argumentsFor (deleted : DeletedObject) (address : Nat) (overhead : Nat)
    (c : DeallocationCandidate) (alignment : Nat) (size : Nat) : List (Option Nat) :=
  [some (address + if deleted == .array then overhead else 0)] ++
  (if c.destroying then [none] else []) ++
  (if c.aligned then [some alignment] else []) ++
  (if c.sized then [some (size + if deleted == .array then overhead else 0)] else [])

end CppStd.Expressions.Part04
