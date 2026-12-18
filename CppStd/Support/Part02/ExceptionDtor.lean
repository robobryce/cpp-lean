import CppStd.Support.Part02.Exception

/-!
# [exception]/5: the destructor of class `exception`
-/

namespace CppStd.Support.Part02

/-! ## [exception]/5 (Effects): destroys an object of class `exception` -/

/-- Lifetime of an object ([basic.life]) as the model of class `exception`
tracks it: an object that has been created and not yet destroyed is alive;
its destructor ends its lifetime. -/
inductive ExceptionLifetime where
  /-- Within its lifetime. -/
  | alive
  /-- Its destructor has been called and the lifetime has ended. -/
  | destroyed
  deriving Repr, DecidableEq, Inhabited

/-- An object of class `exception`, or of a class derived from it, during
execution: the state modelled by `ExceptionObject` (dynamic type and
`what()` value) together with its lifetime. -/
structure ExceptionInstance where
  /-- The object's dynamic type and `what()` value. -/
  obj : ExceptionObject
  /-- Whether the object is alive or has been destroyed. -/
  lifetime : ExceptionLifetime
  deriving Repr, DecidableEq, Inhabited

/-- The object is within its lifetime. -/
def ExceptionInstance.isAlive (i : ExceptionInstance) : Bool :=
  match i.lifetime with
  | .alive => true
  | .destroyed => false

/-- A live object of class `exception` ([exception]/3, default constructor). -/
def ExceptionInstance.mkDefault : ExceptionInstance := ⟨ExceptionObject.default, .alive⟩

#guard ExceptionInstance.mkDefault.isAlive = true
#guard ExceptionInstance.mkDefault.obj.dynType = "exception"

/-- [exception]/5 (Effects): `constexpr virtual ~exception()` destroys an
object of class `exception`: the object's lifetime ends. The destructor has
no other effect on the object's value model and touches no other object. -/
def ExceptionInstance.destroy (i : ExceptionInstance) : ExceptionInstance :=
  { i with lifetime := .destroyed }

/-- The object is destroyed after its destructor runs. -/
theorem ExceptionInstance.destroy_lifetime (i : ExceptionInstance) :
    (destroy i).lifetime = .destroyed := rfl

/-- A destroyed object is not alive. -/
theorem ExceptionInstance.destroy_not_alive (i : ExceptionInstance) :
    (destroy i).isAlive = false := rfl

/-- The destructor of an object that is already destroyed leaves it
destroyed ([basic.life]: calling the destructor twice is undefined
behavior; the model simply records the lifetime). -/
theorem ExceptionInstance.destroy_idempotent (i : ExceptionInstance) :
    destroy (destroy i) = destroy i := rfl

/-- [exception]/5: the destructor does not change the object's value model
(its dynamic type and `what()` value); it only ends the lifetime. -/
theorem ExceptionInstance.destroy_preserves_obj (i : ExceptionInstance) :
    (destroy i).obj = i.obj := rfl

/-- [exception]/5 together with the `virtual` specifier in the synopsis:
destroying an object through a pointer to its `exception` base class
subobject destroys the object of dynamic type `n` (derived from
`exception`), i.e. the complete object, not only the base subobject. -/
def ExceptionInstance.destroyViaBase (n : StdExceptionName) (i : ExceptionInstance)
    (_h : i.obj.dynType = n.name) : ExceptionInstance := destroy i

theorem ExceptionInstance.destroyViaBase_destroys (n : StdExceptionName) (i : ExceptionInstance)
    (h : i.obj.dynType = n.name) : (destroyViaBase n i h).isAlive = false := rfl

/-- Every standard exception class is derived from `exception`, so the
virtual destructor covers all of them. -/
theorem destroyViaBase_covers_standard_classes (n : StdExceptionName) :
    n.derivesFromException = true := by cases n <;> decide

#guard (ExceptionInstance.destroyViaBase .bad_alloc ⟨⟨"bad_alloc", "x"⟩, .alive⟩ rfl) ==
  ⟨⟨"bad_alloc", "x"⟩, .destroyed⟩

/-! ## Interaction with [exception]/6 (Remarks): validity of the `what()` value -/

/-- [exception]/6 (Remarks): the pointer returned by `what()` remains valid
until the exception object from which it is obtained is destroyed or a
non-`const` member function of the exception object is called. `whatValid`
is the resulting validity, given whether a non-`const` member function has
been called since. -/
def ExceptionInstance.whatValid (i : ExceptionInstance) (nonConstCalled : Bool) : Prop :=
  whatValidUntil i.obj (!i.isAlive) nonConstCalled

/-- Before destruction, and with no non-`const` member function called, the
`what()` value is valid. -/
theorem ExceptionInstance.whatValid_of_alive (i : ExceptionInstance) (h : i.isAlive = true) :
    i.whatValid false := by
  unfold ExceptionInstance.whatValid whatValidUntil
  simp [h]

/-- [exception]/5 (Effects) and [exception]/6 (Remarks): once the destructor
has destroyed the object, the value obtained from `what()` is no longer
valid, whatever else has been called. -/
theorem ExceptionInstance.whatInvalid_after_destroy (i : ExceptionInstance) (nonConstCalled : Bool) :
    ¬ (destroy i).whatValid nonConstCalled := by
  unfold ExceptionInstance.whatValid whatValidUntil
  simp [ExceptionInstance.destroy_not_alive]

/-- And the other reason for invalidity: a non-`const` member function
call, even on a live object. -/
theorem ExceptionInstance.whatInvalid_after_nonConstCall (i : ExceptionInstance) :
    ¬ i.whatValid true := by
  unfold ExceptionInstance.whatValid whatValidUntil
  simp

/-- Calling `what()` on a destroyed object: the model yields no value (the
behavior is undefined per [basic.life]). -/
def ExceptionInstance.what (i : ExceptionInstance) : Option String :=
  if i.isAlive then some i.obj.what else none

theorem ExceptionInstance.what_of_alive (i : ExceptionInstance) : i.isAlive = true → i.what = some i.obj.what := by
  unfold ExceptionInstance.what; intro h; simp [h]

theorem ExceptionInstance.what_after_destroy (i : ExceptionInstance) :
    (destroy i).what = none := by
  unfold ExceptionInstance.what
  simp [ExceptionInstance.destroy_not_alive]

#guard (⟨.default, .alive⟩ : ExceptionInstance).what == some ExceptionObject.default.what
#guard (⟨.default, .alive⟩ : ExceptionInstance).destroy.what == none

end CppStd.Support.Part02
