import CppStd.Core
import CppStd.LibIntro.Part02.Common
import CppStd.LibIntro.Part02.ArgRequirements

/-!
# [hash.requirements] `Hash` requirements
-/

namespace CppStd.LibIntro.Part02

/-- Table [cpp17.hash] `Hash`. -/
def hashTable : Table :=
  { label := "cpp17.hash", concept := "Hash", inAdditionTo := none,
    columns := ["Return type", "Requirement"],
    rows :=
      [ { expression := ["h(k)"], cells :=
          ["size_t", "The value returned shall depend only on the argument k for the duration of the program. "
             ++ "For two different values t1 and t2, the probability that h(t1) and h(t2) compare equal should be "
             ++ "very small, approaching 1.0 / numeric_limits<size_t>::max()"] },
        { expression := ["h(u)"], cells := ["size_t", "Shall not modify u"] }] }

/-- Minimal form of a function object type ([func.def], owned by
[function.objects]): a type whose objects can be applied to a `Key`. -/
structure FunctionObject (H Key Ret : Type) where
  /-- `h(k)`: `h(k)` invokes `operator()` of `h`. -/
  apply : H → Key → Ret

/-- [hash.requirements]/1–2 and Table [cpp17.hash]: a type `H` meets the `Hash`
requirements. The store records the objects of type `Key` so that
"h(u) shall not modify u" can be stated. -/
structure Hash (H Key V Exc : Type) [Inhabited H] [Inhabited Key] (value : H → V) (E : Equiv V)
    (Req : V → Prop) where
  /-- `H` is a function object type whose argument type is `Key`; the result
  type is `size_t`, modelled by `Nat`. -/
  functionObject : FunctionObject H Key (Store Key → Nat × Store Key)
  /-- `h(k)`: `h` and `k` applied to a store. -/
  call : H → Key → Store Key → Nat × Store Key := fun h k s => functionObject.apply h k s
  /-- The value returned shall depend only on the argument `k` for the duration
  of the program. -/
  dependsOnlyOnK : ∀ h k s s', (call h k s).1 = (call h k s').1
  /-- `h(u)`: shall not modify `u`. -/
  noModify : ∀ h u s, (call h u s).2 = s
  /-- `H` meets `CopyConstructible`. -/
  copyConstructible : CopyConstructible H V value E Req
  /-- `H` meets `Destructible`. -/
  destructible : Destructible H Exc

/-- Note of Table [cpp17.hash]: all evaluations of `h(k)` with the same value
for `k` yield the same result. -/
theorem Hash.deterministic {H Key V Exc : Type} [Inhabited H] [Inhabited Key] {value : H → V} {E : Equiv V}
    {Req : V → Prop} (Hsh : Hash H Key V Exc value E Req) (h : H) {k k' : Key} (hk : k = k') (s s' : Store Key) :
    (Hsh.call h k s).1 = (Hsh.call h k' s').1 := by
  subst hk; exact Hsh.dependsOnlyOnK h k s s'

/-- The identity hash on `Nat`: the function object `h(k)` returns `k` itself. -/
def identityHash : Hash Unit Nat Unit Unit (fun _ => ()) unitEquiv (fun _ => True)
  where
  functionObject := ⟨fun _ k s => (k, s)⟩
  dependsOnlyOnK h k s s' := rfl
  noModify h u s := rfl
  copyConstructible :=
    { copyConstruct v := (v, v)
      copyConstruct_post v := ⟨unitEquiv.refl (), rfl⟩
      copyPrvalue v := (v, v)
      copyPrvalue_post v := ⟨unitEquiv.refl (), rfl⟩ }
  destructible := ⟨fun _ => none, fun _ => rfl⟩

#guard (identityHash.call () 42 []).1 == 42 && (identityHash.call () 42 []).2 == ([] : List Nat)
#guard (identityHash.call () 7 [1, 2]).2 == ([1, 2] : List Nat)

end CppStd.LibIntro.Part02
