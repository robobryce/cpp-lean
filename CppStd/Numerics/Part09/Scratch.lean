import CppStd.Numerics.Part09.Basic
namespace CppStd.Numerics.Part09
set_option linter.unusedSimpArgs false
example {T : Type} (x : SimdVec T) (i : Nat) (hx : i < x.size) : x.elems[i]'(hx) = x.elems[i]'(hx) := rfl
example {T : Type} (x : SimdVec T) (i : Nat) (hx : i < x.size) : (x.elems)[i]'(hx) = x[i]'(hx) := rfl
example {T U V : Type} (f : T → U → V) {x : SimdVec T} {y : SimdVec U} {i : Nat}
    (hx : i < x.size) (hy : i < y.size) :
    (x.map2 f y).elems[i]'(by simp only [SimdVec.map2, List.length_zipWith]; exact Nat.lt_min.2 ⟨hx, hy⟩) =
      f x.elems[i]'(hx) y.elems[i]'(hy) := by
  rw [List.getElem_zipWith]
end CppStd.Numerics.Part09
