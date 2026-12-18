import CppStd.Numerics.Part08.Ctor

/-!
# [simd.complex.access]: Complex accessors

The exposition-only concept `simd-complex<basic_vec>` is modeled by
`ComplexElem`: the `value_type` is `complex<real-type>` with constructor
`make`, and accessors `re`/`im` that read the parts back. Each accessor is
specified element-wise on `operator[](i)` for all `i` in `[0, size())`.
-/

namespace CppStd.Numerics.Part08

/-! ## `real()` and `imag()` ([simd.complex.access]) -/

/-! The constraints of both members ([simd.complex.access]/1 and /3) require
`simd-complex<basic_vec>` to be modeled, i.e. the element type is a `complex`
specialization; this is the `ComplexElem` parameter of the definitions below. -/

/-- [simd.complex.access]/2, Returns: an object of type `real-type` whose `i`th
element is `real(operator[](i))` (`std::real` from `<complex>`). -/
def ComplexElem.real {α : Type u} {β : Type u} (c : ComplexElem α β) {n : Nat} (v : Vec α n) : Vec β n := v.map c.re

/-- [simd.complex.access]/2, Returns: an object of type `real-type` whose `i`th
element is `imag(operator[](i))`. -/
def ComplexElem.imag {α : Type u} {β : Type u} (c : ComplexElem α β) {n : Nat} (v : Vec α n) :
    Vec β n := v.map c.im

theorem ComplexElem.real_get {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (i : Fin n) :
    (c.real v).get i = c.re (v.get i) := rfl

theorem ComplexElem.imag_get {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (i : Fin n) :
    (c.imag v).get i = c.im (v.get i) := rfl

/-- `real()` of a vector built from real and imaginary parts gives back the
real parts ([simd.ctor]/21 and [simd.complex.access]/2 agree). -/
theorem ComplexElem.real_construct {α β} (c : ComplexElem α β) {n : Nat} (reals : Vec β n) (imags : Vec β n) :
    c.real (c.construct reals imags) = reals := by
  refine Vec.ext fun i => ?_
  rw [ComplexElem.real_get, ComplexElem.construct_get, c.re_mk]

/-- `imag()` of a vector built from parts gives back the imaginary parts. -/
theorem ComplexElem.imag_construct {α β} (c : ComplexElem α β) {n : Nat} (reals : Vec β n) (imags : Vec β n) :
    c.imag (c.construct reals imags) = imags := by
  refine Vec.ext fun i => ?_
  rw [ComplexElem.imag_get, ComplexElem.construct_get, c.im_mk]

/-! ## `real(const real-type&)` and `imag(const real-type&)` ([simd.complex.access]) -/

/-- [simd.complex.access]/4, Effects: replaces the `i`th element with
`value_type(v[i], operator[](i).imag())` for all `i` in `[0, size())`. -/
def ComplexElem.setReal {α : Type u} {β : Type u} (c : ComplexElem α β) {n : Nat} (v : Vec α n)
    (reals : Vec β n) : Vec α n :=
  Vec.generate n (fun i => c.make (reals.get i) (c.im (v.get i)))

/-- [simd.complex.access]/4, Effects: replaces the `i`th element with
`value_type(operator[](i).real(), v[i])` for all `i` in `[0, size())`. -/
def ComplexElem.setImag {α : Type u} {β : Type u} (c : ComplexElem α β) {n : Nat} (v : Vec α n)
    (imags : Vec β n) : Vec α n :=
  Vec.generate n (fun i => c.make (c.re (v.get i)) (imags.get i))

theorem ComplexElem.setReal_get {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (reals : Vec β n)
    (i : Fin n) : (c.setReal v reals).get i = c.make (reals.get i) (c.im (v.get i)) := rfl

theorem ComplexElem.setImag_get {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (imags : Vec β n)
    (i : Fin n) : (c.setImag v imags).get i = c.make (c.re (v.get i)) (imags.get i) := rfl

/-- After `real(v)`, `real()` returns `v`. -/
theorem ComplexElem.real_setReal {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (reals : Vec β n) :
    c.real (c.setReal v reals) = reals := by
  refine Vec.ext fun i => ?_
  rw [ComplexElem.real_get, ComplexElem.setReal_get, c.re_mk]

/-- After `imag(v)`, `imag()` returns `v`. -/
theorem ComplexElem.imag_setImag {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (imags : Vec β n) :
    c.imag (c.setImag v imags) = imags := by
  refine Vec.ext fun i => ?_
  rw [ComplexElem.imag_get, ComplexElem.setImag_get, c.im_mk]

/-- Setting the real parts leaves the imaginary parts unchanged. -/
theorem ComplexElem.imag_setReal {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (reals : Vec β n) :
    c.imag (c.setReal v reals) = c.imag v := by
  refine Vec.ext fun i => ?_
  rw [ComplexElem.imag_get, ComplexElem.setReal_get, ComplexElem.imag_get, c.im_mk]

/-- Setting the imaginary parts leaves the real parts unchanged. -/
theorem ComplexElem.real_setImag {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) (imags : Vec β n) :
    c.real (c.setImag v imags) = c.real v := by
  refine Vec.ext fun i => ?_
  rw [ComplexElem.real_get, ComplexElem.setImag_get, ComplexElem.real_get, c.re_mk]

/-- Setting the real parts to the current real parts is the identity. -/
theorem ComplexElem.setReal_real {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) :
    c.setReal v (c.real v) = v := c.construct_re_im v

/-- Setting the imaginary parts to the current imaginary parts is the identity. -/
theorem ComplexElem.setImag_imag {α β} (c : ComplexElem α β) {n : Nat} (v : Vec α n) :
    c.setImag v (c.imag v) = v := c.construct_re_im v

/-- A `complex<double>`-like element type: the product type with the obvious
`make`, `re`, `im`. -/
def ComplexElem.prod (β : Type u) : ComplexElem (β × β) β where
  make a b := (a, b)
  re x := x.1
  im x := x.2
  re_mk _ _ := rfl
  im_mk _ _ := rfl
  mk_surj x := ⟨x.1, x.2, rfl⟩

#guard (ComplexElem.prod Int |>.real (Vec.generate 3 (fun i : Fin 3 => ((i.val : Int), 7)))) == Vec.generate 3 (fun i : Fin 3 => (i.val : Int))

end CppStd.Numerics.Part08
