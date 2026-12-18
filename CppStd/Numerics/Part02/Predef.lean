import CppStd.Numerics.Part02.Philox
import CppStd.Numerics.Part02.Adaptors

/-!
# [rand.predef] Engines and engine adaptors with predefined parameters

`uint_fast32_t` and `uint_fast64_t` have implementation-defined widths of at
least 32 and 64 bits ([cstdint.syn]); the widths are parameters `d32`, `d64`
defaulting to the minimum.
-/

namespace CppStd.Numerics.Part02

/-- [rand.predef]: `using minstd_rand0 =
linear_congruential_engine<uint_fast32_t, 16'807, 0, 2'147'483'647>;` -/
def minstd_rand0 (d32 : Nat := 32) : LcgParams := { digits := d32, a := 16807, c := 0, m := 2147483647 }

/-- [rand.predef]: `using minstd_rand =
linear_congruential_engine<uint_fast32_t, 48'271, 0, 2'147'483'647>;` -/
def minstd_rand (d32 : Nat := 32) : LcgParams := { digits := d32, a := 48271, c := 0, m := 2147483647 }

/-- [rand.predef]: `using mt19937 = mersenne_twister_engine<uint_fast32_t,
32, 624, 397, 31, 0x9908'b0df, 11, 0xffff'ffff, 7, 0x9d2c'5680, 15,
0xefc6'0000, 18, 1'812'433'253>;` -/
def mt19937 (d32 : Nat := 32) : MtParams :=
  { digits := d32, w := 32, n := 624, m := 397, r := 31, a := 0x9908b0df, u := 11,
    d := 0xffffffff, s := 7, b := 0x9d2c5680, t := 15, c := 0xefc60000, l := 18,
    f := 1812433253 }

/-- [rand.predef]: `using mt19937_64 = mersenne_twister_engine<uint_fast64_t,
64, 312, 156, 31, 0xb502'6f5a'a966'19e9, 29, 0x5555'5555'5555'5555, 17,
0x71d6'7fff'eda6'0000, 37, 0xfff7'eee0'0000'0000, 43,
6'364'136'223'846'793'005>;` -/
def mt19937_64 (d64 : Nat := 64) : MtParams :=
  { digits := d64, w := 64, n := 312, m := 156, r := 31, a := 0xb5026f5aa96619e9, u := 29,
    d := 0x5555555555555555, s := 17, b := 0x71d67fffeda60000, t := 37,
    c := 0xfff7eee000000000, l := 43, f := 6364136223846793005 }

/-- [rand.predef]: `using ranlux24_base =
subtract_with_carry_engine<uint_fast32_t, 24, 10, 24>;` -/
def ranlux24_base (d32 : Nat := 32) : SwcParams := { digits := d32, w := 24, s := 10, r := 24 }

/-- [rand.predef]: `using ranlux48_base =
subtract_with_carry_engine<uint_fast64_t, 48, 5, 12>;` -/
def ranlux48_base (d64 : Nat := 64) : SwcParams := { digits := d64, w := 48, s := 5, r := 12 }

/-- [rand.predef]: `using ranlux24 =
discard_block_engine<ranlux24_base, 223, 23>;` -/
def ranlux24 (d32 : Nat := 32) : DiscardBlockParams :=
  { E := (ranlux24_base d32).engine, p := 223, r := 23 }

/-- [rand.predef]: `using ranlux48 =
discard_block_engine<ranlux48_base, 389, 11>;` -/
def ranlux48 (d64 : Nat := 64) : DiscardBlockParams :=
  { E := (ranlux48_base d64).engine, p := 389, r := 11 }

/-- [rand.predef]: `using knuth_b = shuffle_order_engine<minstd_rand0,256>;` -/
def knuth_b (d32 : Nat := 32) : ShuffleOrderParams := { E := (minstd_rand0 d32).engine, k := 256 }

/-- [rand.predef]: `using philox4x32 = philox_engine<uint_fast32_t, 32, 4,
10, 0xCD9E8D57, 0x9E3779B9, 0xD2511F53, 0xBB67AE85>;` -/
def philox4x32 (d32 : Nat := 32) : PhiloxParams :=
  { digits := d32, w := 32, n := 4, r := 10,
    consts := [0xCD9E8D57, 0x9E3779B9, 0xD2511F53, 0xBB67AE85] }

/-- [rand.predef]: `using philox4x64 = philox_engine<uint_fast64_t, 64, 4,
10, 0xCA5A826395121157, 0x9E3779B97F4A7C15, 0xD2E7470EE14C6C93,
0xBB67AE8584CAA73B>;` -/
def philox4x64 (d64 : Nat := 64) : PhiloxParams :=
  { digits := d64, w := 64, n := 4, r := 10,
    consts := [0xCA5A826395121157, 0x9E3779B97F4A7C15, 0xD2E7470EE14C6C93, 0xBB67AE8584CAA73B] }

/-- [rand.predef]/1–9,/11,/12: the table of "Required behavior" paragraphs:
for each predefined engine (as an `EngineModel`, at the minimum widths of
`uint_fast32_t`/`uint_fast64_t`), its name, the paragraph number, and the
value that "the 10000th consecutive invocation of a default-constructed
object" produces. -/
def predefTable : List (String × Nat × EngineModel × Nat) :=
  [("minstd_rand0", 1, (minstd_rand0).engine, 1043618065),
   ("minstd_rand", 2, (minstd_rand).engine, 399268537),
   ("mt19937", 3, (mt19937).engine, 4123659995),
   ("mt19937_64", 4, (mt19937_64).engine, 9981545732273789042),
   ("ranlux24_base", 5, (ranlux24_base).engine, 7937952),
   ("ranlux48_base", 6, (ranlux48_base).engine, 61839128582725),
   ("ranlux24", 7, (ranlux24).engine, 9901578),
   ("ranlux48", 8, (ranlux48).engine, 249142670248501),
   ("knuth_b", 9, (knuth_b).engine, 1112339016),
   ("philox4x32", 11, (philox4x32).engine, 1955073260),
   ("philox4x64", 12, (philox4x64).engine, 3409172418970261260)]

/-- [rand.predef]/1–9,/11,/12: the required behavior of an engine type: "The
10000th consecutive invocation of a default-constructed object of type `E`
produces the value `v`." -/
def RequiredBehavior (E : EngineModel) (v : Nat) : Prop := E.nthOfDefault 10000 = v

instance (E : EngineModel) (v : Nat) : Decidable (RequiredBehavior E v) :=
  inferInstanceAs (Decidable (_ = _))

/-- [rand.predef]/10: "The choice of engine type named by this typedef
[`default_random_engine`] is implementation-defined": an explicit
implementation choice. The only constraint is that it is an engine type
([rand.req.eng]), which `EngineModel` carries. -/
structure DefaultRandomEngineChoice where
  /-- The engine type named by `default_random_engine`. -/
  engine : EngineModel
  /-- `result_type` of the chosen engine is an unsigned integer type
  ([rand.req.urng]) of this width, bounding `max()`. -/
  digits : Nat
  /-- [rand.req.urng]: `min() < max()`. -/
  min_lt_max : engine.min < engine.max
  /-- `max()` is representable in `result_type`. -/
  max_lt : engine.max < 2 ^ digits

/-- [rand.predef]/10, note: implementations can select different engines, so
"code that uses this typedef need not generate identical sequences across
implementations": two conforming choices whose first values differ. -/
theorem defaultRandomEngine_not_portable :
    ∃ c₁ c₂ : DefaultRandomEngineChoice,
      c₁.engine.nthOfDefault 1 ≠ c₂.engine.nthOfDefault 1 :=
  ⟨⟨(minstd_rand0).engine, 32, by decide, by decide⟩,
   ⟨(minstd_rand).engine, 32, by decide, by decide⟩, by decide⟩

-- The predefined instantiations satisfy the relations required of their
-- templates ([rand.eng.lcong]/3, [rand.eng.mers]/5, [rand.eng.sub]/5,
-- [rand.eng.philox]/5, [rand.adapt.disc]/4, [rand.adapt.shuf]/4).
#guard (minstd_rand0).conformance = .wellFormed
#guard (minstd_rand).conformance = .wellFormed
#guard (mt19937).conformance = .wellFormed
#guard (mt19937_64).conformance = .wellFormed
#guard (ranlux24_base).conformance = .wellFormed
#guard (ranlux48_base).conformance = .wellFormed
#guard (ranlux24).conformance = .wellFormed
#guard (ranlux48).conformance = .wellFormed
#guard (knuth_b).conformance = .wellFormed
#guard (philox4x32).conformance = .wellFormed
#guard (philox4x64).conformance = .wellFormed

-- [rand.predef]/1
#guard decide (RequiredBehavior (minstd_rand0).engine 1043618065)
-- [rand.predef]/2
#guard decide (RequiredBehavior (minstd_rand).engine 399268537)
-- [rand.predef]/3
#guard decide (RequiredBehavior (mt19937).engine 4123659995)
-- [rand.predef]/4
#guard decide (RequiredBehavior (mt19937_64).engine 9981545732273789042)
-- [rand.predef]/5
#guard decide (RequiredBehavior (ranlux24_base).engine 7937952)
-- [rand.predef]/6
#guard decide (RequiredBehavior (ranlux48_base).engine 61839128582725)
-- [rand.predef]/7
#guard decide (RequiredBehavior (ranlux24).engine 9901578)
-- [rand.predef]/8
#guard decide (RequiredBehavior (ranlux48).engine 249142670248501)
-- [rand.predef]/9
#guard decide (RequiredBehavior (knuth_b).engine 1112339016)
-- [rand.predef]/11
#guard decide (RequiredBehavior (philox4x32).engine 1955073260)
-- [rand.predef]/12
#guard decide (RequiredBehavior (philox4x64).engine 3409172418970261260)
-- The whole table at once.
#guard predefTable.all fun (_, _, E, v) => decide (RequiredBehavior E v)

end CppStd.Numerics.Part02
