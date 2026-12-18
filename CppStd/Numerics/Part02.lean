import CppStd.Numerics.Part02.Basic
import CppStd.Numerics.Part02.Engines
import CppStd.Numerics.Part02.Philox
import CppStd.Numerics.Part02.Adaptors
import CppStd.Numerics.Part02.Predef
import CppStd.Numerics.Part02.Util
import CppStd.Numerics.Part02.Prob
import CppStd.Numerics.Part02.Device
import CppStd.Numerics.Part02.Canonical

/-!
# [rand.eng] – [rand.util.canonical]  (numerics.tex, lines 2590–4481)

Formalization of the random number engine class templates, engine adaptors,
predefined engines, `random_device`, `seed_seq` and `generate_canonical`.

* `Basic`    — shared vocabulary; [rand.eng.general], [rand.adapt.general]
* `Engines`  — [rand.eng.lcong], [rand.eng.mers], [rand.eng.sub]
* `Philox`   — [rand.eng.philox]
* `Adaptors` — [rand.adapt.disc], [rand.adapt.ibits], [rand.adapt.shuf]
* `Predef`   — [rand.predef]
* `Util`     — [rand.device], [rand.util.seedseq], [rand.util.canonical]
* `Prob`     — finite counting-measure probability model (shared by the two files below)
* `Device`   — [rand.device]/6: `random_device` outcomes are uniformly distributed
* `Canonical` — [rand.util.canonical]/6: results are "as uniformly distributed as possible"
-/

namespace CppStd.Numerics.Part02

/-- [rand.eng.general]/1: the class templates specified in [rand.eng],
each with its template arguments. -/
inductive EngineTemplate where
  /-- [rand.eng.lcong] `linear_congruential_engine`. -/
  | lcong (P : LcgParams)
  /-- [rand.eng.mers] `mersenne_twister_engine`. -/
  | mers (P : MtParams)
  /-- [rand.eng.sub] `subtract_with_carry_engine`. -/
  | sub (P : SwcParams)
  /-- [rand.eng.philox] `philox_engine`. -/
  | philox (P : PhiloxParams)

/-- [rand.eng.general]/1: "Each type instantiated from a class template
specified in [rand.eng] meets the requirements of a random number engine
type": the engine ([rand.req.eng] operations as an `EngineModel`) that each
instantiation is. -/
def EngineTemplate.engine : EngineTemplate → EngineModel
  | .lcong P => P.engine
  | .mers P => P.engine
  | .sub P => P.engine
  | .philox P => P.engine

/-- [rand.eng.general]/6: "Each template specified in [rand.eng] requires
one or more relationships, involving the value(s) of its constant template
parameter(s), to hold. A program instantiating any of these templates is
ill-formed if any such required relationship fails to hold." -/
def EngineTemplate.conformance : EngineTemplate → Conformance
  | .lcong P => P.conformance
  | .mers P => P.conformance
  | .sub P => P.conformance
  | .philox P => P.conformance

/-- [rand.eng.general]/2: the complexity of each function of each
template. -/
def EngineTemplate.complexity : EngineTemplate → EngineOp → Complexity
  | .lcong _ => LcgParams.complexity
  | .mers P => P.complexity
  | .sub P => P.complexity
  | .philox _ => PhiloxParams.complexity

/-- [rand.adapt.general]/1: the class templates specified in [rand.adapt],
each with its template arguments (including the base engine). -/
inductive AdaptorTemplate where
  /-- [rand.adapt.disc] `discard_block_engine`. -/
  | disc (P : DiscardBlockParams)
  /-- [rand.adapt.ibits] `independent_bits_engine`. -/
  | ibits (P : IndependentBitsParams)
  /-- [rand.adapt.shuf] `shuffle_order_engine`. -/
  | shuf (P : ShuffleOrderParams)

/-- [rand.adapt.general]/1: "Each type instantiated from a class template
specified in [rand.adapt] meets the requirements of a random number engine
adaptor type" ([rand.req.adapt]): the base engine `b` being adapted. -/
def AdaptorTemplate.baseEngine : AdaptorTemplate → EngineModel
  | .disc P => P.E
  | .ibits P => P.E
  | .shuf P => P.E

/-- [rand.adapt.general]/6: "A program instantiating any of these templates
is ill-formed if any such required relationship fails to hold." -/
def AdaptorTemplate.conformance : AdaptorTemplate → Conformance
  | .disc P => P.conformance
  | .ibits P => P.conformance
  | .shuf P => P.conformance

/-- [rand.adapt.general]/2: the complexity of each function of each
adaptor. -/
def AdaptorTemplate.complexity : AdaptorTemplate → EngineOp → Complexity
  | .disc _ => DiscardBlockParams.complexity
  | .ibits _ => IndependentBitsParams.complexity
  | .shuf _ => ShuffleOrderParams.complexity

/-- [rand.adapt.general]/1 with [rand.req.adapt]: the values delivered by an
adaptor's `operator()`, as a relation (the generation of
`independent_bits_engine` is a rejection loop, hence relational): from an
adaptor state, the value produced. For `disc` and `shuf` the adaptor is
itself an `EngineModel` (`DiscardBlockParams.engine`,
`ShuffleOrderParams.engine`). -/
def AdaptorTemplate.Yields : (A : AdaptorTemplate) →
    (match A with
      | .disc P => DiscardBlockState P.E
      | .ibits P => P.State
      | .shuf P => ShuffleOrderState P.E) → Nat → Prop
  | .disc P, st, v => (P.call st).1 = v
  | .ibits P, st, v => ∃ s', P.Call st v s'
  | .shuf P, st, v => (P.call st).1 = v

/-- [rand.eng.general]/5, [rand.adapt.general]/5: "declarations for copy
constructors, for copy assignment operators, for streaming operators, and
for equality and inequality operators are not shown in the synopses";
descriptions are provided "only for engine operations that are not described
in [rand.req.eng] [resp. [rand.req.adapt]] or for operations where there is
additional semantic information". `true` for the operations the synopses
show. -/
def shownInSynopsis : EngineOp → Bool
  | .copyCtor | .copyAssign | .insert | .extract | .equal | .notEqual => false
  | _ => true

/-- [rand.eng.general]/5, [rand.adapt.general]/5: an operation not shown in
the synopses is nevertheless provided, with the semantics (and complexity)
of [rand.req.eng]: its complexity is never overridden in [rand.eng]. -/
theorem notShown_perRequirements (T : EngineTemplate) (op : EngineOp)
    (h : shownInSynopsis op = false) :
    T.complexity op = .perRequirements ∨ T.complexity op = .constant := by
  cases T <;> cases op <;> first | (left; rfl) | (right; rfl) | cases h

/-- [rand.eng.general]/3, [rand.adapt.general]/3,/4: the exception
specification of each function of an engine or adaptor: nothing, except the
`Sseq&` functions. -/
def exceptionSpec (_ : EngineTemplate ⊕ AdaptorTemplate) : EngineOp → Throws := throwsOf

end CppStd.Numerics.Part02
