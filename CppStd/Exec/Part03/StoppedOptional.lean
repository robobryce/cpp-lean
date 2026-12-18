import CppStd.Exec.Part03.IntoVariant

/-!
# [exec.stopped.opt] `execution::stopped_as_optional` and
# [exec.stopped.err] `execution::stopped_as_error`

Both adaptors turn a stopped completion into another completion. Their
specification is at two levels: the completion signatures of the adapted
sender ([exec.stopped.opt]/1, [exec.stopped.err]/1) and the completion
behaviour of the `transform_sender` expression ([exec.stopped.opt]/4,
[exec.stopped.err]/3), built from `then`, `let_stopped`, `just` and
`just_error` ([exec.then], [exec.let.stopped], [exec.just]).
-/

namespace CppStd.Exec.Part03

/-! ## The combinators `then` and `let_stopped` at the completion level -/

/-- [exec.then]: `then(sndr, f)` forwards error and stopped completions
unchanged and completes `set_value(f(ts)...)` for a value completion. -/
def thenComplete (f : Completion → Option Completion) (c : Completion) : Option Completion :=
  if c.sig.tag = .setValue then f c else some c

/-- [exec.let.stopped]: `let_stopped(sndr, f)` forwards value and error
completions unchanged; a stopped completion starts `f()` and completes with
whatever `f()` completes with (here a single completion operation). -/
def letStoppedComplete (f : Completion) (c : Completion) : Option Completion :=
  if c.sig.tag = .setStopped then some f else some c

/-- [exec.just]: `just(v)` completes with `set_value(v)`. -/
def justCompletion (t : Ty) (v : Val t) : Completion where
  sig := ⟨.setValue, [t]⟩
  args := .cons v .nil

/-- [exec.just.error]: `just_error(e)` completes with `set_error(e)`. -/
def justErrorCompletion (t : Ty) (v : Val t) : Completion where
  sig := ⟨.setError, [t]⟩
  args := .cons v .nil

/-- Composition of completion maps: the first is applied to the child's
completion, the second to the result (as nested adaptors would). -/
def CompleteMap.andThen (f g : CompleteMap) (c : Completion) : Option Completion := (f c).bind g

/-! ## `stopped_as_optional` -/

/-- [exec.stopped.opt]/1: the value completion signature of the adapted sender:
`set_value_t(optional<V>)` where `V` is the child's single value type. -/
def stoppedOptionalValueSig (V : Ty) : CompletionSignature := ⟨.setValue, [.optional V]⟩

/-- The completion signatures of the sender produced by `stopped_as_optional`:
the child's error signatures and `set_value_t(optional<V>)`; it never
completes with stopped. `none` when `V` is ill-formed or `void`. -/
def stoppedOptionalSigs (cs : CompletionSignatures) : Option CompletionSignatures :=
  (singleSenderValueType cs).bind fun V =>
    if V = .void then none
    else some ⟨(cs.sigs.filter fun s => s.tag == .setError) ++ [stoppedOptionalValueSig V]⟩

/-- A `stopped_as_optional` sender never completes with stopped. -/
theorem stoppedOptionalSigs_sendsStopped {cs : CompletionSignatures}
    (cs' : CompletionSignatures) (h : stoppedOptionalSigs cs = some cs') : sendsStopped cs' = false := by
  simp only [stoppedOptionalSigs] at h
  cases hV : singleSenderValueType cs with
  | none => rw [hV] at h; simp at h
  | some V =>
    rw [hV, Option.bind_some] at h
    split at h
    · cases h
    · cases h
      rw [sendsStopped_false_iff]
      intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · have h3 := (List.mem_filter.mp h1).2
        simp only [beq_iff_eq] at h3
        rw [h3]; simp
      · rw [List.mem_singleton.mp h2]
        simp [stoppedOptionalValueSig]

/-- Every error signature of the child is kept. -/
theorem stoppedOptionalSigs_errors {cs cs' : CompletionSignatures}
    (h : stoppedOptionalSigs cs = some cs') {s : CompletionSignature}
    (hs : s ∈ cs.sigs) (ht : s.tag = .setError) : s ∈ cs'.sigs := by
  simp only [stoppedOptionalSigs] at h
  cases hV : singleSenderValueType cs with
  | none => rw [hV] at h; simp at h
  | some V =>
    rw [hV] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h
    · cases h
      simp only [List.mem_append, List.mem_filter]
      exact Or.inl ⟨hs, by simp [ht]⟩

/-- The engaged `optional<singleValueTypeOf c.sig.args>` completion produced
from a value completion `c`: `optional<V>(in_place, ts...)` holding `c`'s
value. -/
def stoppedOptionalEngaged (c : Completion) : Completion :=
  ⟨⟨.setValue, [.optional (singleValueTypeOf c.sig.args)]⟩,
    .cons (.optionalVal c.toOptional) .nil⟩

/-- The disengaged `optional<V>` completion produced from a stopped
completion: `just(optional<V>())` completes with `set_value(optional<V>())`
holding a disengaged optional. -/
def stoppedOptionalDisengaged (V : Ty) : Completion :=
  justCompletion (.optional V) (.optionalVal .none)

/-- [exec.stopped.opt]/4: the completion behaviour of
`let_stopped(then(child, []<Ts...>{ return optional<V>(in_place, ts...); }),
just(optional<V>()))`: a value completion becomes an engaged `optional`
holding the value; a stopped completion becomes a disengaged `optional<V>`;
an error completion is forwarded. -/
def stoppedOptionalComplete (V : Ty) : CompleteMap :=
  CompleteMap.andThen (thenComplete (some ∘ stoppedOptionalEngaged))
    (letStoppedComplete (stoppedOptionalDisengaged V))

theorem stoppedOptionalComplete_not_stopped {V : Ty} {c c' : Completion}
    (h : stoppedOptionalComplete V c = some c') : c'.sig.tag ≠ .setStopped := by
  simp only [stoppedOptionalComplete, CompleteMap.andThen, thenComplete, Function.comp_apply] at h
  split at h <;> rw [Option.bind_some] at h <;> simp only [letStoppedComplete] at h <;>
    split at h <;> cases h <;>
    simp_all [stoppedOptionalEngaged, stoppedOptionalDisengaged, justCompletion]

/-- An error completion is forwarded unchanged. -/
theorem stoppedOptionalComplete_forward {V : Ty} {c : Completion}
    (h : c.sig.tag = .setError) : stoppedOptionalComplete V c = some c := by
  simp only [stoppedOptionalComplete, CompleteMap.andThen, thenComplete, Function.comp_apply]
  rw [ite_eq_right (by rw [h]; exact CompletionTag.noConfusion), Option.bind_some]
  simp only [letStoppedComplete]
  rw [ite_eq_right (by rw [h]; exact CompletionTag.noConfusion)]

/-- A value completion becomes an engaged optional whose value type is the
single value type of the completion's arguments. -/
theorem stoppedOptionalComplete_setValue {V : Ty} {c : Completion}
    (h : c.sig.tag = .setValue) : stoppedOptionalComplete V c = some (stoppedOptionalEngaged c) := by
  simp only [stoppedOptionalComplete, CompleteMap.andThen, thenComplete, Function.comp_apply]
  rw [ite_eq_left h, Option.bind_some]
  simp only [letStoppedComplete]
  rw [ite_eq_right (by simp [stoppedOptionalEngaged])]

/-- A stopped completion becomes a disengaged `optional<V>`. -/
theorem stoppedOptionalComplete_stopped {V : Ty} {c : Completion}
    (h : c.sig.tag = .setStopped) : stoppedOptionalComplete V c = some (stoppedOptionalDisengaged V) := by
  simp only [stoppedOptionalComplete, CompleteMap.andThen, thenComplete, Function.comp_apply]
  rw [ite_eq_right (by rw [h]; exact CompletionTag.noConfusion), Option.bind_some]
  simp only [letStoppedComplete]
  rw [ite_eq_left h]

/-- When the child's value signatures are exactly `[s.args]` for a value
signature `s`, the single value type of the child is the single value type of
`s`'s arguments: the engaged optional's type is `optional<V>`. -/
theorem singleValueTypeOf_eq_of_valueArgLists {cs : CompletionSignatures}
    {s : CompletionSignature} (h : valueArgLists cs = [s.args]) :
    singleSenderValueType cs = some (singleValueTypeOf s.args) := by
  simp only [singleSenderValueType, h]
  rfl

/-- If the child's value signatures are `[s.args]`, the engaged completion of a
value completion with signature `s` has the adaptor's value signature. -/
theorem stoppedOptionalEngaged_sig {cs : CompletionSignatures} {s : CompletionSignature}
    {c : Completion} (h : valueArgLists cs = [s.args]) (hc : c.sig = s) :
    (stoppedOptionalEngaged c).sig = stoppedOptionalValueSig ((singleSenderValueType cs).getD .void) := by
  simp only [stoppedOptionalEngaged]
  rw [hc, singleValueTypeOf_eq_of_valueArgLists h]
  rfl

/-- [exec.stopped.opt]/2: the name denotes a pipeable sender adaptor object and
`stopped_as_optional(sndr)` is expression-equivalent to
`make-sender(stopped_as_optional, {}, sndr)`: a basic sender with the tag,
empty data and `sndr` as its only child. -/
def stoppedOptionalSender (Sndr : Ty) : BasicSender where
  tag := .stoppedAsOptional
  data := .atom "empty"
  children := [Sndr]

/-- [exec.stopped.opt]/3: `impls-for<stopped_as_optional_t>::check-types<Sndr, Env...>()`
first applies `default-impls::check-types` (the child's completion signatures
in `FWD-ENV-T(Env)` must be computable) and then throws unless
`single-sender-value-type<child-type<Sndr>, FWD-ENV-T(Env)>` is not `void`. -/
def stoppedOptionalCheckTypes (childWellFormed : Bool)
    (childSigs : CompletionSignatures) : Conformance :=
  if childWellFormed ∧ singleSenderValueType childSigs ≠ some .void ∧
      (singleSenderValueType childSigs).isSome then .wellFormed
  else .illFormed

/-- [exec.stopped.opt]/4: `stopped_as_optional.transform_sender(set_value, sndr, env)`
is ill-formed unless `sender-for<Sndr, stopped_as_optional_t>`; otherwise it
is `not-a-sender()` unless `sender_in<child-type<Sndr>, FWD-ENV-T(Env)>`;
otherwise it is the `let_stopped(then(...), just(...))` sender. -/
def stoppedOptionalTransform (T : Traits) (Sndr : Ty) (childSigs : CompletionSignatures) :
    TransformResult CompletionSignatures :=
  if senderFor T Sndr .stoppedAsOptional ∧ T.senderIn Sndr (.atom "FWD-ENV-T") then
    match stoppedOptionalSigs childSigs with
    | some cs' => .sender cs'
    | none => .illFormed
  else if senderFor T Sndr .stoppedAsOptional then .notASender
  else .illFormed

/-- When `transform_sender` yields a sender, its completion behaviour is
`stoppedOptionalComplete` and it never sends stopped. -/
theorem stoppedOptionalTransform_sender {T : Traits} {Sndr : Ty} {childSigs cs' : CompletionSignatures}
    (h : stoppedOptionalTransform T Sndr childSigs = .sender cs') :
    stoppedOptionalSigs childSigs = some cs' := by
  simp only [stoppedOptionalTransform] at h
  split at h <;> split at h <;> simp_all

/-- [exec.stopped.err]/1: the stopped completion is mapped to the error
completion `set_error_t(Err)`. -/
def stoppedErrorSig (E : Ty) : CompletionSignature := ⟨.setError, [E]⟩

/-- The completion signatures of the sender produced by `stopped_as_error`:
the child's signatures with every `set_stopped_t()` replaced by
`set_error_t(Err)`. -/
def stoppedErrorSigs (E : Ty) (cs : CompletionSignatures) : CompletionSignatures :=
  ⟨cs.sigs.map fun s => if s.tag = .setStopped then stoppedErrorSig E else s⟩

/-- A `stopped_as_error` sender never completes with stopped. -/
theorem stoppedErrorSigs_sendsStopped (E : Ty) (cs : CompletionSignatures) :
    sendsStopped (stoppedErrorSigs E cs) = false := by
  rw [sendsStopped_false_iff, stoppedErrorSigs]
  intro s hs
  rw [List.mem_map] at hs
  obtain ⟨s', _, rfl⟩ := hs
  split
  · simp [stoppedErrorSig]
  · rename_i h; exact h

/-- [exec.stopped.err]/3: `let_stopped(child, [err]{ return just_error(std::move(err)); })`:
a stopped completion becomes `set_error(err)`, i.e. the completion operation
`err` (an error completion holding the error object stored as data); every
other completion is forwarded unchanged. -/
def stoppedErrorComplete (err : Completion) : CompleteMap :=
  letStoppedComplete err

/-- [exec.stopped.err]/2: `stopped_as_error(sndr, err)` is ill-formed unless
`Sndr` satisfies `sender` and `Err` satisfies `movable-value`; otherwise it is
expression-equivalent to `make-sender(stopped_as_error, err, sndr)`. -/
def stoppedErrorWellFormed (T : Traits) (Sndr Err : Ty) : Conformance :=
  if T.sender Sndr ∧ T.movableValue Err then .wellFormed else .illFormed

/-- The `basic-sender<stopped_as_error_t, Err, Sndr>` produced by `make-sender`. -/
def stoppedErrorSender (Err Sndr : Ty) : BasicSender where
  tag := .stoppedAsError
  data := Err
  children := [Sndr]

/-- [exec.stopped.err]/3: `stopped_as_error.transform_sender(set_value, sndr, env)`
is ill-formed unless `sender-for<Sndr, stopped_as_error_t>`; otherwise it is
the `let_stopped(...)` sender, whose completion signatures are those of the
child with `set_stopped_t()` replaced by `set_error_t(Err)`. -/
def stoppedErrorTransform (T : Traits) (Sndr Err : Ty) (childSigs : CompletionSignatures) :
    TransformResult CompletionSignatures :=
  if senderFor T Sndr .stoppedAsError = true then .sender (stoppedErrorSigs Err childSigs)
  else .illFormed

/-- A stopped completion of the child becomes the error completion. -/
theorem stoppedErrorComplete_stopped (err : Completion) {c : Completion}
    (h : c.sig.tag = .setStopped) : stoppedErrorComplete err c = some err := by
  simp only [stoppedErrorComplete, letStoppedComplete]
  rw [ite_eq_left h]

/-- A non-stopped completion is forwarded unchanged. -/
theorem stoppedErrorComplete_forward (err : Completion) {c : Completion}
    (h : c.sig.tag ≠ .setStopped) : stoppedErrorComplete err c = some c := by
  simp only [stoppedErrorComplete, letStoppedComplete]
  rw [ite_eq_right h]

/-- The transformed sender never completes with stopped. -/
theorem stoppedErrorTransform_sender_not_stopped {T : Traits} {Sndr Err : Ty}
    {childSigs cs' : CompletionSignatures}
    (h : stoppedErrorTransform T Sndr Err childSigs = .sender cs') :
    sendsStopped cs' = false := by
  simp only [stoppedErrorTransform] at h
  split at h
  · cases h
    exact stoppedErrorSigs_sendsStopped Err childSigs
  · cases h

/-- Example ([exec.stopped.err]/1): a child with signatures
`set_value_t(int)`, `set_error_t(exception_ptr)`, `set_stopped_t()` adapted
with `Err = error_code` yields `set_value_t(int)`, `set_error_t(exception_ptr)`
and `set_error_t(error_code)`. -/
example : stoppedErrorSigs .errorCode
    ⟨[⟨.setValue, [.int]⟩, ⟨.setError, [.exceptionPtr]⟩, ⟨.setStopped, []⟩]⟩ =
    ⟨[⟨.setValue, [.int]⟩, ⟨.setError, [.exceptionPtr]⟩, ⟨.setError, [.errorCode]⟩]⟩ := by
  decide

/-- Example ([exec.stopped.opt]/1): a child with signatures `set_value_t(int)`,
`set_error_t(exception_ptr)`, `set_stopped_t()` adapted by `stopped_as_optional`
yields `set_value_t(optional<int>)` and `set_error_t(exception_ptr)`. -/
example : stoppedOptionalSigs ⟨[⟨.setValue, [.int]⟩, ⟨.setError, [.exceptionPtr]⟩, ⟨.setStopped, []⟩]⟩ =
    some ⟨[⟨.setError, [.exceptionPtr]⟩, ⟨.setValue, [.optional .int]⟩]⟩ := by
  decide

end CppStd.Exec.Part03
