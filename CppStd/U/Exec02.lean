import CppStd.U.Exec02.Basic
import CppStd.U.Exec02.Awaitable
import CppStd.U.Exec02.Domain
import CppStd.U.Exec02.GetComplSigs
import CppStd.U.Exec02.SndConcepts
import CppStd.U.Exec02.Connect
import CppStd.U.Exec02.Factories
import CppStd.U.Exec02.Adapt
import CppStd.U.Exec02.ScheduleOn
import CppStd.U.Exec02.ThenLet
import CppStd.U.Exec02.BulkWhenAll
import CppStd.U.Exec02.SndConceptsRemarks
import CppStd.U.Exec02.AdaptGeneral
import CppStd.U.Exec02.ContinuesOnState
import CppStd.U.Exec02.LetReceiver
import CppStd.U.Exec02.BulkPolicy

/-!
# Execution library, unit exec-02 ([exec.snd.concepts] … [exec.when.all])

This module assembles the helper modules of the unit; everything lives in
the `CppStd.Exec02` namespace.

- Basic.lean: vocabulary — types, completion signatures, environments,
  type-level facts owned by other subclauses (`TypeInfo`), asynchronous
  operations and their traces.
- Awaitable.lean: [exec.awaitable].
- Domain.lean: [exec.domain.indeterminate], [exec.domain.default],
  [exec.snd.transform], [exec.snd.apply].
- GetComplSigs.lean: [exec.getcomplsigs].
- SndConcepts.lean: [exec.snd.concepts].
- Connect.lean: [exec.connect].
- Factories.lean: [exec.factories], [exec.schedule], [exec.just],
  [exec.read.env].
- Adapt.lean: [exec.adapt.general], [exec.adapt.obj], [exec.write.env],
  [exec.unstoppable].
- ScheduleOn.lean: [exec.schedule.from], [exec.starts.on], [exec.continues.on],
  [exec.on].
- ThenLet.lean: [exec.then], [exec.let].
- BulkWhenAll.lean: [exec.bulk], [exec.when.all].
- SndConceptsRemarks.lean: the remarks of [exec.snd.concepts]/4 on
  `enable_sender` specializations, and the /1 note on dependent senders.
- AdaptGeneral.lean: [exec.adapt.general]/1 (the set of sender adaptors) and
  the common completion domain/scheduler queries of /3.
- ContinuesOnState.lean: the `state-type` class of [exec.continues.on] and its
  structured binding (/7) and exception specifications (/5, /9).
- LetReceiver.lean: `receiver2` and `let-state` of [exec.let]/10 and the
  exception specification of the nested `connect`.
- BulkPolicy.lean: execution policies and their permissions
  ([algorithms.parallel.exec]) over the invocations of [exec.bulk]/7.
-/
