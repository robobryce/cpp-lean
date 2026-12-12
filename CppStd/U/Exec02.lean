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
-/
