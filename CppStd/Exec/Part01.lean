import CppStd.Exec.Part01.Model
import CppStd.Exec.Part01.Queryable
import CppStd.Exec.Part01.General
import CppStd.Exec.Part01.AsyncOps
import CppStd.Exec.Part01.Queries
import CppStd.Exec.Part01.Sched
import CppStd.Exec.Part01.Syn
import CppStd.Exec.Part01.Recv
import CppStd.Exec.Part01.Snd

namespace CppStd.Exec.Part01

#check Env.asConst
#check ModelsQueryable
#check asExceptPtr
#check OpTrace.completion_needs_start
#check getCompletionDomain_of_scheduler_default
#check schedulerEqualitySound_valueBeq
#check infallibleScheduler_signatures
#check modelsReceiverOfSender_of_noThrow
#check setStopped_void
#check destroyDuringOperation_defined
#check basicReceiver_hasCompletions
#check tryEval_throws
#check callWithDefault_exitsWithException
#check singleSender_of_wf1
#check variantOrEmpty_of_cons
#check scheduleSender_completionSchedulerOfSender
#check InliningDecision.not_inlines_of_notInlinable
#check inlineAttrs_completionScheduler

end CppStd.Exec.Part01
