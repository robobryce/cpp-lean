import CppStd.U.Threads01.Common
import CppStd.U.Threads01.Timing
import CppStd.U.Threads01.Lockable
import CppStd.U.Threads01.General
import CppStd.U.Threads01.StopToken.State
import CppStd.U.Threads01.StopToken.Concepts
import CppStd.U.Threads01.StopToken.Classes
import CppStd.U.Threads01.StopToken.Never
import CppStd.U.Threads01.StopToken.Inplace
import CppStd.U.Threads01.StopToken.Intro
import CppStd.U.Threads01.Threads.General
import CppStd.U.Threads01.Threads.Attributes
import CppStd.U.Threads01.Threads.Id
import CppStd.U.Threads01.Threads.Thread
import CppStd.U.Threads01.Threads.JThread
import CppStd.U.Threads01.Threads.ThisThread
import CppStd.U.Threads01.Threads.Components
import CppStd.U.Threads01.Threads.IdAlloc
/-!
# Threads (threads-01)

Formalization of the C++ working draft Clause [threads], subclauses
[thread.general] through [thread.thread.this] (and the [atomics] section title),
in module `CppStd.U.Threads01`, namespace `CppStd.Threads01`.

The unit is organized into helper modules:

- `Threads01.Common`: execution agents, exceptions ([thread.req.exception]),
  native handles ([thread.req.native]) and type-trait oracles.
- `Threads01.Timing`: timing specifications ([thread.req.timing]).
- `Threads01.Lockable`: requirements for Lockable types ([thread.req.lockable]).
- `Threads01.General`: [thread.general], [thread.req.paramname] and the
  clause summary.
- `Threads01.StopToken.State`, `.Concepts`, `.Classes`, `.Never`, `.Inplace`,
  `.Intro`: stop tokens and stop requests ([thread.stoptoken]).
- `Threads01.Threads.General`, `.Attributes`, `.Id`, `.Thread`, `.JThread`,
  `.ThisThread`: threads ([thread.threads]) and `this_thread`
  ([thread.thread.this]).
- `Threads01.Threads.Components`: the components of [thread.threads.general]/1
  (creating and managing threads, one-to-one mapping to OS threads).
- `Threads01.Threads.IdAlloc`: reuse of the ids of terminated threads
  ([thread.thread.id]/3) and use of ids as keys in associative containers
  ([thread.thread.id]/4).
-/

