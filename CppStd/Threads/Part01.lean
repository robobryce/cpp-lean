import CppStd.Threads.Part01.Common
import CppStd.Threads.Part01.Timing
import CppStd.Threads.Part01.Lockable
import CppStd.Threads.Part01.General
import CppStd.Threads.Part01.StopToken.State
import CppStd.Threads.Part01.StopToken.Concepts
import CppStd.Threads.Part01.StopToken.Classes
import CppStd.Threads.Part01.StopToken.Never
import CppStd.Threads.Part01.StopToken.Inplace
import CppStd.Threads.Part01.StopToken.Intro
import CppStd.Threads.Part01.Threads.General
import CppStd.Threads.Part01.Threads.Attributes
import CppStd.Threads.Part01.Threads.Id
import CppStd.Threads.Part01.Threads.Thread
import CppStd.Threads.Part01.Threads.JThread
import CppStd.Threads.Part01.Threads.ThisThread
import CppStd.Threads.Part01.Threads.Components
import CppStd.Threads.Part01.Threads.IdAlloc
/-!
# Threads (threads-01)

Formalization of the C++ working draft Clause [threads], subclauses
[thread.general] through [thread.thread.this] (and the [atomics] section title),
in module `CppStd.Threads.Part01`, namespace `CppStd.Threads.Part01`.

The unit is organized into helper modules:

- `Threads.Part01.Common`: execution agents, exceptions ([thread.req.exception]),
  native handles ([thread.req.native]) and type-trait oracles.
- `Threads.Part01.Timing`: timing specifications ([thread.req.timing]).
- `Threads.Part01.Lockable`: requirements for Lockable types ([thread.req.lockable]).
- `Threads.Part01.General`: [thread.general], [thread.req.paramname] and the
  clause summary.
- `Threads.Part01.StopToken.State`, `.Concepts`, `.Classes`, `.Never`, `.Inplace`,
  `.Intro`: stop tokens and stop requests ([thread.stoptoken]).
- `Threads.Part01.Threads.General`, `.Attributes`, `.Id`, `.Thread`, `.JThread`,
  `.ThisThread`: threads ([thread.threads]) and `this_thread`
  ([thread.thread.this]).
- `Threads.Part01.Threads.Components`: the components of [thread.threads.general]/1
  (creating and managing threads, one-to-one mapping to OS threads).
- `Threads.Part01.Threads.IdAlloc`: reuse of the ids of terminated threads
  ([thread.thread.id]/3) and use of ids as keys in associative containers
  ([thread.thread.id]/4).
-/

