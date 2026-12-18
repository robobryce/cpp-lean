import CppStd.Diagnostics.Part01.Basic

/-!
# [errno] Error numbers, and `enum class errc` of [system.error.syn]

The enumerations and tables in this file are transcribed from the synopses
[cerrno.syn] and [system.error.syn].
-/

namespace CppStd.Diagnostics.Part01

/-! ## [cerrno.syn] -/

/-- [cerrno.syn]: the error-number macros defined by `<cerrno>` (all are
freestanding), in synopsis order. -/
inductive ErrnoMacro where
  | E2BIG | EACCES | EADDRINUSE | EADDRNOTAVAIL | EAFNOSUPPORT | EAGAIN | EALREADY | EBADF
  | EBADMSG | EBUSY | ECANCELED | ECHILD | ECONNABORTED | ECONNREFUSED | ECONNRESET | EDEADLK
  | EDESTADDRREQ | EDOM | EEXIST | EFAULT | EFBIG | EHOSTUNREACH | EIDRM | EILSEQ | EINPROGRESS
  | EINTR | EINVAL | EIO | EISCONN | EISDIR | ELOOP | EMFILE | EMLINK | EMSGSIZE | ENAMETOOLONG
  | ENETDOWN | ENETRESET | ENETUNREACH | ENFILE | ENOBUFS | ENODEV | ENOENT | ENOEXEC | ENOLCK
  | ENOLINK | ENOMEM | ENOMSG | ENOPROTOOPT | ENOSPC | ENOSYS | ENOTCONN | ENOTDIR | ENOTEMPTY
  | ENOTRECOVERABLE | ENOTSOCK | ENOTSUP | ENOTTY | ENXIO | EOPNOTSUPP | EOVERFLOW | EOWNERDEAD
  | EPERM | EPIPE | EPROTO | EPROTONOSUPPORT | EPROTOTYPE | ERANGE | EROFS | ESPIPE | ESRCH
  | ETIMEDOUT | ETXTBSY | EWOULDBLOCK | EXDEV
  deriving Repr, DecidableEq, Inhabited

/-- [cerrno.syn]: all error-number macros, in synopsis order. -/
def ErrnoMacro.all : List ErrnoMacro :=
  [.E2BIG, .EACCES, .EADDRINUSE, .EADDRNOTAVAIL, .EAFNOSUPPORT, .EAGAIN, .EALREADY, .EBADF,
   .EBADMSG, .EBUSY, .ECANCELED, .ECHILD, .ECONNABORTED, .ECONNREFUSED, .ECONNRESET, .EDEADLK,
   .EDESTADDRREQ, .EDOM, .EEXIST, .EFAULT, .EFBIG, .EHOSTUNREACH, .EIDRM, .EILSEQ,
   .EINPROGRESS, .EINTR, .EINVAL, .EIO, .EISCONN, .EISDIR, .ELOOP, .EMFILE, .EMLINK, .EMSGSIZE,
   .ENAMETOOLONG, .ENETDOWN, .ENETRESET, .ENETUNREACH, .ENFILE, .ENOBUFS, .ENODEV, .ENOENT,
   .ENOEXEC, .ENOLCK, .ENOLINK, .ENOMEM, .ENOMSG, .ENOPROTOOPT, .ENOSPC, .ENOSYS, .ENOTCONN,
   .ENOTDIR, .ENOTEMPTY, .ENOTRECOVERABLE, .ENOTSOCK, .ENOTSUP, .ENOTTY, .ENXIO, .EOPNOTSUPP,
   .EOVERFLOW, .EOWNERDEAD, .EPERM, .EPIPE, .EPROTO, .EPROTONOSUPPORT, .EPROTOTYPE, .ERANGE,
   .EROFS, .ESPIPE, .ESRCH, .ETIMEDOUT, .ETXTBSY, .EWOULDBLOCK, .EXDEV]

/-- [cerrno.syn]: the synopsis lists 74 error-number macros. -/
theorem ErrnoMacro.all_length : ErrnoMacro.all.length = 74 := by decide

/-- [cerrno.syn]: `ErrnoMacro.all` lists every macro. -/
theorem ErrnoMacro.mem_all (m : ErrnoMacro) : m ∈ ErrnoMacro.all := by cases m <;> decide

/-- Spelling of the macro name. -/
def ErrnoMacro.name : ErrnoMacro → String
  | .E2BIG => "E2BIG" | .EACCES => "EACCES" | .EADDRINUSE => "EADDRINUSE"
  | .EADDRNOTAVAIL => "EADDRNOTAVAIL" | .EAFNOSUPPORT => "EAFNOSUPPORT" | .EAGAIN => "EAGAIN"
  | .EALREADY => "EALREADY" | .EBADF => "EBADF" | .EBADMSG => "EBADMSG" | .EBUSY => "EBUSY"
  | .ECANCELED => "ECANCELED" | .ECHILD => "ECHILD" | .ECONNABORTED => "ECONNABORTED"
  | .ECONNREFUSED => "ECONNREFUSED" | .ECONNRESET => "ECONNRESET" | .EDEADLK => "EDEADLK"
  | .EDESTADDRREQ => "EDESTADDRREQ" | .EDOM => "EDOM" | .EEXIST => "EEXIST"
  | .EFAULT => "EFAULT" | .EFBIG => "EFBIG" | .EHOSTUNREACH => "EHOSTUNREACH"
  | .EIDRM => "EIDRM" | .EILSEQ => "EILSEQ" | .EINPROGRESS => "EINPROGRESS" | .EINTR => "EINTR"
  | .EINVAL => "EINVAL" | .EIO => "EIO" | .EISCONN => "EISCONN" | .EISDIR => "EISDIR"
  | .ELOOP => "ELOOP" | .EMFILE => "EMFILE" | .EMLINK => "EMLINK" | .EMSGSIZE => "EMSGSIZE"
  | .ENAMETOOLONG => "ENAMETOOLONG" | .ENETDOWN => "ENETDOWN" | .ENETRESET => "ENETRESET"
  | .ENETUNREACH => "ENETUNREACH" | .ENFILE => "ENFILE" | .ENOBUFS => "ENOBUFS"
  | .ENODEV => "ENODEV" | .ENOENT => "ENOENT" | .ENOEXEC => "ENOEXEC" | .ENOLCK => "ENOLCK"
  | .ENOLINK => "ENOLINK" | .ENOMEM => "ENOMEM" | .ENOMSG => "ENOMSG"
  | .ENOPROTOOPT => "ENOPROTOOPT" | .ENOSPC => "ENOSPC" | .ENOSYS => "ENOSYS"
  | .ENOTCONN => "ENOTCONN" | .ENOTDIR => "ENOTDIR" | .ENOTEMPTY => "ENOTEMPTY"
  | .ENOTRECOVERABLE => "ENOTRECOVERABLE" | .ENOTSOCK => "ENOTSOCK" | .ENOTSUP => "ENOTSUP"
  | .ENOTTY => "ENOTTY" | .ENXIO => "ENXIO" | .EOPNOTSUPP => "EOPNOTSUPP"
  | .EOVERFLOW => "EOVERFLOW" | .EOWNERDEAD => "EOWNERDEAD" | .EPERM => "EPERM"
  | .EPIPE => "EPIPE" | .EPROTO => "EPROTO" | .EPROTONOSUPPORT => "EPROTONOSUPPORT"
  | .EPROTOTYPE => "EPROTOTYPE" | .ERANGE => "ERANGE" | .EROFS => "EROFS" | .ESPIPE => "ESPIPE"
  | .ESRCH => "ESRCH" | .ETIMEDOUT => "ETIMEDOUT" | .ETXTBSY => "ETXTBSY"
  | .EWOULDBLOCK => "EWOULDBLOCK" | .EXDEV => "EXDEV"

/-- [errno.general]/1, [cerrno.syn]/1: the contents of `<cerrno>` are the
same as the POSIX header `<errno.h>`, and the meaning of the macros is
defined by the POSIX standard. What POSIX fixes is delegated here: the
(`int`) value each macro expands to. -/
structure PosixErrno where
  /-- The value of the integer constant expression the macro expands to. -/
  value : ErrnoMacro → Int

/-- Identity of a thread of execution ([intro.multithread]). -/
abbrev ThreadId := Nat

/-- [errno.general]/1: `errno` shall be defined as a macro (it designates a
modifiable `int` lvalue, ISO C 7.5), and a separate `errno` value is provided
for each thread. The state of `errno` is therefore one `int` per thread. -/
abbrev ErrnoState := ThreadId → Int

/-- The value the `errno` macro designates when evaluated on thread `t`. -/
def ErrnoState.read (s : ErrnoState) (t : ThreadId) : Int := s t

/-- Assignment `errno = v` evaluated on thread `t`. -/
def ErrnoState.write (s : ErrnoState) (t : ThreadId) (v : Int) : ErrnoState :=
  fun u => if u = t then v else s u

/-- A thread reads back what it stored in `errno`. -/
theorem ErrnoState.read_write_self (s : ErrnoState) (t : ThreadId) (v : Int) :
    (s.write t v).read t = v := by simp [read, write]

/-- [errno.general]/1: a separate `errno` value is provided for each thread:
a store on one thread is not observed on another. -/
theorem ErrnoState.read_write_other (s : ErrnoState) {t u : ThreadId} (v : Int) (h : u ≠ t) :
    (s.write t v).read u = s.read u := by simp [read, write, h]

/-- [syserr.general]/2: a component, viewed as a state transformer of the
`errno` state, does not change the value of `errno`. -/
def PreservesErrno {α : Type} (op : ErrnoState → α × ErrnoState) : Prop :=
  ∀ s, (op s).2 = s

/-- [syserr.general]/2: every component of [syserr] is specified in this
formalization as a function that does not mention the `errno` state; run
against any `errno` state, such a component preserves it. -/
def withErrno {α : Type} (result : α) : ErrnoState → α × ErrnoState := fun s => (result, s)

/-- [syserr.general]/2: components that do not mention `errno` preserve it. -/
theorem withErrno_preserves {α : Type} (result : α) : PreservesErrno (withErrno result) :=
  fun _ => rfl

/-- [syserr.general]/2: sequencing two `errno`-preserving components
preserves `errno`. -/
theorem PreservesErrno.bind {α β : Type} {f : ErrnoState → α × ErrnoState}
    {g : α → ErrnoState → β × ErrnoState} (hf : PreservesErrno f)
    (hg : ∀ a, PreservesErrno (g a)) :
    PreservesErrno (fun s => g (f s).1 (f s).2) := by
  intro s
  show (g (f s).1 (f s).2).2 = s
  rw [hf s]; exact hg _ s

/-! ## [system.error.syn]: `enum class errc` -/

/-- [system.error.syn]: the enumerators of `enum class errc`
(freestanding), in synopsis order. Lean names are the C++ names. -/
inductive Errc where
  | address_family_not_supported | address_in_use | address_not_available | already_connected
  | argument_list_too_long | argument_out_of_domain | bad_address | bad_file_descriptor
  | bad_message | broken_pipe | connection_aborted | connection_already_in_progress
  | connection_refused | connection_reset | cross_device_link | destination_address_required
  | device_or_resource_busy | directory_not_empty | executable_format_error | file_exists
  | file_too_large | filename_too_long | function_not_supported | host_unreachable
  | identifier_removed | illegal_byte_sequence | inappropriate_io_control_operation
  | interrupted | invalid_argument | invalid_seek | io_error | is_a_directory | message_size
  | network_down | network_reset | network_unreachable | no_buffer_space | no_child_process
  | no_link | no_lock_available | no_message | no_protocol_option | no_space_on_device
  | no_such_device_or_address | no_such_device | no_such_file_or_directory | no_such_process
  | not_a_directory | not_a_socket | not_connected | not_enough_memory | not_supported
  | operation_canceled | operation_in_progress | operation_not_permitted
  | operation_not_supported | operation_would_block | owner_dead | permission_denied
  | protocol_error | protocol_not_supported | read_only_file_system
  | resource_deadlock_would_occur | resource_unavailable_try_again | result_out_of_range
  | state_not_recoverable | text_file_busy | timed_out | too_many_files_open_in_system
  | too_many_files_open | too_many_links | too_many_symbolic_link_levels | value_too_large
  | wrong_protocol_type
  deriving Repr, DecidableEq, Inhabited

/-- [system.error.syn]: all enumerators, in synopsis order. -/
def Errc.all : List Errc :=
  [.address_family_not_supported, .address_in_use, .address_not_available, .already_connected,
   .argument_list_too_long, .argument_out_of_domain, .bad_address, .bad_file_descriptor,
   .bad_message, .broken_pipe, .connection_aborted, .connection_already_in_progress,
   .connection_refused, .connection_reset, .cross_device_link, .destination_address_required,
   .device_or_resource_busy, .directory_not_empty, .executable_format_error, .file_exists,
   .file_too_large, .filename_too_long, .function_not_supported, .host_unreachable,
   .identifier_removed, .illegal_byte_sequence, .inappropriate_io_control_operation,
   .interrupted, .invalid_argument, .invalid_seek, .io_error, .is_a_directory, .message_size,
   .network_down, .network_reset, .network_unreachable, .no_buffer_space, .no_child_process,
   .no_link, .no_lock_available, .no_message, .no_protocol_option, .no_space_on_device,
   .no_such_device_or_address, .no_such_device, .no_such_file_or_directory, .no_such_process,
   .not_a_directory, .not_a_socket, .not_connected, .not_enough_memory, .not_supported,
   .operation_canceled, .operation_in_progress, .operation_not_permitted,
   .operation_not_supported, .operation_would_block, .owner_dead, .permission_denied,
   .protocol_error, .protocol_not_supported, .read_only_file_system,
   .resource_deadlock_would_occur, .resource_unavailable_try_again, .result_out_of_range,
   .state_not_recoverable, .text_file_busy, .timed_out, .too_many_files_open_in_system,
   .too_many_files_open, .too_many_links, .too_many_symbolic_link_levels, .value_too_large,
   .wrong_protocol_type]

/-- [system.error.syn]: `Errc.all` lists every enumerator. -/
theorem Errc.mem_all (e : Errc) : e ∈ Errc.all := by cases e <;> decide

/-- [system.error.syn]: the `<cerrno>` macro shown in the synopsis comment
next to each enumerator. -/
def Errc.macro : Errc → ErrnoMacro
  | .address_family_not_supported => .EAFNOSUPPORT
  | .address_in_use => .EADDRINUSE
  | .address_not_available => .EADDRNOTAVAIL
  | .already_connected => .EISCONN
  | .argument_list_too_long => .E2BIG
  | .argument_out_of_domain => .EDOM
  | .bad_address => .EFAULT
  | .bad_file_descriptor => .EBADF
  | .bad_message => .EBADMSG
  | .broken_pipe => .EPIPE
  | .connection_aborted => .ECONNABORTED
  | .connection_already_in_progress => .EALREADY
  | .connection_refused => .ECONNREFUSED
  | .connection_reset => .ECONNRESET
  | .cross_device_link => .EXDEV
  | .destination_address_required => .EDESTADDRREQ
  | .device_or_resource_busy => .EBUSY
  | .directory_not_empty => .ENOTEMPTY
  | .executable_format_error => .ENOEXEC
  | .file_exists => .EEXIST
  | .file_too_large => .EFBIG
  | .filename_too_long => .ENAMETOOLONG
  | .function_not_supported => .ENOSYS
  | .host_unreachable => .EHOSTUNREACH
  | .identifier_removed => .EIDRM
  | .illegal_byte_sequence => .EILSEQ
  | .inappropriate_io_control_operation => .ENOTTY
  | .interrupted => .EINTR
  | .invalid_argument => .EINVAL
  | .invalid_seek => .ESPIPE
  | .io_error => .EIO
  | .is_a_directory => .EISDIR
  | .message_size => .EMSGSIZE
  | .network_down => .ENETDOWN
  | .network_reset => .ENETRESET
  | .network_unreachable => .ENETUNREACH
  | .no_buffer_space => .ENOBUFS
  | .no_child_process => .ECHILD
  | .no_link => .ENOLINK
  | .no_lock_available => .ENOLCK
  | .no_message => .ENOMSG
  | .no_protocol_option => .ENOPROTOOPT
  | .no_space_on_device => .ENOSPC
  | .no_such_device_or_address => .ENXIO
  | .no_such_device => .ENODEV
  | .no_such_file_or_directory => .ENOENT
  | .no_such_process => .ESRCH
  | .not_a_directory => .ENOTDIR
  | .not_a_socket => .ENOTSOCK
  | .not_connected => .ENOTCONN
  | .not_enough_memory => .ENOMEM
  | .not_supported => .ENOTSUP
  | .operation_canceled => .ECANCELED
  | .operation_in_progress => .EINPROGRESS
  | .operation_not_permitted => .EPERM
  | .operation_not_supported => .EOPNOTSUPP
  | .operation_would_block => .EWOULDBLOCK
  | .owner_dead => .EOWNERDEAD
  | .permission_denied => .EACCES
  | .protocol_error => .EPROTO
  | .protocol_not_supported => .EPROTONOSUPPORT
  | .read_only_file_system => .EROFS
  | .resource_deadlock_would_occur => .EDEADLK
  | .resource_unavailable_try_again => .EAGAIN
  | .result_out_of_range => .ERANGE
  | .state_not_recoverable => .ENOTRECOVERABLE
  | .text_file_busy => .ETXTBSY
  | .timed_out => .ETIMEDOUT
  | .too_many_files_open_in_system => .ENFILE
  | .too_many_files_open => .EMFILE
  | .too_many_links => .EMLINK
  | .too_many_symbolic_link_levels => .ELOOP
  | .value_too_large => .EOVERFLOW
  | .wrong_protocol_type => .EPROTOTYPE

/-- The enumerator shown next to each `<cerrno>` macro in
[system.error.syn]. -/
def ErrnoMacro.errc : ErrnoMacro → Errc
  | .EAFNOSUPPORT => .address_family_not_supported
  | .EADDRINUSE => .address_in_use
  | .EADDRNOTAVAIL => .address_not_available
  | .EISCONN => .already_connected
  | .E2BIG => .argument_list_too_long
  | .EDOM => .argument_out_of_domain
  | .EFAULT => .bad_address
  | .EBADF => .bad_file_descriptor
  | .EBADMSG => .bad_message
  | .EPIPE => .broken_pipe
  | .ECONNABORTED => .connection_aborted
  | .EALREADY => .connection_already_in_progress
  | .ECONNREFUSED => .connection_refused
  | .ECONNRESET => .connection_reset
  | .EXDEV => .cross_device_link
  | .EDESTADDRREQ => .destination_address_required
  | .EBUSY => .device_or_resource_busy
  | .ENOTEMPTY => .directory_not_empty
  | .ENOEXEC => .executable_format_error
  | .EEXIST => .file_exists
  | .EFBIG => .file_too_large
  | .ENAMETOOLONG => .filename_too_long
  | .ENOSYS => .function_not_supported
  | .EHOSTUNREACH => .host_unreachable
  | .EIDRM => .identifier_removed
  | .EILSEQ => .illegal_byte_sequence
  | .ENOTTY => .inappropriate_io_control_operation
  | .EINTR => .interrupted
  | .EINVAL => .invalid_argument
  | .ESPIPE => .invalid_seek
  | .EIO => .io_error
  | .EISDIR => .is_a_directory
  | .EMSGSIZE => .message_size
  | .ENETDOWN => .network_down
  | .ENETRESET => .network_reset
  | .ENETUNREACH => .network_unreachable
  | .ENOBUFS => .no_buffer_space
  | .ECHILD => .no_child_process
  | .ENOLINK => .no_link
  | .ENOLCK => .no_lock_available
  | .ENOMSG => .no_message
  | .ENOPROTOOPT => .no_protocol_option
  | .ENOSPC => .no_space_on_device
  | .ENXIO => .no_such_device_or_address
  | .ENODEV => .no_such_device
  | .ENOENT => .no_such_file_or_directory
  | .ESRCH => .no_such_process
  | .ENOTDIR => .not_a_directory
  | .ENOTSOCK => .not_a_socket
  | .ENOTCONN => .not_connected
  | .ENOMEM => .not_enough_memory
  | .ENOTSUP => .not_supported
  | .ECANCELED => .operation_canceled
  | .EINPROGRESS => .operation_in_progress
  | .EPERM => .operation_not_permitted
  | .EOPNOTSUPP => .operation_not_supported
  | .EWOULDBLOCK => .operation_would_block
  | .EOWNERDEAD => .owner_dead
  | .EACCES => .permission_denied
  | .EPROTO => .protocol_error
  | .EPROTONOSUPPORT => .protocol_not_supported
  | .EROFS => .read_only_file_system
  | .EDEADLK => .resource_deadlock_would_occur
  | .EAGAIN => .resource_unavailable_try_again
  | .ERANGE => .result_out_of_range
  | .ENOTRECOVERABLE => .state_not_recoverable
  | .ETXTBSY => .text_file_busy
  | .ETIMEDOUT => .timed_out
  | .ENFILE => .too_many_files_open_in_system
  | .EMFILE => .too_many_files_open
  | .EMLINK => .too_many_links
  | .ELOOP => .too_many_symbolic_link_levels
  | .EOVERFLOW => .value_too_large
  | .EPROTOTYPE => .wrong_protocol_type

/-- [system.error.syn]: the synopsis pairs enumerators and macros
one-to-one. -/
theorem Errc.errc_macro (e : Errc) : e.macro.errc = e := by cases e <;> rfl

/-- [system.error.syn]: the synopsis pairs enumerators and macros
one-to-one. -/
theorem ErrnoMacro.macro_errc (m : ErrnoMacro) : m.errc.macro = m := by cases m <;> rfl

/-- Distinct enumerators are shown with distinct macros. -/
theorem Errc.macro_injective {a b : Errc} (h : a.macro = b.macro) : a = b := by
  rw [← a.errc_macro, ← b.errc_macro, h]

/-- Every `<cerrno>` error-number macro is the value of some enumerator. -/
theorem Errc.macro_surjective (m : ErrnoMacro) : ∃ e : Errc, e.macro = m :=
  ⟨m.errc, m.macro_errc⟩

/-- [system.error.syn]/1: the value of each `enum errc` enumerator is the
same as the value of the `<cerrno>` macro shown in the synopsis;
this is `static_cast<int>(e)`. -/
def Errc.toInt (P : PosixErrno) (e : Errc) : Int := P.value e.macro

/-- [system.error.syn]/1: two enumerators have the same value exactly when
their macros have (e.g. POSIX allows `EAGAIN == EWOULDBLOCK` and
`ENOTSUP == EOPNOTSUPP`). -/
theorem Errc.toInt_eq_iff (P : PosixErrno) (a b : Errc) :
    a.toInt P = b.toInt P ↔ P.value a.macro = P.value b.macro := Iff.rfl

example (P : PosixErrno) : Errc.toInt P .no_such_file_or_directory = P.value .ENOENT := rfl
example (P : PosixErrno) : Errc.toInt P .argument_list_too_long = P.value .E2BIG := rfl
example : ErrnoMacro.errc .EWOULDBLOCK = .operation_would_block := rfl

/-- [system.error.syn]/1: whether or not the `<system_error>` implementation
exposes the `<cerrno>` macros is unspecified. -/
structure SystemErrorHeaderImpl where
  /-- Whether including `<system_error>` also defines the `<cerrno>`
  macros. -/
  exposesCerrnoMacros : Bool

/-- [system.error.syn]/1: the macro names made available by including
`<system_error>` alone. -/
def SystemErrorHeaderImpl.exposedMacros (I : SystemErrorHeaderImpl) : List ErrnoMacro :=
  if I.exposesCerrnoMacros then ErrnoMacro.all else []

end CppStd.Diagnostics.Part01
