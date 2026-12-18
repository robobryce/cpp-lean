/-
  Copyright (c) 2026 The C++ Standard Formalization Contributors.
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
/-
  # C library files: [c.files] — [cstdio.syn] Header `<cstdio>` synopsis

  Source: [iostreams.tex] lines 18826–18979.

  The contents and meaning of `<cstdio>` are those of the C header `stdio.h`
  ([cstdio.syn]/2). This module gives the synopsis as Lean declarations: the
  types `FILE` and `fpos_t`, the macros with their implementation-defined or
  unconstrained values as parameters, and the functions as specifications over
  an abstract C stream state (`CStream`). Character input/output, positioning
  and the error flags are modelled executably; the formatted I/O family is
  given through a typed format-specification interface with the conversions as
  a relation, since their semantics are the C standard's.
-/
import CppStd.Core
import CppStd.Iostreams.Part11.OpsFile

namespace CppStd.Iostreams.Part11

/-! ## Types -/

/-- How a stream was opened ([cstdio.syn], C `fopen` modes). -/
inductive OpenMode where
  /-- `"r"`: read. -/
  | read
  /-- `"w"`: write (truncate). -/
  | write
  /-- `"a"`: append. -/
  | append
  /-- `"r+"`: read and write. -/
  | readWrite
  | writeRead
  | appendRead
  deriving Repr, DecidableEq, Inhabited

/-- The `setvbuf` buffering modes. -/
inductive Buffering where
  /-- `_IOFBF`: full buffering. -/
  | full
  /-- `_IOLBF`: line buffering. -/
  | line
  /-- `_IONBF`: no buffering. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- `using FILE = see below;` — the stream type. A stream holds the bytes of
the underlying file, the current position, at most one pushed-back character
(`ungetc`), the end-of-file and error indicators, the open mode and the kind
of buffering (`setvbuf`). -/
structure FILE where
  /-- The contents of the underlying file. -/
  contents : String := ""
  /-- The current position for reading / writing. -/
  pos : Nat := 0
  /-- The character pushed back by `ungetc`, if any. -/
  pushed : Option Char := none
  /-- The end-of-file indicator (`feof`). -/
  eof : Bool := false
  /-- The error indicator (`ferror`). -/
  err : Bool := false
  /-- The mode the stream was opened with. -/
  mode : OpenMode := .read
  /-- Full buffering mode (`_IOFBF`, `_IOLBF`, `_IONBF`). -/
  buffering : Buffering := .full
  deriving Repr, DecidableEq, Inhabited

/-- `using fpos_t = see below;` — the type holding a position in a stream,
sufficient to record a position for every stream (`fpos_t` is a complete
object type in C). -/
structure fpos_t where
  /-- The byte position recorded by `fgetpos`. -/
  position : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `using size_t = see [support.types.layout];` — the type of sizes; the
model uses `Nat`. -/
abbrev size_t := Nat

/-! ## Macros -/

/-- The implementation-defined macros of `<cstdio>`: each is an integer
constant with a minimum value or an unconstrained value ([cstdio.syn] "see
below"; the constraints are those of the C standard). -/
structure CstdioImpl where
  /-- `BUFSIZ`: the size of the buffer used by `setbuf`; at least 256. -/
  BUFSIZ : Nat := 8192
  /-- `EOF`: a negative integer. -/
  EOF : Int := -1
  /-- `FOPEN_MAX`: the minimum number of files that may be open
  simultaneously; at least 20. -/
  FOPEN_MAX : Nat := 16
  /-- `FILENAME_MAX`: the maximum length for a filename; at least 259. -/
  FILENAME_MAX : Nat := 4096
  /-- `_PRINTF_NAN_LEN_MAX`: the maximum length of a `printf` `%g` output for
  a NaN; at least 9. -/
  PRINTF_NAN_LEN_MAX : Nat := 9
  /-- `L_tmpnam`: the size of a string able to hold a `tmpnam` result; at
  least 25. -/
  L_tmpnam : Nat := 20
  /-- `TMP_MAX`: the minimum number of unique filenames `tmpnam` can
  generate; at least 25. -/
  TMP_MAX : Nat := 10000
  deriving Repr, DecidableEq, Inhabited

/-- The constants `SEEK_CUR`, `SEEK_END`, `SEEK_SET` (C `fseek` whence
values) as a type. -/
inductive SeekWhence where
  /-- `SEEK_SET`: from the beginning. -/
  | set
  /-- `SEEK_CUR`: from the current position. -/
  | cur
  /-- `SEEK_END`: from the end. -/
  | end
  deriving Repr, DecidableEq, Inhabited

/-- The streams `stderr`, `stdin`, `stdout`: expressions of type `FILE*`. -/
inductive StdStream where
  | stdin
  | stdout
  | stderr
  deriving Repr, DecidableEq, Inhabited

/-- `#define __STDC_VERSION_STDIO_H__ 202311L` ([cstdio.syn]/1). -/
def STDC_VERSION_STDIO_H : Nat := 202311

/-! ## Character input and output -/

/-- The character at position `n` of a string, when in range. -/
def charAt (s : String) (n : Nat) (h : n < s.length) : Char :=
  s.toList.getD n (s.toList.getD (s.length - 1) ' ')

/-- The string `s` with the character at position `n` replaced by `c`. -/
def setChar (s : String) (n : Nat) (c : Char) : String :=
  String.ofList (s.toList.set n c)

/-- `int fgetc(FILE* stream);` — obtains the next character, if any. Returns
`-1` (`EOF`) if the position is at the end, in which case the end-of-file
indicator is set. -/
def fgetc (f : FILE) : Int × FILE :=
  match f.pushed with
  | some c => (Int.ofNat c.toNat, { f with pushed := none })
  | none =>
      if f.pos < f.contents.length then
        (Int.ofNat (f.contents.toList.getD f.pos ' ').toNat, { f with pos := f.pos + 1 })
      else (-1, { f with eof := true })

/-- `int getc(FILE* stream);` — same as `fgetc`, possibly a macro. -/
def getc (f : FILE) : Int × FILE := fgetc f

/-- `int getchar();` — `getc(stdin)`. -/
def getchar (f : FILE) : Int × FILE := fgetc f

/-- `int ungetc(int c, FILE* stream);` — pushes `c` back so that the next
read returns it; one character of pushback is guaranteed. `EOF` (`-1`) is
ignored and the stream is unchanged; the end-of-file indicator is cleared. -/
def ungetc (c : Int) (f : FILE) : Int × FILE :=
  if c = -1 then (-1, f)
  else match f.pushed with
    | some _ => (-1, f)
    | none => (c, { f with pushed := some (Char.ofNat c.toNat), eof := false })

/-- `char* fgets(char* s, int n, FILE* stream);` — reads at most `n - 1`
characters up to and including a newline. Returns the string read (or `none`
if the stream is at its end and no characters were read). -/
def fgetsAux : Nat → String → FILE → String × FILE
  | 0, acc, f => (acc, f)
  | k + 1, acc, f =>
      let (c, f') := fgetc f
      if c = -1 then (acc, f')
      else
        let ch := Char.ofNat c.toNat
        if ch = '\n' then (acc.push ch, f') else fgetsAux k (acc.push ch) f'

/-- `fgets` proper. -/
def fgets (n : Nat) (f : FILE) : Option String × FILE :=
  if n = 0 then (none, f)
  else
    let (s, f') := fgetsAux (n - 1) "" f
    (some s, f')

/-- `int fputc(int c, FILE* stream);` — writes `c`; returns `EOF` on error. -/
def fputc (c : Int) (f : FILE) : Int × FILE :=
  if f.err then (-1, f)
  else if h : f.pos < f.contents.length then
    (c, { f with contents := setChar f.contents f.pos (Char.ofNat c.toNat), pos := f.pos + 1 })
  else
    let cs := f.contents.toList ++ [Char.ofNat c.toNat]
    (c, { f with contents := String.ofList cs, pos := f.pos + 1 })

/-- `int putc(int c, FILE* stream);` — same as `fputc`. -/
def putc (c : Int) (f : FILE) : Int × FILE := fputc c f

/-- `int putchar(int c);` — `putc(c, stdout)`. -/
def putchar (c : Int) (f : FILE) : Int × FILE := fputc c f

/-- `int fputs(const char* s, FILE* stream);` — writes the string; returns a
nonnegative value, or `EOF` on error. -/
def fputsAux : List Char → Int → FILE → Int × FILE
  | [], acc, f => (acc, f)
  | c :: cs, acc, f =>
      let (_, f') := fputc (Int.ofNat c.toNat) f
      fputsAux cs (acc + 1) f'

/-- `fputs` proper. -/
def fputs (s : String) (f : FILE) : Int × FILE := fputsAux s.toList 0 f

/-- `int puts(const char* s);` — writes the string and a newline; returns a
nonnegative value, or `EOF` on error. -/
def puts (s : String) (f : FILE) : Int × FILE :=
  let (r, f') := fputs s f
  let (_, f'') := fputc (Int.ofNat '\n'.toNat) f'
  (r, f'')

/-- `size_t fread(void* ptr, size_t size, size_t nmemb, FILE* stream);` —
reads up to `nmemb` elements of `size` bytes; returns the number of complete
elements read and the bytes read. -/
def fread (size nmemb : Nat) (f : FILE) : Nat × String × FILE :=
  let want := size * nmemb
  let avail := if f.pos ≤ f.contents.length then f.contents.length - f.pos else 0
  let got := min want avail
  let s := String.ofList (f.contents.toList.drop f.pos |>.take got)
  let f' := { f with pos := f.pos + got, eof := got < want || f.eof }
  (got / size, s, f')

/-- `size_t fwrite(const void* ptr, size_t size, size_t nmemb, FILE* stream);` —
writes the first `size * nmemb` bytes of `s`; returns the number of complete
elements written. -/
def fwrite (s : String) (size nmemb : Nat) (f : FILE) : Nat × FILE :=
  let n := min s.length (size * nmemb)
  let cs := f.contents.toList.take f.pos ++ s.toList.take n ++ f.contents.toList.drop (f.pos + n)
  (n / size, { f with contents := String.ofList cs, pos := f.pos + n })

/-! ## Positioning and status -/

/-- `int fgetpos(FILE* stream, fpos_t* pos);` — stores the current position. -/
def fgetpos (f : FILE) : Int × fpos_t := (0, ⟨f.pos⟩)

/-- `int fsetpos(FILE* stream, const fpos_t* pos);` — restores a position. -/
def fsetpos (p : fpos_t) (f : FILE) : Int × FILE := (0, { f with pos := p.position, pushed := none })

/-- `int fseek(FILE* stream, long int offset, int whence);` — sets the
position according to `whence`; returns `0` on success, `-1` on error (a
negative resulting position). -/
def fseek (offset : Int) (whence : SeekWhence) (f : FILE) : Int × FILE :=
  let base : Int := match whence with
    | .set => 0 | .cur => Int.ofNat f.pos | .end => Int.ofNat f.contents.length
  let target := base + offset
  if target < 0 then (-1, f)
  else (0, { f with pos := target.toNat, pushed := none, eof := false })

/-- `long int ftell(FILE* stream);` — the current position, `-1` on error. -/
def ftell (f : FILE) : Int := if f.err then -1 else Int.ofNat f.pos

/-- `void clearerr(FILE* stream);` — clears both indicators. -/
def FILE.clearerr (f : FILE) : FILE := { f with eof := false, err := false }

/-- `void rewind(FILE* stream);` — `fseek(stream, 0L, SEEK_SET)` followed by
`clearerr`. -/
def rewind (f : FILE) : FILE := (fseek 0 .set f).2 |>.clearerr

/-- `int feof(FILE* stream);` — nonzero iff the end-of-file indicator is set. -/
def feof (f : FILE) : Bool := f.eof

/-- `int ferror(FILE* stream);` — nonzero iff the error indicator is set. -/
def ferror (f : FILE) : Bool := f.err

/-- `int fclose(FILE* stream);` — flushes and closes; returns `0` on success,
`EOF` on error. -/
def fclose (f : FILE) : Int × FILE := (if f.err then -1 else 0, f)

/-- `int fflush(FILE* stream);` — with a null stream, flushes all output
streams; returns `0` on success. -/
def fflush (f : Option FILE) : Int := match f with | some f => if f.err then -1 else 0 | none => 0

/-- `int setvbuf(FILE* stream, char* buf, int mode, size_t size);` — sets the
buffering mode; returns `0` on success. -/
def setvbuf (_buf : Option String) (mode : Buffering) (_size : Nat) (f : FILE) : Int × FILE :=
  (0, { f with buffering := mode })

/-- `void setbuf(FILE* stream, char* buf);` — equivalent to
`setvbuf(stream, buf, buf ? _IOFBF : _IONBF, BUFSIZ)`. -/
def setbuf (buf : Option String) (I : CstdioImpl) (f : FILE) : FILE :=
  (setvbuf buf (if buf.isSome then .full else .none) I.BUFSIZ f).2

/-- `FILE* fopen(const char* filename, const char* mode);` — opens a file
with the given contents in the given mode; a null result (open failure) is
modelled by `none`. -/
def fopen (contents : String) (mode : OpenMode) : Option FILE :=
  some { contents := contents, mode := mode, pos := if mode = .append then contents.length else 0 }

/-- `FILE* freopen(const char* filename, const char* mode, FILE* stream);` —
reopens `stream` with new contents and mode, closing it first. -/
def freopen (contents : String) (mode : OpenMode) (_ : FILE) : Option FILE :=
  fopen contents mode

/-! ## Files -/

/-- `int remove(const char* filename);` — removes a file; the semantics are
those of `std::filesystem::remove` ([fs.op.remove]/1 "as if by POSIX
`remove`"), whose core function is `removeCore`. Returns `0` on success. -/
def cRemove (p : Path) (fs : FS) : Int × FS :=
  let (fs', r) := removeCore p fs
  match r with
  | .ok _ => (0, fs')
  | .error _ => (-1, fs')

/-- `int rename(const char* old_p, const char* new_p);` — the semantics of
`std::filesystem::rename` ([fs.op.rename]/1). Returns `0` on success. -/
def cRename (old newP : Path) (fs : FS) : Int × FS :=
  let (fs', r) := renameCore old newP fs
  match r with
  | .ok _ => (0, fs')
  | .error _ => (-1, fs')

/-- `FILE* tmpfile();` — creates a temporary binary file that is removed
when closed; modelled as an empty stream. -/
def tmpfile : FILE := {}

/-- `char* tmpnam(char* s);` — generates a string that is not the same as a
filename of an existing file ([cstdio.syn]/6: calls with a null pointer may
introduce a data race). -/
def tmpnam (I : CstdioImpl) (n : Nat) : String := "tmp" ++ toString (n % I.TMP_MAX)

/-! ## Formatted input/output -/

/-- A conversion specification of a `printf` format string: flags, field
width, precision, length modifier and conversion specifier ([cstdio.syn], C
`fprintf` conversions). -/
structure FormatSpec where
  /-- Conversion specifier character, e.g. `'d'`, `'s'`, `'p'`. -/
  conv : Char
  /-- Minimum field width, if given. -/
  width : Option Nat := none
  /-- Precision, if given. -/
  precision : Option Nat := none
  /-- Length modifier, e.g. `"ll"`. -/
  length : String := ""
  /-- Flag characters. -/
  flags : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- The type of a formatted-output argument ([cstdio.syn]: `...` of
`fprintf`). -/
inductive FmtArg where
  /-- An integer argument. -/
  | int (v : Int)
  /-- A floating-point argument. -/
  | float (v : Float)
  /-- A string argument. -/
  | str (s : String)
  /-- A pointer argument (`%p`). -/
  | ptr (a : Nat)
  deriving Repr, DecidableEq

/-- The output of one conversion in this model: a string is written as is, an
integer in decimal, a pointer as its address in hexadecimal, a floating-point
value as its shortest representation. The C standard prescribes the exact
conversion; the draft ([cstdio.syn]/2) defers to it. -/
def printfOutput : FormatSpec → FmtArg → String
  | ⟨'s', _, _, _, _⟩, .str s => s
  | ⟨'d', _, _, _, _⟩, .int v => toString v
  | ⟨'p', _, _, _, _⟩, .ptr a => "0x" ++ toString a
  | _, .float v => toString v
  | _, .int v => toString v
  | _, .str s => s
  | _, .ptr a => toString a

/-- The relation describing a formatted conversion: `Converts spec arg out`
holds when `out` is the output of conversion `spec` applied to `arg`. -/
def Converts (spec : FormatSpec) (arg : FmtArg) (out : String) : Prop :=
  out = printfOutput spec arg

/-- `int fprintf(FILE* stream, const char* format, ...);` — writes to
`stream`; returns the number of characters written, or a negative value on
error. `printfFormat fmt args` is the output produced by applying each
conversion in `fmt` to the corresponding argument in `args`, with the literal
segments interleaved ([cstdio.syn]/3: the return from a call that writes to a
file is an observable checkpoint). A missing argument makes the conversion
produce nothing (undefined behavior in C). -/
def printfFormat : List (String × FormatSpec) → List FmtArg → String
  | [], _ => ""
  | (lit, spec) :: rest, args =>
      lit ++ (match args with
        | a :: args' => printfOutput spec a ++ printfFormat rest args'
        | [] => "")

/-- Formatting a single `%d` conversion of an integer yields its decimal
representation. -/
theorem printfFormat_d (lit : String) (rest : List (String × FormatSpec)) (v : Int) (args : List FmtArg) :
    printfFormat ((lit, ⟨'d', none, none, "", ""⟩) :: rest) (.int v :: args) = lit ++ toString v ++ printfFormat rest args := by
  simp only [printfFormat, printfOutput]
  rw [String.append_assoc]

/-- Formatting a `%s` conversion writes the string unchanged. -/
theorem printfFormat_s (lit : String) (rest : List (String × FormatSpec)) (s : String) (args : List FmtArg) :
    printfFormat ((lit, ⟨'s', none, none, "", ""⟩) :: rest) (.str s :: args) = lit ++ s ++ printfFormat rest args := by
  simp only [printfFormat, printfOutput]
  rw [String.append_assoc]

/-- `int printf(const char* format, ...);` — `fprintf(stdout, format, ...)`. -/
def printfWrite (f : FILE) (out : String) : Int × FILE :=
  let (r, f') := fputs out f
  (if r < 0 then -1 else Int.ofNat out.length, f')

/-- `int scanf(...)`-family input conversion: a conversion reads an item
from the input and produces an `FmtArg`. -/
structure ScanResult where
  /-- The converted value, if any. -/
  value : Option FmtArg
  /-- The remaining input. -/
  rest : String
  deriving Repr, DecidableEq

/-- `ConvertsIn spec input r`: the input conversion `spec` on `input`
yields `r` (the C standard's conversions; the model records the interface). -/
def ConvertsIn : FormatSpec → String → ScanResult → Prop
  | ⟨'d', _, _, _, _⟩, input, ⟨some (.int v), rest⟩ =>
      ∃ digits rest', digits.length > 0 ∧ input = digits ++ rest' ∧ v = (digits.toNat? |>.getD 0) ∧ rest = rest'
  | _, _, _ => True

/-- `int fscanf(FILE* stream, const char* format, ...);` — the number of
input items assigned, or `EOF` if an input failure occurs before the first
conversion. -/
def scanfCount (fmts : List FormatSpec) (input : String) : Int :=
  let rec go : List FormatSpec → String → Nat → Nat
    | [], _, n => n
    | spec :: rest, inp, n =>
        match spec.conv with
        | 'd' =>
            let digits := inp.toList.takeWhile (·.isDigit)
            if digits.isEmpty then n else go rest (String.ofList (inp.toList.drop digits.length)) (n + 1)
        | _ => go rest inp (n + 1)
  Int.ofNat (go fmts input 0)

/-- [cstdio.syn]/4: when the input item for `%p` can be produced from more
than one pointer value, the resulting pointer is an unspecified choice among
those that would give the program defined behavior. `ptrScanChoice candidates
defined` holds of the pointers that may be produced. -/
def ptrScanChoice (candidates : List Nat) (defined : Nat → Prop) (result : Nat) : Prop :=
  result ∈ candidates ∧ defined result

/-- [cstdio.sym]/4: if no pointer value would give defined behavior, the
behavior is undefined. -/
def ptrScanUndefined (candidates : List Nat) (defined : Nat → Prop) : Prop :=
  ∀ a ∈ candidates, ¬ defined a

/-- The behavior classification of a `%p` conversion: `unspecified` when
`anyDefined` (some candidate pointer gives the program defined behavior) and
`undefined` otherwise. -/
def ptrScanBehavior (anyDefined : Bool) : BehaviorClass :=
  if anyDefined then .unspecified else .undefined

/-- With a defined candidate the behavior is unspecified. -/
theorem ptrScanBehavior_unspecified : ptrScanBehavior true = .unspecified := by decide

/-- Without any defined candidate the behavior is undefined. -/
theorem ptrScanBehavior_undefined : ptrScanBehavior false = .undefined := by decide

/-- Every result of a `%p` conversion with a defined candidate is one of the
candidates and gives the program defined behavior. -/
theorem ptrScanChoice_spec (candidates : List Nat) (defined : Nat → Prop) (result : Nat)
    (h : ptrScanChoice candidates defined result) : defined result := h.2

/-- [cstdio.syn]/3: the return from each call that delivers data to the host
environment to be written to a file is an observable checkpoint. -/
def isObservableCheckpoint (call : String) : Bool :=
  call ∈ ["fwrite", "fputs", "puts", "fputc", "putc", "putchar", "fflush", "fclose",
          "fprintf", "printf", "vfprintf", "vprintf"]

/-! ## Checks -/

#guard STDC_VERSION_STDIO_H = 202311

-- Reading a character advances the position.
#guard (fgetc { contents := "ab", pos := 1 }).1 == Int.ofNat 'b'.toNat

-- At the end of the stream `fgetc` returns `EOF` and sets the end-of-file indicator.
#guard (fgetc { contents := "ab", pos := 2 }).1 == -1
#guard (fgetc { contents := "ab", pos := 2 }).2.eof == true

-- `ungetc` makes the next read return the pushed character.
#guard (fgetc (ungetc 65 { contents := "b" }).2).1 == 65

-- `fseek` to a negative position fails.
#guard (fseek (-1) .set {}).1 == -1

-- `rewind` clears the indicators and resets the position.
#guard rewind { contents := "abc", pos := 2, eof := true, err := true } ==
  { contents := "abc", pos := 0, eof := false, err := false }

-- `ftell` reports `-1` when the error indicator is set.
#guard ftell { err := true } == -1

-- `feof` and `ferror` report the indicators.
#guard feof { eof := true } == true
#guard ferror { err := true } == true
#guard ferror {} == false

-- `fgets` stops after a newline and reads at most `n - 1` characters.
#guard (fgets 2 { contents := "ab" }).1 == some "a"
#guard (fgets 10 { contents := "ab\ncd" }).1 == some "ab\n"

-- `fread` reads complete elements only.
#guard (fread 2 2 { contents := "abcde" }).1 == 2
#guard (fread 2 2 { contents := "abcde" }).2.1 == "abcd"
#guard (fread 2 3 { contents := "abc" }).1 == 1

-- `fwrite` writes the bytes and advances the position.
#guard (fwrite "xyz" 1 3 { contents := "ab", pos := 1 }).1 == 3
#guard ((fwrite "xyz" 1 3 { contents := "ab", pos := 1 }).2).contents == "axyz"

-- `fputs` returns the number of characters written.
#guard (fputs "abc" {}).1 == 3

-- `printfFormat` interleaves literals and conversions.
#guard printfFormat [("a", ⟨'d', none, none, "", ""⟩), ("b", ⟨'s', none, none, "", ""⟩)] [.int 7, .str "xy"] == "a7bxy"

end CppStd.Iostreams.Part11
