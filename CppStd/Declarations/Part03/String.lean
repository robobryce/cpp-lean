import CppStd.Declarations.Part03.Narrow

/-!
# Initialization from a string literal ([dcl.init.string])

`char msg[] = "asdf";`: an array of a character type initialized from a
string literal gets successive elements from the characters of the literal,
the trailing `'\0'`, and zero-initialized elements for the rest.
-/

namespace CppStd.Declarations.Part03

/-- [dcl.init.string]/1: an array of `char`, `char8_t`, `char16_t`,
`char32_t` or `wchar_t` may be initialized by a (possibly parenthesized)
string literal; `char`/`unsigned char` arrays also accept UTF-8 literals. -/
def StringLiteral.acceptedBy (s : StringLiteral) (T : InitType) : Bool := simpleConversions.stringOk s.kind T

/-- `char`, `char8_t`, `char16_t`, `char32_t` or `wchar_t`. -/
def Fundamental.isCharType : Fundamental → Bool
  | .char => true
  | .char8T => true
  | .char16T => true
  | .char32T => true
  | .wcharT => true
  | _ => false

/-- An array of character type ([dcl.init.string]). -/
def CppType.isCharType : CppType → Bool
  | .fundamental f => Fundamental.isCharType f
  | _ => false

/-- The character type of an array of character type (`char` otherwise). -/
def charFundamental (e : InitType) : Fundamental :=
  match e.toQualType.ty with
  | .fundamental f => f
  | _ => .char

/-- Whether `T` is an array of a narrow or wide character type. -/
def InitType.isCharacterArray (T : InitType) : Bool :=
  match T with
  | .array e _ => CppType.isCharType e.toQualType.ty
  | _ => false

/-- [conv.integral]: conversion of the code value `v` to a character type
with the implementation's width and signedness: the value is reduced modulo
`2^width`, in the range of the type. -/
def toCharValue (I : Implementation) (f : Fundamental) (v : Int) : Int :=
  let w := I.width f
  let m := 2 ^ w
  let u := (v % m + m) % m
  if I.isSigned f && u >= 2 ^ (w - 1) then u - m else u

/-- [dcl.init.string]/2–3: the result of initializing an array of type `T`
with the string literal `s`. `none` if the program is ill-formed: the array's
element type is not the literal's character type, or the bound of the array is
known and smaller than the number of characters plus the trailing `'\0'`. -/
def stringInit (I : Implementation) (T : InitType) (s : StringLiteral) : Option (Nat × List Int) :=
  match T with
  | .array e bound =>
      if !(stringInitCompatible s.kind e) then none
      else
        let f := charFundamental e
        let chars := s.chars.map fun c => toCharValue I f (c.toNat : Int)
        let n := s.chars.length + 1
        match bound with
        | some b => if b < n then none else some (b, chars ++ [0] ++ List.replicate (b - n) 0)
        | none => some (n, chars ++ [0])
  | _ => none
where
  /-- The element type is the literal's character type, or `char` /
  `unsigned char` for a UTF-8 literal ([dcl.init.string]/1). -/
  stringInitCompatible (k : StringLiteralKind) (e : InitType) : Bool :=
    e.toQualType.removeCV == k.charType.removeCV ||
      (k == .utf8 && (e.toQualType.removeCV == charT.removeCV || e.toQualType.removeCV == ucharT.removeCV))

/-- [dcl.init.string]/2: the bound an array of unknown bound gets from a
string literal. -/
def stringInitBound (s : StringLiteral) : Nat := s.chars.length + 1

/-- [dcl.init.string]/3: the value of element `i` after initialization from
`s` in an array of `b` elements: the `i`th character, `'\0'` at `i = n`, and
`'\0'` (zero-initialized) afterwards, each converted to the element type. -/
def stringInitElement (I : Implementation) (f : Fundamental) (b : Nat) (s : StringLiteral) (i : Nat) : Option Int :=
  if i >= b then none
  else if i < s.chars.length then some (toCharValue I f (s.chars[i]!.toNat))
  else some 0

/-! ## Checks on the example of [dcl.init.string] -/

namespace StringInitExamples

open CppStd.Declarations.Part03

/-- `char msg[] = "asdf";` -/
def msg : StringLiteral := ⟨.ordinary, "asdf".toList⟩
/-- `L"asdf"` -/
def wmsg : StringLiteral := ⟨.wide, "asdf".toList⟩
/-- `u8"asdf"` -/
def u8msg : StringLiteral := ⟨.utf8, "asdf".toList⟩
/-- `"\u51AC\U0001F34C"` (two code units). -/
def u16msg : StringLiteral := ⟨.utf16, "❄🍌".toList⟩

/-- `char[25]` and `char[4]`. -/
def char25 : InitType := .array (.scalar charT) (some 25)
def char4 : InitType := .array (.scalar charT) (some 4)
def wcharArr : InitType := .array (.scalar (.unqual (.fundamental .wcharT))) none

-- `sizeof(msg)` is `5`.
#guard msg.ty.ty == CppType.array charT (some 5)
#guard msg.ty.cv == CV.c
#guard msg.acceptedBy (.array (.scalar charT) none)
#guard msg.acceptedBy char25 == true
-- `char msg[25] = "asdf"`: the first 5 elements are set, the rest zero-initialized.
#guard (stringInit implTypical char25 msg).map (·.1) == some 25
#guard (stringInit implTypical char25 msg).map (·.2.take 6) == some [97, 115, 100, 102, 0, 0]
#guard (stringInit implTypical char25 msg).map (·.2.drop 5) == some (List.replicate 20 0)
-- `char cv[4] = "asdf";` is ill-formed: no room for the trailing `'\0'`.
#guard stringInit implTypical char4 msg == none
-- `char cv[4] = "abc";` is OK.
#guard (stringInit implTypical char4 ⟨.ordinary, "abc".toList⟩).map (·.2) == some [97, 98, 99, 0]
-- An array of unknown bound gets `n + 1` elements.
#guard stringInitBound msg == 5
#guard (stringInit implTypical (.array (.scalar charT) none) msg).map (·.1) == some 5
#guard (stringInit implTypical wcharArr wmsg).map (·.2) == some [97, 115, 100, 102, 0]
-- `L"asdf"` does not initialize a `char` array; `"asdf"` does not initialize a `wchar_t` array.
#guard !(wmsg.acceptedBy (.array (.scalar charT) none))
#guard !(msg.acceptedBy wcharArr)
-- `char`/`unsigned char` arrays accept UTF-8 literals; `char8_t` arrays accept them too.
#guard u8msg.acceptedBy (.array (.scalar charT) none)
#guard u8msg.acceptedBy (.array (.scalar ucharT) none)
#guard u8msg.acceptedBy (.array (.scalar (.unqual (.fundamental .char8T))) none)
#guard !(u8msg.acceptedBy wcharArr)
-- `u"..."` initializes a `char16_t` array; the code units are converted to the
-- element type (`char16_t`, 16 bits).
#guard u16msg.acceptedBy (.array (.scalar (.unqual (.fundamental .char16T))) none)
-- (`'❄'` is U+2744; `'🍌'` is U+1F34C, reduced modulo 2^16 to `0xF34C`).
#guard ((stringInit implTypical (.array (.scalar (.unqual (.fundamental .char16T))) none) u16msg)
    |>.map (·.2)) == some [10052, 62284, 0]
#guard stringInitElement implTypical .char 25 msg 0 == some 97
#guard stringInitElement implTypical .char 25 msg 4 == some 0
#guard stringInitElement implTypical .char 25 msg 24 == some 0
#guard stringInitElement implTypical .char 25 msg 25 == none
-- Integral conversion wraps into the type: a `signed char` of value 200 is `-56`.
#guard toCharValue implTypical .signedChar 200 == -56
#guard toCharValue implTypical .unsignedChar 200 == 200
-- A braced string initializer `char msg[] = {"asdf"}` or `{"asdf", 0}` ... the
-- parenthesized form: a (possibly parenthesized) string literal is accepted
-- ([dcl.init.general]/14, [dcl.init.string]/1).
#guard msg.acceptedBy (.array (.scalar charT) (some 5))

end StringInitExamples
