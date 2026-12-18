import CppStd.Preprocessor.Part01.Directive

/-!
# Conditional inclusion, resource inclusion, predefined macro names, and the
processing of a translation unit's lines

[cpp.cond]: the controlling constant expression is macro-replaced, its
`defined`, `__has_include`, `__has_embed` and `__has_cpp_attribute` operands
are evaluated, the remaining identifiers become `0`, and the expression is
evaluated with `intmax_t`-like arithmetic (modelled by `Int`). [cpp.embed]:
embed parameters and the comma-separated list of integer literals.
[cpp.predefined]: the macro names the implementation defines. A small
translation-phase-4 processor ties everything together.
-/

namespace CppStd.Preprocessor.Part01

/-! ### Integer literals -/

/-- The value of an integer-literal spelling without suffix, or `none` if it
is not one (digit separators allowed). -/
def intLiteralValue (s : String) : Option Int :=
  let digits := s.toList.filter (fun c => c != '\'')
  let digitsValue (cs : List Char) (base : Nat) : Option Nat :=
    cs.foldl (fun acc c => acc.bind (fun n => c.toNat |> fun k =>
      if '0' ≤ c && c ≤ '9' then some (n * base + (k - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (n * base + (k - 'a'.toNat + 10))
      else if 'A' ≤ c && c ≤ 'F' then some (n * base + (k - 'A'.toNat + 10))
      else none)) (some 0)
  match digits with
  | '0' :: 'x' :: rest => (digitsValue rest 16).map Int.ofNat
  | '0' :: 'X' :: rest => (digitsValue rest 16).map Int.ofNat
  | '0' :: 'b' :: rest => (digitsValue rest 2).map Int.ofNat
  | '0' :: 'B' :: rest => (digitsValue rest 2).map Int.ofNat
  | '0' :: rest => (digitsValue rest 8).map Int.ofNat
  | _ => (digitsValue digits 10).map Int.ofNat

/-- The value of a character-literal spelling: the single character, with the
simple escapes. -/
def charLiteralValue (s : String) : Option Int :=
  match splitLiteral '\'' s with
  | some ("", [c], []) => some (Int.ofNat c.toNat)
  | some ("", ['\\', e], []) =>
    match e with
    | 'n' => some 10 | 't' => some 9 | 'r' => some 13 | 'a' => some 7 | 'b' => some 8
    | 'f' => some 12 | 'v' => some 11 | '0' => some 0 | '\\' => some 92 | '\'' => some 39
    | '"' => some 34 | '?' => some 63
    | _ => none
  | _ => none

/-- [cpp.cond]/10: all signed and unsigned integer types act as `intmax_t`
and `uintmax_t`; the arithmetic is that of a 64-bit two's complement
representation, and division and remainder truncate toward zero. -/
def intMaxBits : Nat := 64

/-- The smallest and largest `intmax_t` values. -/
def intMaxMin : Int := -(2 ^ (intMaxBits - 1))
def intMaxMax : Int := 2 ^ (intMaxBits - 1) - 1

/-- [cpp.cond]/10: a pp-number of the form of an integer-literal (with
optional integer-suffix), and whether the suffix makes it unsigned (`u`, `U`,
`z`, `Z`): such literals have type `uintmax_t`, the others `intmax_t`. -/
def ppNumberTyped (s : String) : Option (Int × Bool) :=
  let body := String.ofList (s.toList.takeWhile (fun c => !(c ∈ ['u', 'U', 'l', 'L', 'z', 'Z'])))
  if body.isEmpty then none
  else
    let suffix := String.ofList (s.toList.dropWhile (fun c => !(c ∈ ['u', 'U', 'l', 'L', 'z', 'Z'])))
    if suffix.all (fun c => c ∈ ['u', 'U', 'l', 'L', 'z', 'Z']) then
      let unsigned := suffix.any (fun c => c ∈ ['u', 'U', 'z', 'Z'])
      -- [lex.icon]/2: a decimal, octal or binary literal too large for `intmax_t`
      -- is ill-formed; a hexadecimal literal too large for `intmax_t` has type
      -- `uintmax_t`.
      (intLiteralValue body).bind (fun v =>
        if v ≤ intMaxMax then some (v, unsigned)
        else if unsigned || body.toList.take 2 == ['0', 'x'] || body.toList.take 2 == ['0', 'X'] then
          some (Int.ofNat (v.toNat % 2 ^ intMaxBits), true)
        else none)
    else none

/-- The value of an integer-literal pp-number. -/
def ppNumberValue (s : String) : Option Int := (ppNumberTyped s).map Prod.fst

/-! ### Constant expressions -/

/-- A preprocessing-token constant expression, [expr.const]. Literals are
`uintmax_t` values if `unsigned`, otherwise `intmax_t` values. -/
inductive PExpr where
  /-- An integer or character literal, `true` or `false`. -/
  | lit (v : Int) (unsigned : Bool := false)
  /-- `!`, `~`, `+`, `-`. -/
  | unary (op : String) (e : PExpr)
  /-- A binary operator. -/
  | binary (op : String) (e1 e2 : PExpr)
  /-- `c ? e1 : e2`. -/
  | cond (c e1 e2 : PExpr)
  deriving Repr, DecidableEq, Inhabited

/-- Alternative operator spellings ([lex.digraph]) are operators, not
identifiers. -/
def altOps : List (String × String) :=
  [("and", "&&"), ("or", "||"), ("not", "!"), ("bitand", "&"), ("bitor", "|"), ("xor", "^"),
   ("compl", "~"), ("not_eq", "!=")]

/-- Replace alternative operator spellings by their primary spellings. -/
def expandAltOps (toks : List Tok) : List Tok :=
  toks.map (fun t =>
    match t.tok with
    | .identifier n =>
      (match altOps.lookup n with
      | some o => { t with tok := .operator o }
      | none => t)
    | _ => t)

/-- Binary operator precedence levels, loosest first ([expr.pre]). -/
def binaryLevels : List (List String) :=
  [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", ">", "<=", ">="], ["<<", ">>"],
   ["+", "-", "*"], ["*", "/", "%"]]

/-- The comparison operators, whose result is a (signed) `0` or `1`. -/
def comparisonOps : List String := ["==", "!=", "<", ">", "<=", ">="]

/-- [expr.arith.conv]: whether the result of an expression is unsigned: the
usual arithmetic conversions make a value `uintmax_t` if either operand is. -/
def PExpr.isUnsigned : PExpr → Bool
  | .lit _ u => u
  | .unary "!" _ => false
  | .unary _ e => e.isUnsigned
  | .binary op e1 e2 =>
    if op ∈ comparisonOps || op == "&&" || op == "||" then false
    else if op == "<<" || op == ">>" then e1.isUnsigned
    else e1.isUnsigned || e2.isUnsigned
  | .cond _ e1 e2 => e1.isUnsigned || e2.isUnsigned

/-- The 64-bit two's complement representation of a value. -/
def toU64 (v : Int) : Nat := (v.emod (2 ^ intMaxBits)).toNat

/-- The signed value of a 64-bit two's complement representation. -/
def ofU64 (n : Nat) : Int :=
  let m := n % 2 ^ intMaxBits
  if m < 2 ^ (intMaxBits - 1) then Int.ofNat m else Int.ofNat m - 2 ^ intMaxBits

/-- The signed `intmax_t` value of a value. -/
def toIntMax (v : Int) : Int := ofU64 (toU64 v)

/-- Truncating division and remainder of `intmax_t` values. -/
def sdiv (a b : Int) : Int := Int.ediv (toIntMax a) (toIntMax b)
def srem (a b : Int) : Int := Int.emod (toIntMax a) (toIntMax b)

/-- [expr.const]/4: signed arithmetic that overflows `intmax_t` makes the
program ill-formed; unsigned arithmetic wraps modulo `2^64`. -/
def signedOK (r : Int) : Option Int := if intMaxMin ≤ r && r ≤ intMaxMax then some r else none

/-- The value of a binary operation, `none` if it is undefined (division by
zero, an out-of-range shift count, or signed overflow). `u` tells whether the
operands have type `uintmax_t`. -/
def binaryValue (op : String) (u : Bool) (a b : Int) : Option Int :=
  match op with
  | "||" => some (if a != 0 || b != 0 then 1 else 0)
  | "&&" => some (if a != 0 && b != 0 then 1 else 0)
  | "|" => some (ofU64 ((toU64 a) ||| (toU64 b)))
  | "^" => some (ofU64 ((toU64 a) ^^^ (toU64 b)))
  | "&" => some (ofU64 ((toU64 a) &&& (toU64 b)))
  | "==" => some (if toU64 a = toU64 b then 1 else 0)
  | "!=" => some (if toU64 a ≠ toU64 b then 1 else 0)
  | "<" => some (if u then (if toU64 a < toU64 b then 1 else 0)
                  else (if toIntMax a < toIntMax b then 1 else 0))
  | ">" => some (if u then (if toU64 a > toU64 b then 1 else 0)
                  else (if toIntMax a > toIntMax b then 1 else 0))
  | "<=" => some (if u then (if toU64 a ≤ toU64 b then 1 else 0)
                   else (if toIntMax a ≤ toIntMax b then 1 else 0))
  | ">=" => some (if u then (if toU64 a ≥ toU64 b then 1 else 0)
                   else (if toIntMax a ≥ toIntMax b then 1 else 0))
  | "<<" => if 0 ≤ b && b < intMaxBits then some (ofU64 ((toU64 a) <<< b.toNat)) else none
  | ">>" => if 0 ≤ b && b < intMaxBits then
      if u then some (ofU64 ((toU64 a) >>> b.toNat))
      else some (toIntMax a >>> b.toNat)
    else none
  | "+" => if u then some (ofU64 ((toU64 a + toU64 b) % 2 ^ intMaxBits))
           else signedOK (toIntMax a + toIntMax b)
  | "-" => if u then some (ofU64 ((2 ^ intMaxBits + toU64 a - toU64 b) % 2 ^ intMaxBits))
           else signedOK (toIntMax a - toIntMax b)
  | "*" => if u then some (ofU64 ((toU64 a * toU64 b) % 2 ^ intMaxBits))
           else signedOK (toIntMax a * toIntMax b)
  | "/" => if toU64 b = 0 then none
           else if u then some (ofU64 (toU64 a / toU64 b))
           else if toIntMax b = -1 && toIntMax a = intMaxMin then none else some (sdiv a b)
  | "%" => if toU64 b = 0 then none
           else if u then some (ofU64 (toU64 a % toU64 b))
           else if toIntMax b = -1 && toIntMax a = intMaxMin then some 0 else some (srem a b)
  | _ => none

/-- Evaluate a constant expression; the right operand of `&&`, `||` and the
unevaluated arm of `?:` are not evaluated ([expr.log.or], [expr.cond]). -/
def evalPExpr : PExpr → Option Int
  | .lit v _ => some v
  | .unary op e =>
    match evalPExpr e with
    | some v =>
      match op with
      | "!" => some (if v = 0 then 1 else 0)
      | "~" => some (ofU64 (2 ^ intMaxBits - 1 - toU64 v))
      | "+" => some v
      | "-" => if e.isUnsigned then some (ofU64 (2 ^ intMaxBits - toU64 v))
               else if toIntMax v = intMaxMin then none else some (-toIntMax v)
      | _ => none
    | none => none
  | .binary "||" e1 e2 =>
    match evalPExpr e1 with
    | some 0 => evalPExpr e2 | some _ => some 1 | none => none
  | .binary "&&" e1 e2 =>
    match evalPExpr e1 with
    | some 0 => some 0 | some _ => evalPExpr e2 | none => none
  | .binary op e1 e2 =>
    match evalPExpr e1, evalPExpr e2 with
    | some a, some b =>
      binaryValue op (if op == "<<" || op == ">>" then e1.isUnsigned else e1.isUnsigned || e2.isUnsigned) a b
    | _, _ => none
  | .cond c e1 e2 =>
    match evalPExpr c with
    | some v => if v ≠ 0 then evalPExpr e1 else evalPExpr e2
    | none => none

/-- Parse a constant expression from preprocessing tokens with the given fuel
([expr.const], after [cpp.cond]/10). Each function returns the expression and
the remaining tokens. -/
def parsePrimary (fuel : Nat) (toks : List Tok) : Option (PExpr × List Tok) :=
  match fuel, toks with
  | 0, _ => none
  | fuel' + 1, t :: rest =>
    match t.tok with
    | .operator "(" =>
      match parseConditional fuel' rest with
      | some (e, r) => if r.head?.map (·.isOp ")") == some true then some (e, r.drop 1) else none
      | none => none
    | .ppNumber s => (ppNumberTyped s).map (fun v => (.lit v.1 v.2, rest))
    | .characterLiteral s => (charLiteralValue s).map (fun v => (.lit v, rest))
    | .identifier "true" => some (.lit 1, rest)
    | .identifier "false" => some (.lit 0, rest)
    | _ => none
  | _, [] => none
  termination_by (fuel, toks.length)
  decreasing_by all_goals simp_wf <;> omega
where
  /-- Parse a conditional-expression. -/
  parseConditional (fuel : Nat) (toks : List Tok) : Option (PExpr × List Tok) :=
    if fuel = 0 then none
    else
      match parseBinary (fuel - 1) 0 toks with
      | some (e, r) =>
        if r.head?.map (·.isOp "?") == some true then
          match parseConditional (fuel - 1) (r.drop 1) with
          | some (e1, r1) =>
            if r1.head?.map (·.isOp ":") == some true then
              match parseConditional (fuel - 1) (r1.drop 1) with
              | some (e2, r2) => some (.cond e e1 e2, r2)
              | none => none
            else none
          | none => none
        else some (e, r)
      | none => none
  termination_by (fuel, toks.length)
  decreasing_by all_goals simp_wf <;> omega

  /-- Parse a binary expression at level `b`. -/
  parseBinary (fuel : Nat) (b : Nat) (toks : List Tok) : Option (PExpr × List Tok) :=
    if fuel = 0 then none
    else if b ≥ binaryLevels.length then parseUnary (fuel - 1) toks
    else
      match parseBinary (fuel - 1) (b + 1) toks with
      | some (e, r) => parseBinaryRest (fuel - 1) b e r
      | none => none
  termination_by (fuel, toks.length)
  decreasing_by all_goals simp_wf <;> omega

  /-- Continue a binary expression at level `b` after the first operand. -/
  parseBinaryRest (fuel : Nat) (b : Nat) (e : PExpr) (toks : List Tok) : Option (PExpr × List Tok) :=
    if fuel = 0 then none
    else
      if toks.head?.map (fun t => (binaryLevels.getD b []).any t.isOp) == some true then
        match parseBinary (fuel - 1) (b + 1) (toks.drop 1) with
        | some (e2, r) => parseBinaryRest (fuel - 1) b (.binary toks.head!.spelling e e2) r
        | none => none
      else some (e, toks)
  termination_by (fuel, toks.length)
  decreasing_by all_goals simp_wf <;> omega

  /-- The unary operators. -/
  parseUnary (fuel : Nat) (toks : List Tok) : Option (PExpr × List Tok) :=
    if fuel = 0 then none
    else
      match toks with
      | t :: rest =>
        if t.isOp "!" || t.isOp "~" || t.isOp "+" || t.isOp "-" then
          match parseUnary (fuel - 1) rest with
          | some (e, r) => some (.unary t.spelling e, r)
          | none => none
        else parsePrimary (fuel - 1) toks
      | [] => none
  termination_by (fuel, toks.length)
  decreasing_by all_goals simp_wf <;> omega

/-- Parse a preprocessing-token sequence into a constant expression, requiring
the whole sequence to be consumed. -/
def parsePExpr (toks : List Tok) : Option PExpr :=
  match parsePrimary.parseConditional (toks.length * 20 + 4 * binaryLevels.length + 10) toks with
  | some (e, []) => some e
  | _ => none

/-! ### The controlling constant expression ([cpp.cond]) -/

/-- The result of a `__has_embed` expression. -/
inductive EmbedStatus where
  /-- `__STDC_EMBED_NOT_FOUND__` -/
  | notFound
  /-- `__STDC_EMBED_FOUND__` -/
  | found
  /-- `__STDC_EMBED_EMPTY__` -/
  | empty
  deriving Repr, DecidableEq, Inhabited

/-- An embed parameter ([cpp.embed.param]). -/
inductive EmbedParam where
  /-- `limit ( pp-balanced-token-seq )` -/
  | limit (toks : List Tok)
  /-- `offset ( pp-balanced-token-seq )` -/
  | offset (toks : List Tok)
  /-- `prefix ( pp-balanced-token-seq? )` -/
  | prefix (toks : List Tok)
  /-- `suffix ( pp-balanced-token-seq? )` -/
  | suffix (toks : List Tok)
  /-- `if_empty ( pp-balanced-token-seq? )` -/
  | ifEmpty (toks : List Tok)
  /-- `identifier :: identifier ( pp-balanced-token-seq? )`: conditionally supported. -/
  | prefixed (vendor name : String) (toks : Option (List Tok))
  deriving Repr, DecidableEq, Inhabited

/-- The kinds of standard embed parameters. -/
def EmbedParam.isLimit : EmbedParam → Bool
  | .limit _ => true
  | _ => false
def EmbedParam.isOffset : EmbedParam → Bool
  | .offset _ => true
  | _ => false
def EmbedParam.isPrefix : EmbedParam → Bool
  | .prefix _ => true
  | _ => false
def EmbedParam.isSuffix : EmbedParam → Bool
  | .suffix _ => true
  | _ => false
def EmbedParam.isIfEmpty : EmbedParam → Bool
  | .ifEmpty _ => true
  | _ => false

/-- The names of the standard embed parameters. -/
def embedParamNames : List String := ["limit", "offset", "prefix", "suffix", "if_empty"]

/-- The name identifying the kind of an embed parameter: a standard parameter
appears at most once, and so does each `vendor::identifier` parameter. -/
def EmbedParam.kindName : EmbedParam → String
  | .limit _ => "limit" | .offset _ => "offset" | .prefix _ => "prefix" | .suffix _ => "suffix"
  | .ifEmpty _ => "if_empty"
  | .prefixed v n _ => v ++ "::" ++ n

/-- Take a `pp-balanced-token-seq` up to the matching closing delimiter;
`open` and `close` are the delimiters. -/
def takeBalanced (opn cls : String) (toks : List Tok) : Option (List Tok × List Tok) :=
  go opn cls 0 [] toks
where
  go (opn cls : String) (depth : Nat) (acc : List Tok) : List Tok → Option (List Tok × List Tok)
    | [] => none
    | t :: rest =>
      if t.isOp opn then go opn cls (depth + 1) (t :: acc) rest
      else if t.isOp cls then
        if depth = 0 then some (acc.reverse, rest) else go opn cls (depth - 1) (t :: acc) rest
      else go opn cls depth (t :: acc) rest

/-- The tokens inside the delimiters of an embed parameter. -/
def parenthesized (toks : List Tok) : Option (List Tok × List Tok) :=
  match toks with
  | t :: rest => if t.isOp "(" then takeBalanced "(" ")" rest else none
  | [] => none

/-- Parse an `embed-parameter-seq` after the header-name ([cpp.embed.gen]/8). -/
def parseEmbedParams (fuel : Nat) (toks : List Tok) : Option (List EmbedParam) :=
  if fuel = 0 then none
  else
    match toks with
    | [] => some []
    | t :: rest =>
    if !t.isIdentifier then none
    else if t.spelling ∈ embedParamNames then
      match parenthesized rest with
      | none => none
      | some (inner, rest') =>
        (parseEmbedParams (fuel - 1) rest').map (fun ps =>
          match t.spelling with
          | "limit" => .limit inner :: ps
          | "offset" => .offset inner :: ps
          | "prefix" => .prefix inner :: ps
          | "suffix" => .suffix inner :: ps
          | _ => .ifEmpty inner :: ps)
    else
      match rest with
      | d :: rest' =>
        if d.isOp "::" then
          match rest' with
          | n :: rest'' =>
            if !n.isIdentifier then none
            else match parenthesized rest'' with
              | some (inner, rest3) => (parseEmbedParams (fuel - 1) rest3).map (.prefixed t.spelling n.spelling (some inner) :: ·)
              | none => (parseEmbedParams (fuel - 1) rest'').map (.prefixed t.spelling n.spelling none :: ·)
          | [] => none
        else none
      | [] => none
termination_by (fuel, toks.length)
decreasing_by all_goals simp_wf <;> omega

/-- Each standard parameter appears at most once in the sequence. -/
def embedParamsUnique (ps : List EmbedParam) : Bool :=
  (ps.map EmbedParam.kindName).eraseDups.length = (ps.map EmbedParam.kindName).length

/-! ### Resource inclusion ([cpp.embed]) -/


/-- A resource ([cpp.embed.gen]/9). -/
structure Resource where
  /-- The implementation-resource-width in bits. -/
  width : Nat
  /-- The octets of the resource. -/
  bytes : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.embed.gen]/9: the implementation-resource-width shall be a multiple of
`CHAR_BIT`; the implementation-resource-count is the number of octets. -/
def Resource.count (r : Resource) : Option Nat :=
  if r.width % 8 = 0 then some (r.width / 8) else none

/-- The environment for evaluating `__has_include`, `__has_embed` and
`__has_cpp_attribute` ([cpp.cond]/3, /4, /5). -/
structure CondEnv where
  /-- Whether a header or source file is found by the searches of [cpp.include]. -/
  hasInclude : HeaderName → Bool := fun _ => false
  /-- The resource named by a header-name, if any ([cpp.embed]/9). The value of
  `__has_embed` is derived from it by [cpp.cond]/8 and [cpp.embed.param]. -/
  resource : HeaderName → Option Resource := fun _ => none
  /-- The value of `__has_cpp_attribute` for a non-standard attribute. -/
  hasAttribute : String → Option Int := fun _ => none
  /-- Whether standard attributes are reported with the values of Table
  [cpp.cond.ha] (implementation-defined; otherwise `0`). -/
  standardAttributeValues : Bool := true
  /-- Whether the implementation is hosted. -/
  hosted : Bool := true
  /-- The date of translation, in the form `"Mmm dd yyyy"`. -/
  date : String := "\"Jan  1 2026\""
  /-- The time of translation, in the form `"hh:mm:ss"`. -/
  time : String := "\"00:00:00\""
  /-- The alignment guaranteed by `operator new`. -/
  defaultNewAlignment : Nat := 16
  deriving Inhabited

/-- Table [cpp.cond.ha]: the values of `__has_cpp_attribute` for standard
attributes. -/
def attributeValueTable : List (String × String) :=
  [("assume", "202207L"), ("deprecated", "201309L"), ("fallthrough", "201603L"),
   ("indeterminate", "202403L"), ("likely", "201803L"), ("maybe_unused", "201603L"),
   ("no_unique_address", "201803L"), ("nodiscard", "201907L"), ("noreturn", "200809L"),
   ("unlikely", "201803L")]

/-- [cpp.cond]/5, /6: the value of `__has_cpp_attribute` for the
attribute-token spelled by the tokens; `none` if they do not have that form. -/
def hasAttributeTokens (env : CondEnv) (toks : List Tok) : Option Int :=
  let rec nameOf : List Tok → Option String
    | [] => some ""
    | [t] => if t.isIdentifier then some t.spelling else none
    | t :: d :: rest =>
      if t.isIdentifier && d.isOp "::" then
        match nameOf rest with | some n => some (t.spelling ++ "::" ++ n) | none => none
      else none
  match nameOf toks with
  | none => none
  | some n =>
    if n ∈ attributeValueTable.map Prod.fst then
      if env.standardAttributeValues then
        match attributeValueTable.lookup n with
        | some v => ppNumberValue v
        | none => some 0
      else some 0
    else some ((env.hasAttribute n).getD 0)

/-- [cpp.cond]/2: `defined X` and `defined ( X )`. -/
def definedValue (isDefined : String → Bool) (toks : List Tok) : Option (Int × List Tok) :=
  match toks with
  | t :: rest =>
    if t.isOp "(" then
      match rest with
      | n :: r => if n.isIdentifier && r.head?.map (·.isOp ")") == some true then
          some (if isDefined n.spelling then 1 else 0, r.drop 1)
        else none
      | [] => none
    else if t.isIdentifier then some (if isDefined t.spelling then 1 else 0, rest)
    else none
  | [] => none

/-- [cpp.cond]/8: `__has_include`, `__has_embed` and `__has_cpp_attribute` are
treated as the names of defined macros. -/
def hasMacroNames : List String := ["__has_include", "__has_embed", "__has_cpp_attribute"]

/-- Whether a name is defined for the purpose of `defined` and `#ifdef`. -/
def isDefinedForCond (m : MacroTable) (n : String) : Bool := m.isDefined n || n ∈ hasMacroNames

/-- The tokens forming the header-name of an `#embed` or `__has_include` /
`__has_embed` operand: `header-name-tokens`, i.e. either `< ... >` up to the
first `>` or a single header-name or string-literal token, and the tokens
after them. -/
def splitHeaderTokens (toks : List Tok) : Option (List Tok × List Tok) :=
  match toks with
  | t :: rest =>
    if t.isOp "<" then
      let rec go (acc : List Tok) (toks : List Tok) : Option (List Tok × List Tok) :=
        match toks with
        | [] => none
        | g :: r => if g.isOp ">" then some ((t :: acc ++ [g]), r) else go (acc ++ [g]) r
      termination_by toks.length
      go [] rest
    else some ([t], rest)
  | [] => none

/-- [cpp.cond]/8: the value of `__has_include ( header-name-tokens )`: `1`
if the header or source file exists, `0` otherwise. -/
def evalHasInclude (env : CondEnv) (inner : List Tok) : Option Int :=
  match splitHeaderTokens inner with
  | some (htoks, rest') =>
    if rest'.isEmpty then
      (formHeaderName htoks).map (fun h => if env.hasInclude h then 1 else 0)
    else none
  | none => none

/-- [cpp.cond]/7: replace `defined X` and `defined ( X )` by `1` or `0`
before macro replacement. -/
def evalDefined (m : MacroTable) (fuel : Nat) (toks : List Tok) : Option (List Tok) :=
  if fuel = 0 then none
  else
    match toks with
  | [] => some []
  | t :: rest =>
      if t.isIdent "defined" then
        match definedValue (isDefinedForCond m) rest with
        | some (v, rest') => (evalDefined m (fuel - 1) rest').map (fun r =>
          { t with tok := .ppNumber (toString v) } :: r)
        | none => none
      else (evalDefined m (fuel - 1) rest).map (t :: ·)
  termination_by fuel

/-- The innermost tokens of a `__has_cpp_attribute` operand: it is
`pp-tokens`, so a `>` cannot appear unbalanced. -/
def evalHasAttribute (env : CondEnv) (inner : List Tok) : Option Int := hasAttributeTokens env inner

/-- [cpp.cond]/10: all remaining identifiers, except `true` and `false`, are
replaced with the pp-number `0`. -/
def replaceIdentifiers (toks : List Tok) : List Tok :=
  toks.map (fun t =>
    match t.tok with
    | .identifier n => if n == "true" || n == "false" then t else { t with tok := .ppNumber "0" }
    | _ => t)

/-! The evaluation of a controlling constant expression and of the
`pp-balanced-token-seq`s of embed parameters is mutually recursive: the
value of `__has_embed` is defined in terms of the resource-count, whose
`limit` and `offset` parameters are constant expressions, which may themselves
contain `__has_embed`. Every function below is bounded by a fuel. -/

/-- [cpp.embed.gen]/11, /13: the comma-separated list of integer literals
replacing the elements of a resource: one decimal literal per element, so
that each literal's value is the element's bit stream unmodified. -/
def octetLiterals : List Nat → List Tok
  | [] => []
  | [b] => [{ tok := .ppNumber (toString b) }]
  | b :: c :: rest => [{ tok := .ppNumber (toString b) }, { tok := .operator "," }] ++ octetLiterals (c :: rest)

mutual
  /-- Evaluate the controlling constant expression after `defined` has been
  replaced: macro replacement, then `__has_include`, `__has_embed` and
  `__has_cpp_attribute`, then the remaining identifiers become `0`
  ([cpp.cond]/1, /9, /10). `none` if the program is ill-formed. -/
  def evalCond (fuel : Nat) (env : CondEnv) (m : MacroTable) (toks : List Tok) : Option Int :=
    if fuel = 0 then none
    else
      match evalDefined m (toks.length + 1) toks with
      | some prot =>
        match expand (toks.length * 20 + 100) m prot with
        | some expanded =>
          if expanded.any (·.isIdent "defined") then none
          else
            match evalHasExprs (fuel - 1) env m expanded with
            | some evaluated =>
              match parsePExpr (replaceIdentifiers (expandAltOps evaluated)) with
              | some e => evalPExpr e
              | none => none
            | none => none
        | none => none
      | none => none
  termination_by fuel

  /-- Replace `__has_include ( ... )`, `__has_embed ( ... )` and
  `__has_cpp_attribute ( ... )` by their values ([cpp.cond]/8). -/
  def evalHasExprs (fuel : Nat) (env : CondEnv) (m : MacroTable) (toks : List Tok) :
      Option (List Tok) :=
    if fuel = 0 then none
    else
      match toks with
    | [] => some []
    | t :: rest =>
        if t.isIdent "__has_include" || t.isIdent "__has_embed" || t.isIdent "__has_cpp_attribute" then
          match parenthesized rest with
          | some (inner, rest') =>
            let v :=
              if t.isIdent "__has_include" then evalHasInclude env inner
              else if t.isIdent "__has_embed" then evalHasEmbed (fuel - 1) env m inner
              else evalHasAttribute env inner
            match v with
            | some v => (evalHasExprs (fuel - 1) env m rest').map (fun r => { tok := .ppNumber (toString v) } :: r)
            | none => none
          | none => none
        else (evalHasExprs (fuel - 1) env m rest).map (t :: ·)
  termination_by fuel

  /-- Evaluate `__has_embed ( header-name-tokens embed-parameter-seq? )`: the
  value of `__STDC_EMBED_NOT_FOUND__`, `__STDC_EMBED_FOUND__` or
  `__STDC_EMBED_EMPTY__` for the resource named by the header-name
  ([cpp.cond]/8, [cpp.embed.gen]/9). -/
  def evalHasEmbed (fuel : Nat) (env : CondEnv) (m : MacroTable) (inner : List Tok) : Option Int :=
    if fuel = 0 then none
    else
      match splitHeaderTokens inner with
      | some (htoks, rest') =>
        match formHeaderName htoks with
        | some h =>
          match parseEmbedParams (rest'.length + 1) rest' with
          | some ps =>
            (hasEmbedStatus (fuel - 1) env m (env.resource h) ps).map
              (fun s => match s with
                | .notFound => 0 | .found => 1 | .empty => 2)
          | none => none
        | none => none
      | none => none
  termination_by fuel

  /-- [cpp.embed.param.limit]/2, [cpp.embed.param.offset]/2: the value of the
  `pp-balanced-token-seq` of a `limit` or `offset` parameter, which shall be a
  non-negative integral constant expression. -/
  def paramValue (fuel : Nat) (env : CondEnv) (m : MacroTable) (toks : List Tok) : Option Nat :=
    if fuel = 0 then none
    else
      match evalCond (fuel - 1) env m toks with
      | some v => if 0 ≤ v then some v.toNat else none
      | none => none
  termination_by fuel

  /-- [cpp.embed.gen]/9: the resource-offset. -/
  def resourceOffset (fuel : Nat) (env : CondEnv) (m : MacroTable) (ps : List EmbedParam) :
      Option Nat :=
    if fuel = 0 then none
    else match ps.filter (fun p => p.isOffset) with
    | [.offset toks] => paramValue (fuel - 1) env m toks
    | [] => some 0
    | _ => none
  termination_by fuel

  /-- [cpp.embed.gen]/9: the limit-value. -/
  def limitValue (fuel : Nat) (env : CondEnv) (m : MacroTable) (ps : List EmbedParam) :
      Option (Option Nat) :=
    if fuel = 0 then none
    else match ps.filter (fun p => p.isLimit) with
    | [.limit toks] => (paramValue (fuel - 1) env m toks).map some
    | [] => some none
    | _ => none
  termination_by fuel

  /-- [cpp.embed.gen]/9: the resource-count. -/
  def resourceCount (fuel : Nat) (env : CondEnv) (m : MacroTable) (r : Resource) (ps : List EmbedParam) :
      Option Nat :=
    if fuel = 0 then none
    else do
    let count ← r.count
    let offset ← resourceOffset (fuel - 1) env m ps
    let limit ← limitValue (fuel - 1) env m ps
    some (max (min (limit.getD count) (count - offset)) 0)
  termination_by fuel

  /-- A resource is empty if the resource-count is zero. -/
  def Resource.isEmptyFor (fuel : Nat) (env : CondEnv) (m : MacroTable) (ps : List EmbedParam) (r : Resource) :
      Option Bool :=
    if fuel = 0 then none
    else (resourceCount (fuel - 1) env m r ps).map (· = 0)
  termination_by fuel

  /-- The comma-separated list of integer literals replacing a `#embed` directive
  ([cpp.embed.gen]/10, /11, [cpp.embed.param]). -/
  def expandEmbed (fuel : Nat) (env : CondEnv) (m : MacroTable) (ps : List EmbedParam) (r : Resource) :
      Option (List Tok) :=
    if fuel = 0 then none
    else do
    let n ← resourceCount (fuel - 1) env m r ps
    let offset ← resourceOffset (fuel - 1) env m ps
    if n = 0 then
      match ps.filter (fun p => p.isIfEmpty) with
      | [.ifEmpty toks] => some toks
      | _ => some []
    else
      let pre := (match ps.filter (fun p => p.isPrefix) with
        | [.prefix toks] => toks
        | _ => [])
      let suf := (match ps.filter (fun p => p.isSuffix) with
        | [.suffix toks] => toks
        | _ => [])
      let octets := r.bytes.drop offset |>.take n
      if octets.length < n then none
      else some (pre ++ octetLiterals octets ++ suf)
  termination_by fuel

  /-- [cpp.cond]/8: the value of `__has_embed` for a resource (if any) and an
  `embed-parameter-seq`: `none` if the parameter sequence is ill-formed
  (the program is ill-formed), `notFound` if there is no such resource,
  `empty` if the resource is empty, `found` otherwise. -/
  def hasEmbedStatus (fuel : Nat) (env : CondEnv) (m : MacroTable) (r : Option Resource) (ps : List EmbedParam) :
      Option EmbedStatus :=
    if fuel = 0 then none
    else if !embedParamsUnique ps then none
    else
      -- the parameters are evaluated whether or not the resource exists
      match resourceOffset (fuel - 1) env m ps, limitValue (fuel - 1) env m ps with
      | some _, some _ =>
        match r with
        | none => some .notFound
        | some r =>
          match Resource.isEmptyFor (fuel - 1) env m ps r with
          | some true => some .empty
          | some false => some .found
          | none => none
      | _, _ => none
  termination_by fuel
end


/-- The spelling of a token, if it is an integer literal. -/
def Tok.literalSpelling (t : Tok) : Option String :=
  match t.tok with
  | .ppNumber s => some s
  | _ => none

/-- The literals produced for a list of octets spell exactly those octets: the
recommended property of [cpp.embed.gen]/13 that the values represent the
resource's bit stream unmodified. -/
theorem octetLiterals_spellings (octets : List Nat) :
    (octetLiterals octets).filterMap Tok.literalSpelling = octets.map toString := by
  induction octets with
  | nil => simp [octetLiterals]
  | cons b rest ih =>
    cases rest with
    | nil => simp [octetLiterals, Tok.literalSpelling]
    | cons c r => simp [octetLiterals, Tok.literalSpelling, List.filterMap_cons, ih]

/-- The list of literals has one token per element except the last, which is
followed by a comma. -/
theorem octetLiterals_length (octets : List Nat) (h : octets ≠ []) :
    (octetLiterals octets).length = 2 * octets.length - 1 := by
  induction octets with
  | nil => simp at h
  | cons b rest ih =>
    cases rest with
    | nil => simp [octetLiterals]
    | cons c r => simp [octetLiterals, ih (List.cons_ne_nil c r)]; omega

/-- The fuel used to evaluate a controlling constant expression: enough for
every token to start a nested `__has_embed` parameter. -/
def condFuel (toks : List Tok) : Nat := toks.length * 40 + 400

/-- The value of the controlling constant expression of `#if` and `#elif`
([cpp.cond]/1, /7, /9, /10): `none` if the program is ill-formed or the
expression is not a constant expression. -/
def evalCondition (env : CondEnv) (m : MacroTable) (toks : List Tok) : Option Int :=
  evalCond (condFuel toks) env m toks

/-- The condition of `#if`, `#ifdef`, `#ifndef`, `#elif`, `#elifdef` and
`#elifndef` ([cpp.cond]/11). -/
def directiveCondition (env : CondEnv) (m : MacroTable) : Directive → Option Int
  | .cond .if_ toks => evalCondition env m toks
  | .cond .elif toks => evalCondition env m toks
  | .cond .ifdef toks => some (if toks.head?.map (fun t => isDefinedForCond m t.spelling) == some true then 1 else 0)
  | .cond .ifndef toks => some (if toks.head?.map (fun t => isDefinedForCond m t.spelling) == some true then 0 else 1)
  | .cond .elifdef toks => some (if toks.head?.map (fun t => isDefinedForCond m t.spelling) == some true then 1 else 0)
  | .cond .elifndef toks => some (if toks.head?.map (fun t => isDefinedForCond m t.spelling) == some true then 0 else 1)
  | _ => none

/-- [cpp.cond]/8: `#ifdef X` checks the same condition as the
`defined-macro-expression` `defined X`, i.e. `#ifdef X` is `#if defined X`. -/
theorem directiveCondition_ifdef (env : CondEnv) (m : MacroTable) (t : Tok) (ht : t.isIdentifier) :
    directiveCondition env m (.cond .ifdef [t]) =
      (definedValue (isDefinedForCond m) [t]).map (fun (v, _) => v) := by
  simp only [directiveCondition, definedValue, isDefinedForCond, List.head?_cons, Option.map_some]
  obtain ⟨ws, tok, hide⟩ := t
  cases tok with
  | identifier n => simp [PToken.isOp, Tok.isOp, ht]
  | _ => simp [Tok.isIdentifier, PToken.isIdentifier] at ht

/-- [cpp.pre]/4: if an `#embed` directive's tokens (before macro replacement)
contain `limit`, `prefix`, `suffix` or `if_empty` and that identifier is
defined as a macro, the program is ill-formed. -/
def embedNamesDefined (m : MacroTable) (preToks : List Tok) : Bool :=
  preToks.any (fun t => t.isIdentifier && t.spelling ∈ embedParamNames && m.isDefined t.spelling)

/-- [cpp.cond]/7: the same inside a `__has_embed ( ... )` operand. -/
def embedNamesDefinedInHasEmbed (m : MacroTable) (toks : List Tok) : Bool :=
  match toks with
  | t :: rest =>
    if t.isIdent "__has_embed" then
      match parenthesized rest with
      | some (inner, _) => expandAltOps inner |>.any (fun x =>
        x.isIdentifier && x.spelling ∈ embedParamNames && m.isDefined x.spelling)
      | none => false
    else embedNamesDefinedInHasEmbed m rest
  | [] => false


/-- An `#embed` directive after macro replacement ([cpp.embed]/2, /6). -/
structure EmbedDirective where
  /-- The resource. -/
  header : HeaderName
  /-- The `embed-parameter-seq`. -/
  params : List EmbedParam
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.embed]/2, /6 and [cpp.embed.param.limit]/1: from the tokens after
`embed` (already processed as in normal text), form the header-name, parse
the remaining tokens as an `embed-parameter-seq` in which each standard
parameter appears at most once and `defined` does not appear. -/
def resolveEmbedDirective (m : MacroTable) (toks : List Tok) : Option EmbedDirective := do
  let (htoks, rest) ← splitHeaderTokens toks
  let header ← formHeaderName htoks
  let expanded ← expand (rest.length * 4 + 20) m rest
  let params ← parseEmbedParams (expanded.length + 1) expanded
  if !embedParamsUnique params then none
  else if expanded.any (·.isIdent "defined") then none
  else some ⟨header, params⟩

/-- [cpp.embed]/4: the pp-tokens of the second form of `#embed` are processed
as in normal text before the header-name is formed. -/
def embedDirective (m : MacroTable) (toks : List Tok) : Option EmbedDirective :=
  (expand (toks.length * 4 + 20) m toks).bind (resolveEmbedDirective m)

/-! ### Checks: the draft's examples -/

open Tok

/-- Convenience for the checks: tokens of a spelling. -/
def checkTokens (s : String) : List Tok := (lexText s).getD []

/-- Convenience for the checks: the `embed-parameter-seq` of a spelling. -/
def embedParamsOf (s : String) : List EmbedParam := (parseEmbedParams 30 (checkTokens s)).getD []

/-- The macro table of the [cpp.include]/6 example. -/
def condExampleMacros : MacroTable :=
  macroTableOf ["#define VERSION 1", "#define A", "#define B", "#define DATA_LIMIT"]

-- [cpp.include]/6: `#if VERSION == 1` selects `#define INCFILE "vers1.h"`.
#eval check (evalCondition {} condExampleMacros (checkTokens "VERSION == 1") == some 1)
#eval check (evalCondition {} (macroTableOf ["#define VERSION 2"]) (checkTokens "VERSION == 1") == some 0)

-- [cpp.cond]/7: `defined` is evaluated before macro replacement, and macros
-- named `defined` are not expanded.
#eval check (evalCondition {} condExampleMacros (checkTokens "defined(A) && defined(B)") == some 1)
#eval check (evalCondition {} condExampleMacros (checkTokens "defined(A) && defined(C)") == some 0)
#eval check (evalCondition {} condExampleMacros (checkTokens "defined A && defined B") == some 1)
#eval check (evalCondition {} (macroTableOf ["#define A"]) (checkTokens "A && defined(A)") == none)
#eval check (evalCondition {} (macroTableOf ["#define defined 1"]) (checkTokens "defined") == none)

-- [cpp.cond]/10: remaining identifiers become `0`.
#eval check (evalCondition {} condExampleMacros (checkTokens "C") == some 0)
#eval check (evalCondition {} condExampleMacros (checkTokens "true && !false") == some 1)

-- [expr.log.and], [expr.log.or], [expr.cond]: the unsequenced operands are not
-- evaluated.
#eval check (evalCondition {} condExampleMacros (checkTokens "1 ? 2 : 3/0") == some 2)
#eval check (evalCondition {} condExampleMacros (checkTokens "0 && (1/0)") == some 0)
#eval check (evalCondition {} condExampleMacros (checkTokens "0 || 1/0 == 1") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "1 || 1/0 == 1") == some 1)

-- [cpp.cond]/10: integer literals in the usual bases, with digit separators,
-- character literals, and `intmax_t`/`uintmax_t` arithmetic.
#eval check (evalCondition {} condExampleMacros (checkTokens "0x10 + 010 + 'a' + 1'000") == some 1121)
#eval check (evalCondition {} condExampleMacros (checkTokens "0x10000000000000001") == some 1)
#eval check (evalCondition {} condExampleMacros (checkTokens "18446744073709551617") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "-1 < 0") == some 1)
#eval check (evalCondition {} condExampleMacros (checkTokens "-1u < 0") == some 0)
#eval check (evalCondition {} condExampleMacros (checkTokens "0xffffffffffffffffu == -1") == some 1)
#eval check (evalCondition {} condExampleMacros (checkTokens "18446744073709551615u + 1") == some 0)
#eval check (evalCondition {} condExampleMacros (checkTokens "8u >> 1 == 4 && -8 >> 1 == -4 && 1u << 63 > 0") == some 1)
#eval check (evalCondition {} condExampleMacros (checkTokens "6 * 7 == 42 && -9223372036854775807 - 1 < 0") == some 1)

-- [expr.const]: signed overflow, division by zero and out-of-range shifts are
-- not constant expressions.
#eval check (evalCondition {} condExampleMacros (checkTokens "9223372036854775807 + 1") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "-(9223372036854775807 + 1)") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "1 / 0") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "1 << 64") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "1 << -1") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "(1, 2)") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "1 &&") == none)
#eval check (evalCondition {} condExampleMacros (checkTokens "") == none)

-- [lex.digraph]: alternative operator spellings are operators.
#eval check (evalCondition {} condExampleMacros (checkTokens "not 0 and 1 or 0") == some 1)
#eval check (evalCondition {} condExampleMacros (checkTokens "1 not_eq 2") == some 1)

-- [cpp.cond]/8: `__has_include`, `__has_embed` and `__has_cpp_attribute`.
#eval check (evalCondition {} condExampleMacros (checkTokens "__has_include(\"a.h\")") == some 0)
#eval check (evalCondition { hasInclude := fun h => h.chars == "a.h" } condExampleMacros
    (checkTokens "__has_include(\"a.h\")") == some 1)
#eval check (evalCondition { hasInclude := fun h => h.chars == "a.h" } condExampleMacros
    (checkTokens "__has_include(<a.h>)") == some 1)
#eval check (evalCondition {} condExampleMacros (checkTokens "__has_cpp_attribute(nodiscard)") == some 201907)
#eval check (evalCondition {} condExampleMacros (checkTokens "__has_cpp_attribute(assume)") == some 202207)
#eval check (evalCondition {} condExampleMacros (checkTokens "__has_cpp_attribute(no_such_attr)") == some 0)
#eval check (evalCondition { hasAttribute := fun n => if n == "vendor::x" then some 202401 else none }
    condExampleMacros (checkTokens "__has_cpp_attribute(vendor::x)") == some 202401)
#eval check (evalCondition { standardAttributeValues := false } condExampleMacros
    (checkTokens "__has_cpp_attribute(nodiscard)") == some 0)
#eval check (evalCondition {} condExampleMacros (checkTokens "__has_cpp_attribute((nodiscard))") == none)

-- [cpp.embed.param.limit]/4: `#undef DATA_LIMIT` makes `limit(DATA_LIMIT)` be
-- `limit(0)` in `__has_embed`.
def dataDat : Resource := { width := 8, bytes := [42] }
def hasDataDat : CondEnv := { resource := fun h => if h.chars == "data.dat" then (some dataDat : Option Resource) else none }
#eval check (evalCondition hasDataDat condExampleMacros
    (checkTokens "__has_embed(<data.dat>)") == some 1)
#eval check (evalCondition hasDataDat ((macroTableOf ["#define DATA_LIMIT"]).undef "DATA_LIMIT")
    (checkTokens "__has_embed(<data.dat> limit(DATA_LIMIT))") == some 2)
#eval check (evalCondition hasDataDat condExampleMacros
    (checkTokens "__has_embed(<data.dat> limit(0))") == some 2)
#eval check (evalCondition hasDataDat condExampleMacros
    (checkTokens "__has_embed(\"data.dat\")") == some 1)
#eval check (evalCondition hasDataDat condExampleMacros
    (checkTokens "__has_embed(<data.dat>)") == some 1)
#eval check (evalCondition hasDataDat condExampleMacros
    (checkTokens "__has_embed(<data.dat> offset(1))") == some 2)

-- [cpp.cond]/8: an ill-formed embed-parameter-seq is ill-formed, as is a
-- parameter name defined as a macro ([cpp.pre]/4).
#eval check (evalCondition {} condExampleMacros (checkTokens "__has_embed(<data.dat> limit(1) limit(2))") == none)
#eval check (evalCondition {} (macroTableOf ["#define limit 1"])
    (checkTokens "__has_embed(<data.dat> limit(1))") == none)
#eval check (evalCondition {} (macroTableOf ["#define DATA_LIMIT"])
    (checkTokens "__has_embed(<data.dat> limit(DATA_LIMIT))") == none)
#eval check (embedNamesDefinedInHasEmbed (macroTableOf ["#define limit 1"])
    (checkTokens "__has_embed(<data.dat> limit(1))"))
#eval check (embedNamesDefined (macroTableOf ["#define prefix 1"]) (checkTokens "<data.dat> prefix(1)"))
#eval check (!embedNamesDefined (macroTableOf ["#define data 1"]) (checkTokens "<data.dat> prefix(1)"))

-- [cpp.cond]/8: `#ifdef X` is `#if defined X`, `#ifndef` its negation.
#eval check (directiveCondition {} condExampleMacros (.cond .ifdef (tokList ["A"])) == some 1)
#eval check (directiveCondition {} condExampleMacros (.cond .ifdef (tokList ["C"])) == some 0)
#eval check (directiveCondition {} condExampleMacros (.cond .ifndef (tokList ["C"])) == some 1)
#eval check (directiveCondition {} condExampleMacros (.cond .elifdef (tokList ["__has_include"])) == some 1)
#eval check (directiveCondition {} condExampleMacros (.cond .elif (checkTokens "defined(A) || defined(C)")) == some 1)

-- [cpp.embed.param.limit]/4: `limit(2+2)` yields four elements.
def jumpWav : Resource := { width := 48, bytes := [0, 1, 2, 3, 4, 5] }
def embedExampleMacros : MacroTable := macroTableOf ["#define Z 42", "#define EMPTY"]
#eval check ((expandEmbed 400 {} embedExampleMacros (embedParamsOf "limit(2+2)") jumpWav).map Tok.spellings
    == some ["0", ",", "1", ",", "2", ",", "3"])
-- [cpp.embed.param.offset]/4: `offset(2)` and `offset(1) limit(1)`.
#eval check ((expandEmbed 400 {} embedExampleMacros (embedParamsOf "offset(2)") jumpWav).map Tok.spellings
    == some ["2", ",", "3", ",", "4", ",", "5"])
#eval check ((expandEmbed 400 {} embedExampleMacros (embedParamsOf "offset(1) limit(1)") jumpWav).map Tok.spellings
    == some ["1"])
#eval check ((expandEmbed 400 {} embedExampleMacros (embedParamsOf "offset(7)") jumpWav).map Tok.spellings == some [])
-- [cpp.embed.param.prefix]/3, [cpp.embed.param.suffix]/3.
#eval check ((expandEmbed 400 {} embedExampleMacros (embedParamsOf "prefix(Z,) suffix(,0)") jumpWav).map Tok.spellings
    == some ["Z", ",", "0", ",", "1", ",", "2", ",", "3", ",", "4", ",", "5", ",", "0"])
-- [cpp.embed.param.if_empty]/3: `if_empty` applies only to an empty resource;
-- `prefix` and `suffix` are then ignored.
def emptyWav : Resource := { width := 0, bytes := [] }
#eval check ((expandEmbed 400 {} embedExampleMacros (embedParamsOf "if_empty(0) prefix(1)") emptyWav).map Tok.spellings
    == some ["0"])
#eval check ((expandEmbed 400 {} embedExampleMacros (embedParamsOf "prefix(,)") emptyWav).map Tok.spellings
    == some [])
-- [cpp.embed.gen]/9: a resource whose width is not a multiple of `CHAR_BIT`
-- has no resource-count (`#embed "6_bits.bin"` is ill-formed).
#eval check (Resource.count { width := 6, bytes := [] } == none)
#eval check (Resource.count { width := 32, bytes := [] } == some 4)
-- [cpp.embed.param.limit]/2: the parameter value is an integral constant
-- expression; a macro expanding to nothing is ill-formed, an undefined
-- identifier is `0`.
#eval check (paramValue 400 {} (macroTableOf ["#define DATA_LIMIT"]) (checkTokens "DATA_LIMIT") == none)
#eval check (paramValue 400 {} (macroTableOf []) (checkTokens "DATA_LIMIT") == some 0)
#eval check (paramValue 400 {} (macroTableOf []) (checkTokens "-1") == none)
#eval check (paramValue 400 {} (macroTableOf []) (checkTokens "limit(1)") == none)

-- [cpp.embed]/4: `#embed EMPTY <X.Y>  prefix(Z)` has the same form as
-- `#embed <myfile.rsc> prefix(42)` after macro replacement.
def embedFormMacros : MacroTable :=
  macroTableOf ["#define EMPTY", "#define X myfile", "#define Y rsc", "#define Z 42"]
#eval check (match classifyLine (checkTokens "#embed <myfile.rsc> prefix(42)"),
    classifyLine (checkTokens "#embed EMPTY <X.Y>  prefix(Z)") with
  | .control (.embed _), .control (.embed _) => true
  | _, _ => false)
-- The treatment of whitespace when forming the header-name is
-- implementation-defined, so spaces are ignored in the comparison.
def EmbedDirective.key (d : EmbedDirective) : Bool × String × List String :=
  (d.header.angle, d.header.chars.replace " " "",
    d.params.map (fun p =>
      let toks := match p with
        | .limit t | .offset t | .prefix t | .suffix t | .ifEmpty t => t
        | .prefixed v n _ => tokList [v ++ "::" ++ n]
      p.kindName ++ "(" ++ String.intercalate " " (Tok.spellings toks) ++ ")"))
#eval check ((embedDirective embedFormMacros (checkTokens "EMPTY <X.Y>  prefix(Z)")).map EmbedDirective.key
    == (embedDirective embedFormMacros (checkTokens "<myfile.rsc> prefix(42)")).map EmbedDirective.key)
#eval check ((embedDirective embedFormMacros (checkTokens "<myfile.rsc> prefix(42)")).map EmbedDirective.key
    == some (true, "myfile.rsc", ["prefix(42)"]))
#eval check ((embedDirective embedFormMacros (checkTokens "\"myfile.rsc\"")).map EmbedDirective.key
    == some (false, "myfile.rsc", []))
-- The pp-tokens after the header-name shall form an `embed-parameter-seq`.
#eval check ((embedDirective embedFormMacros (checkTokens "<a> <b>")).isNone)
#eval check ((embedDirective embedFormMacros (checkTokens "<a> limit(1) limit(2)")).isNone)
#eval check ((embedDirective embedFormMacros (checkTokens "<a> limit(defined(A))")).isNone)
#eval check (((embedDirective embedFormMacros (checkTokens "<a>")).map EmbedDirective.key) == some (true, "a", []))



end CppStd.Preprocessor.Part01
