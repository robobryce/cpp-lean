import CppStd.Expressions.Part03.Common

/-!
# The `>` token following a type-id ([temp.names]/3)

The notes of [expr.dynamic.cast]/1, [expr.static.cast]/1,
[expr.reinterpret.cast]/1 and [expr.const.cast]/1 say that the `>` token
following the type-id of a cast can be the product of replacing a `>>` token
by two consecutive `>` tokens. The replacement is modelled on the token
sequence of a cast `keyword < type-id > ( expression )`: when the closing
`>` of the type-id is expected and the next token is `>>`, that token is
treated as two `>` tokens, the first of which closes the type-id.
-/

namespace CppStd.Expressions.Part03

/-- The token spellings involved. -/
def shiftRightToken : String := ">>"
def lessToken : String := "<"
def greaterToken : String := ">"

/-- Classification of a token spelling for the scan. -/
inductive TokKind where
  /-- `<` -/
  | lt
  /-- `>` -/
  | gt
  /-- `>>` -/
  | shr
  /-- any other token -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The kind of a token. -/
def tokKind : String → TokKind
  | "<" => .lt
  | ">" => .gt
  | ">>" => .shr
  | _ => .other

/-- Only the token `>` has kind `gt`. -/
theorem tokKind_eq_gt (t : String) (h : tokKind t = TokKind.gt) : t = ">" := by
  unfold tokKind at h
  split at h <;> first | rfl | exact TokKind.noConfusion h

/-- Only the token `>>` has kind `shr`. -/
theorem tokKind_eq_shr (t : String) (h : tokKind t = TokKind.shr) : t = ">>" := by
  unfold tokKind at h
  split at h <;> first | rfl | exact TokKind.noConfusion h

mutual
/-- One step of the scan: the token `t` is consumed at bracket depth `depth`;
`ts` are the remaining tokens. -/
def scanStep (depth : Nat) (t : String) (ts : List String) :
    Option (List String × Bool × List String) :=
  match tokKind t with
  | .lt => (scanTypeId (depth + 1) ts).map fun (ids, s, r) => ("<" :: ids, s, r)
  | .gt =>
    match depth with
    | 1 => some ([], false, ">" :: ts)
    | d + 2 => (scanTypeId (d + 1) ts).map fun (ids, s, r) => (">" :: ids, s, r)
    | 0 => none
  | .shr =>
    match depth with
    | 2 => some ([">"], true, ">" :: ts)
    | 1 => some ([], true, ">" :: ">" :: ts)
    | d + 3 => (scanTypeId (d + 1) ts).map fun (ids, s, r) => (">" :: ">" :: ids, s, r)
    | 0 => none
  | .other => (scanTypeId depth ts).map fun (ids, s, r) => (t :: ids, s, r)

/-- Scan the tokens of a type-id starting at bracket depth `depth` (1 directly
after the `<` of the cast). Returns the tokens of the type-id (with a split
`>>` already replaced by `>` tokens), whether a `>>` token was split, and the
remaining tokens, which start with the `>` that closes the cast. -/
def scanTypeId (depth : Nat) : List String → Option (List String × Bool × List String)
  | [] => none
  | t :: rest => scanStep depth t rest
end

/-- The token sequence of a cast `keyword < type-id > ( expression )`, after
the `>>` replacement of [temp.names]/3: the type-id tokens, the operand
tokens (between the parentheses) and whether a `>>` was split. -/
def parseCastTokens (keyword : String) (tokens : List String) :
    Option (List String × List String × Bool) :=
  match tokens with
  | kw :: "<" :: rest =>
    if kw == keyword then
      match scanTypeId 1 rest with
      | some (ids, split, ">" :: "(" :: rest') =>
        match rest'.reverse with
        | ")" :: innerRev => some (ids, innerRev.reverse, split)
        | _ => none
      | _ => none
    else none
  | _ => none

namespace scanTypeId

variable (depth : Nat) (tokens ids : List String) (s : Bool) (rest : List String)

/-- The operand tokens are untouched by the replacement: the remaining tokens
`rest` are a suffix of the original token sequence, except for the `>` that
closes the cast and the stray `>` left in `rest` when a `>>` closes the
type-id at depth 1 (the other half of that token). -/
theorem rest_suffix (tokens ids : List String) (s : Bool) (rest : List String)
    (h : scanTypeId depth tokens = some (ids, s, rest)) :
    ∃ p k, k ≤ 2 ∧ tokens = p ++ rest.drop k := by
  induction tokens generalizing depth ids s rest with
  | nil => simp [scanTypeId] at h
  | cons t ts ih =>
    match hk : tokKind t with
    | .lt =>
      rw [scanTypeId] at h
      unfold scanStep at h
      rw [hk] at h
      dsimp only at h
      match h' : scanTypeId (depth + 1) ts with
      | none => rw [h'] at h; simp at h
      | some (ids', s', r') =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := ih (depth + 1) ids' s' r' h'
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨p, k, hk', hp⟩ := this
        exact ⟨t :: p, k, hk', by simp [hp]⟩
    | .gt =>
      match depth with
      | 0 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp at h
      | 1 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ht := tokKind_eq_gt t hk
        subst ht
        exact ⟨[">"], 1, by decide, by simp⟩
      | d + 2 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        dsimp only at h
        match h' : scanTypeId (d + 1) ts with
        | none => rw [h'] at h; simp at h
        | some (ids', s', r') =>
          rw [h'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have := ih (d + 1) ids' s' r' h'
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨p, hp⟩ := this
          exact ⟨t :: p, by simp [hp]⟩
    | .shr =>
      match depth with
      | 0 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp at h
      | 1 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ht := tokKind_eq_shr t hk
        subst ht
        exact ⟨[">>"], 2, by decide, by simp⟩
      | 2 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ht := tokKind_eq_shr t hk
        subst ht
        exact ⟨[">>"], 1, by decide, by simp⟩
      | d + 3 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        dsimp only at h
        match h' : scanTypeId (d + 1) ts with
        | none => rw [h'] at h; simp at h
        | some (ids', s', r') =>
          rw [h'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have := ih (d + 1) ids' s' r' h'
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨p, hp⟩ := this
          exact ⟨t :: p, by simp [hp]⟩
    | .other =>
      rw [scanTypeId] at h
      unfold scanStep at h
      rw [hk] at h
      dsimp only at h
      match h' : scanTypeId depth ts with
      | none => rw [h'] at h; simp at h
      | some (ids', s', r') =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := ih depth ids' s' r' h'
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨p, k, hk', hp⟩ := this
        exact ⟨t :: p, k, hk', by simp [hp]⟩

/-- After the replacement the type-id contains no `>>` token: the two
`>` tokens are consecutive and separate. -/
theorem no_shiftRight (h : scanTypeId depth tokens = some (ids, s, rest)) :
    shiftRightToken ∉ ids := by
  induction tokens generalizing depth ids s rest with
  | nil => simp [scanTypeId] at h
  | cons t ts ih =>
    match hk : tokKind t with
    | .lt =>
      rw [scanTypeId] at h
      unfold scanStep at h
      rw [hk] at h
      dsimp only at h
      match h' : scanTypeId (depth + 1) ts with
      | none => rw [h'] at h; simp at h
      | some (ids', s', r') =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := ih (depth + 1) ids' s' r' h'
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.mem_cons, not_or]
        exact ⟨by decide, this⟩
    | .gt =>
      match depth with
      | 0 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp at h
      | 1 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      | d + 2 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        dsimp only at h
        match h' : scanTypeId (d + 1) ts with
        | none => rw [h'] at h; simp at h
        | some (ids', s', r') =>
          rw [h'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have := ih (d + 1) ids' s' r' h'
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [List.mem_cons, not_or]
          exact ⟨by decide, this⟩
    | .shr =>
      match depth with
      | 0 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp at h
      | 1 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        decide
      | 2 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        decide
      | d + 3 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        dsimp only at h
        match h' : scanTypeId (d + 1) ts with
        | none => rw [h'] at h; simp at h
        | some (ids', s', r') =>
          rw [h'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have := ih (d + 1) ids' s' r' h'
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [List.mem_cons, not_or]
          exact ⟨by decide, ⟨by decide, this⟩⟩
    | .other =>
      rw [scanTypeId] at h
      unfold scanStep at h
      rw [hk] at h
      dsimp only at h
      match h' : scanTypeId depth ts with
      | none => rw [h'] at h; simp at h
      | some (ids', s', r') =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := ih depth ids' s' r' h'
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.mem_cons, not_or]
        refine ⟨fun e => ?_, this⟩
        rw [← e, shiftRightToken, tokKind] at hk
        exact TokKind.noConfusion hk

/-- Number of tokens of kind `k` in a list (each half of a split `>>` is a
separate `>` token). -/
def countKind (k : TokKind) : List String → Nat
  | [] => 0
  | t :: ts => (if tokKind t == k then 1 else 0) + countKind k ts

theorem countKind_nil (k : TokKind) : countKind k [] = 0 := rfl

theorem countKind_cons (k : TokKind) (t : String) (ts : List String) :
    countKind k (t :: ts) = (if tokKind t == k then 1 else 0) + countKind k ts := rfl

/-- The brackets of a type-id are balanced: for a scan at depth `d ≥ 1`, the
type-id contains one more `>` than `<` for each bracket level still open
except the outermost one, i.e. `d − 1`; counting a split `>>` as two. -/
theorem balanced (hd : 1 ≤ depth) (h : scanTypeId depth tokens = some (ids, s, rest)) :
    countKind .lt ids + (depth - 1) = countKind .gt ids := by
  induction tokens generalizing depth ids s rest with
  | nil => simp [scanTypeId] at h
  | cons t ts ih =>
    match hk : tokKind t with
    | .lt =>
      rw [scanTypeId] at h
      unfold scanStep at h
      rw [hk] at h
      dsimp only at h
      match h' : scanTypeId (depth + 1) ts with
      | none => rw [h'] at h; simp at h
      | some (ids', s', r') =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := ih (depth + 1) ids' s' r' (by omega) h'
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [countKind_cons, tokKind, beq_iff_eq, reduceCtorEq, if_true, if_false, countKind_nil,
          Nat.add_sub_cancel] at this ⊢
        omega
    | .gt =>
      match depth with
      | 0 => simp at hd
      | 1 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [countKind_nil]
      | d + 2 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        dsimp only at h
        match h' : scanTypeId (d + 1) ts with
        | none => rw [h'] at h; simp at h
        | some (ids', s', r') =>
          rw [h'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have := ih (d + 1) ids' s' r' (by omega) h'
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [countKind_cons, tokKind, beq_iff_eq, reduceCtorEq, if_false, if_true, countKind_nil] at this ⊢
          omega
    | .shr =>
      match depth with
      | 0 => simp at hd
      | 1 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [countKind_nil]
      | 2 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [countKind_cons, tokKind, beq_iff_eq, reduceCtorEq, if_false, if_true, if_false, countKind_nil]
      | d + 3 =>
        rw [scanTypeId] at h
        unfold scanStep at h
        rw [hk] at h
        dsimp only at h
        match h' : scanTypeId (d + 1) ts with
        | none => rw [h'] at h; simp at h
        | some (ids', s', r') =>
          rw [h'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have := ih (d + 1) ids' s' r' (by omega) h'
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [countKind_cons, tokKind, beq_iff_eq, reduceCtorEq, if_false, if_true, countKind_nil] at this ⊢
          omega
    | .other =>
      rw [scanTypeId] at h
      unfold scanStep at h
      rw [hk] at h
      dsimp only at h
      match h' : scanTypeId depth ts with
      | none => rw [h'] at h; simp at h
      | some (ids', s', r') =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := ih depth ids' s' r' hd h'
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [countKind_cons, hk, beq_iff_eq, reduceCtorEq, if_false, if_true, countKind_nil] at this ⊢
        omega

/-- A type-id scanned at depth 1 has as many `<` as `>` tokens. -/
theorem balanced_outer (tokens ids : List String) (s : Bool) (rest : List String)
    (h : scanTypeId 1 tokens = some (ids, s, rest)) :
    countKind .lt ids = countKind .gt ids := by
  have := balanced 1 tokens ids s rest (by omega) h
  omega

end scanTypeId


/-! ### Checks -/

/- `dynamic_cast<T<U>>(v)`: the lexer produces a `>>` token; after the
replacement the type-id is `T<U>` with two separate `>` tokens, the first of
which closes `T<` and the second the cast. --/
#guard parseCastTokens "dynamic_cast" ["dynamic_cast", "<", "T", "<", "U", ">>", "(", "v", ")"] ==
  some (["T", "<", "U", ">"], ["v"], true)

/- `static_cast<T>(a >> b)`: a right-shift in the operand is not a closing
`>`; nothing is split. --/
#guard parseCastTokens "static_cast" ["static_cast", "<", "T", ">", "(", "a", ">>", "b", ")"] ==
  some (["T"], ["a", ">>", "b"], false)

/- `reinterpret_cast<T<U>>(v)` with the `>>` already split (or written with a
space) parses the same way, without a replacement; both `>` tokens close
brackets of the type-id, so the type-id is `T<U>` and the cast's `>` follows. --/
#guard parseCastTokens "reinterpret_cast" ["reinterpret_cast", "<", "T", "<", "U", ">", ">", "(", "v", ")"] ==
  some (["T", "<", "U", ">"], ["v"], false)

/- `const_cast<T>(v)`. --/
#guard parseCastTokens "const_cast" ["const_cast", "<", "T", ">", "(", "v", ")"] ==
  some (["T"], ["v"], false)

/- A `>>` that would leave a stray `>` does not parse as a cast. --/
#guard (parseCastTokens "static_cast" ["static_cast", "<", "T", ">>", "(", "v", ")"]).isNone
/-! At depth 1 a `>>` is split: nothing of it belongs to the type-id, the
first `>` closes the cast and the second is left over. -/
 #guard scanTypeId 1 ["T", ">>", "(", "v", ")"] == some (["T"], true, [">", ">", "(", "v", ")"])

/- The wrong keyword does not parse. --/
#guard (parseCastTokens "const_cast" ["static_cast", "<", "T", ">", "(", "v", ")"]).isNone

/- Missing closing parenthesis. --/
#guard (parseCastTokens "static_cast" ["static_cast", "<", "T", ">", "(", "v"]).isNone

/- The token `>>` is a right-shift when it is not the token that closes the
type-id: `dynamic_cast<T>(a >> b)` keeps it. --/
#guard scanTypeId 1 ["T", ">", "(", "a", ">>", "b", ")"] == some (["T"], false, [">", "(", "a", ">>", "b", ")"])

end CppStd.Expressions.Part03
