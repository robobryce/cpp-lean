import CppStd.Classes.Part04.Spaceship

/-!
# [class.compare.secondary] Secondary comparison operators
-/

namespace CppStd.Classes.Part04

/-! ## Paragraph 1 -/

/-- [expr.rel]: the relational operators `<`, `>`, `<=`, `>=`. -/
def CompOp.isRelational : CompOp → Bool
  | .lt | .gt | .le | .ge => true
  | _ => false

/-- [class.compare.secondary]/1: "A secondary comparison operator `@` is a
relational operator or the `!=` operator." -/
def CompOp.isSecondary (op : CompOp) : Bool := op.isRelational || op == .ne

/-- [class.compare.secondary]/1: the secondary operators are exactly the
comparison operators other than `==` and `<=>` (the operators of [class.eq]
and [class.spaceship]). -/
theorem CompOp.isSecondary_iff (op : CompOp) :
    op.isSecondary = true ↔ op ≠ .eq ∧ op ≠ .spaceship := by
  cases op <;> simp [isSecondary, isRelational]

/-- [class.compare.secondary]/1: the five secondary comparison operators. -/
theorem CompOp.isSecondary_cases (op : CompOp) :
    op.isSecondary = true ↔ op = .ne ∨ op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge := by
  cases op <;> simp [isSecondary, isRelational]

/-! ## Paragraph 2 -/

/-- [class.compare.secondary]/2: "If the declared return type of a defaulted
secondary comparison operator function contains a placeholder type, its
return type is deduced as if from `return true;`." -/
def secondaryReturnType (r : DeclaredReturn) : Option QualType := resolveReturn r boolType

/-- [class.compare.secondary]/2: "A defaulted secondary comparison operator
function shall have the return type `bool`." -/
def secondaryReturnConformance (r : DeclaredReturn) : Conformance := boolReturnConformance r

/-- [class.compare.secondary]/2: well-formed exactly when the (possibly
deduced) return type is `bool`. -/
theorem secondaryReturnConformance_iff (r : DeclaredReturn) :
    secondaryReturnConformance r = .wellFormed ↔
      ∃ t, secondaryReturnType r = some t ∧ isBool t = true :=
  eqReturnConformance_iff r

/-! ## Paragraph 3 -/

/-- [class.compare.secondary]/3: "In any of the two overload resolutions
above, the defaulted operator function is not considered as a candidate for
the `@` operator"; lookup and access are from its *function-body*
([class.compare.default]/1). -/
def secondaryContext (f : EntityId) : ResolutionContext :=
  { function := f, excludeFunction := true }

/-- [class.compare.secondary]/3, second bullet: whether "a second overload
resolution for the expression resulting from the interpretation of `x @ y`
using the selected rewritten candidate" results in a usable candidate. For a
rewritten `<=>` candidate that expression is `(x <=> y) @ 0`, or
`0 @ (y <=> x)` when reversed ([over.match.oper]); usability is that of
[class.compare.default]/3. For a rewritten `==` candidate the interpretation
(`x == y ? false : true`, [over.match.oper]) contains no further operator to
resolve. -/
def secondResolutionUsable (S : Semantics) (ctx : ResolutionContext) (op : CompOp)
    (c : Candidate) : Bool :=
  match c.rewritten with
  | some (.spaceship false) => usable S ctx op c.call zeroOperand
  | some (.spaceship true) => usable S ctx op zeroOperand c.call
  | some (.equality _) => true
  | none => true

/-- [class.compare.secondary]/3, third bullet: "`x @ y` cannot be implicitly
converted to `bool`" (in particular when the expression is ill-formed). -/
def notConvertibleToBool (S : Semantics) (ctx : ResolutionContext) (op : CompOp)
    (x y : Operand) : Bool :=
  match S.exprOf ctx op x y with
  | some e => !S.implicitlyConvertibleToBool e
  | none => true

/-- [class.compare.secondary]/3: a defaulted secondary comparison operator
function `f` with parameters `x` and `y` is defined as deleted if

* a first overload resolution, as applied to `x @ y`, does not result in a
  usable candidate, or the selected candidate is not a rewritten candidate, or
* a second overload resolution for the rewritten expression does not result
  in a usable candidate, or
* `x @ y` cannot be implicitly converted to `bool`. -/
def secondaryDeleted (S : Semantics) (f : EntityId) (op : CompOp) (x y : Operand) : Bool :=
  let ctx := secondaryContext f
  match S.resolve ctx op x y with
  | .selected c =>
    !c.usable || c.rewritten.isNone || !secondResolutionUsable S ctx op c ||
      notConvertibleToBool S ctx op x y
  | _ => true

/-- [class.compare.secondary]/3: a non-deleted defaulted secondary operator
has a usable, rewritten selected candidate, a usable second resolution, and
a result implicitly convertible to `bool`. -/
theorem secondaryDeleted_eq_false (S : Semantics) (f : EntityId) (op : CompOp) (x y : Operand)
    (h : secondaryDeleted S f op x y = false) :
    ∃ c k, S.resolve (secondaryContext f) op x y = .selected c ∧ c.usable = true ∧
      c.rewritten = some k ∧ secondResolutionUsable S (secondaryContext f) op c = true ∧
      notConvertibleToBool S (secondaryContext f) op x y = false := by
  unfold secondaryDeleted at h
  simp only at h
  split at h
  · rename_i c hc
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Option.isNone_eq_false_iff,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨h1, k, hk⟩, h3⟩, h4⟩ := h
    exact ⟨c, k, hc, h1, hk, h3, h4⟩
  · cases h

/-- [class.compare.secondary]/3: if the first overload resolution selects a
candidate that is not rewritten (e.g. a user-declared `operator<`), the
function is deleted. -/
theorem secondaryDeleted_of_not_rewritten (S : Semantics) (f : EntityId) (op : CompOp)
    (x y : Operand) (c : Candidate) (hc : S.resolve (secondaryContext f) op x y = .selected c)
    (hr : c.rewritten = none) : secondaryDeleted S f op x y = true := by
  simp [secondaryDeleted, hc, hr]

/-! ### "Otherwise, the operator function yields `x @ y`" -/

/-- [cmp.partialord], [cmp.weakord], [cmp.strongord], used by
[class.compare.secondary]/3: the value of `v @ 0` for a comparison category
value `v`; `none` for `<=>`, whose result is not `bool`. `unordered`
compares false with zero under every relational operator and `==`, and true
under `!=`. -/
def CmpValue.relZero : CompOp → CmpValue → Option Bool
  | .eq, v => some (v == .equivalent)
  | .ne, v => some (v != .equivalent)
  | .lt, v => some (v == .less)
  | .gt, v => some (v == .greater)
  | .le, v => some (v == .less || v == .equivalent)
  | .ge, v => some (v == .greater || v == .equivalent)
  | .spaceship, _ => none

/-- [class.compare.secondary]/3: the value of the inner comparison performed
by the rewritten expression: the result of `x <=> y` (or `y <=> x`), or of
`x == y` (or `y == x`). -/
inductive InnerResult where
  | ordering (v : CmpValue)
  | equality (b : Bool)

/-- [class.compare.secondary]/3: "Otherwise, the operator function yields
`x @ y`", i.e. the value of the rewritten expression ([over.match.oper]):
`(x <=> y) @ 0`; reversed, `0 @ (y <=> x)`; for `!=` through `==`,
`x == y ? false : true` (either operand order). `none` when the rewrite kind
does not apply to the operator or inner result. -/
def secondaryYield (op : CompOp) : RewriteKind → InnerResult → Option Bool
  | .spaceship false, .ordering v => if op.isSecondary then v.relZero op else none
  | .spaceship true, .ordering v => if op.isSecondary then v.flip.relZero op else none
  | .equality _, .equality b => if op = .ne then some (!b) else none
  | _, _ => none

/-- [class.compare.secondary]/3: every secondary operator yields a `bool`
through a rewritten `<=>`. -/
theorem secondaryYield_spaceship_isSome (op : CompOp) (h : op.isSecondary = true) (rev : Bool)
    (v : CmpValue) : (secondaryYield op (.spaceship rev) (.ordering v)).isSome = true := by
  cases rev <;> cases op <;> simp_all [secondaryYield, CmpValue.relZero, CompOp.isSecondary,
    CompOp.isRelational]

/-- [class.compare.secondary]/3: when `y <=> x` is the flipped `x <=> y`, the
reversed and non-reversed rewrites yield the same value. -/
theorem secondaryYield_reversed (op : CompOp) (v : CmpValue) :
    secondaryYield op (.spaceship true) (.ordering v.flip) =
      secondaryYield op (.spaceship false) (.ordering v) := by
  simp [secondaryYield, CmpValue.flip_flip]

/-- [class.compare.secondary]/3: `x != y` through `<=>` is the negation of
`(x <=> y) == 0`, and agrees with `!=` through `==` when `x == y` agrees with
`(x <=> y) == 0`. -/
theorem secondaryYield_ne (v : CmpValue) :
    secondaryYield .ne (.spaceship false) (.ordering v) =
      secondaryYield .ne (.equality false) (.equality (v == .equivalent)) := by
  cases v <;> rfl

/-- [class.compare.secondary]/3: `x <= y` is `x < y || x == y` and `x >= y`
is `x > y || x == y` in terms of the same `x <=> y`. -/
theorem relZero_le_ge (v : CmpValue) :
    v.relZero .le = (do let a ← v.relZero .lt; let b ← v.relZero .eq; pure (a || b)) ∧
    v.relZero .ge = (do let a ← v.relZero .gt; let b ← v.relZero .eq; pure (a || b)) := by
  cases v <;> exact ⟨rfl, rfl⟩

/-- [class.compare.secondary]/3: for a result that is not `unordered`
(always, for `strong_ordering` and `weak_ordering`), `x >= y` is `!(x < y)`
and `x <= y` is `!(x > y)`. -/
theorem relZero_ge_not_lt (v : CmpValue) (h : v ≠ .unordered) :
    v.relZero .ge = (v.relZero .lt).map (!·) ∧ v.relZero .le = (v.relZero .gt).map (!·) := by
  cases v <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl h

-- With `partial_ordering::unordered` all relational operators yield `false`, `!=` yields `true`.
#guard [CompOp.lt, .gt, .le, .ge, .ne].map
  (fun op => secondaryYield op (.spaceship false) (.ordering .unordered)) =
  [some false, some false, some false, some false, some true]
#guard secondaryYield .lt (.spaceship false) (.ordering .less) = some true
#guard secondaryYield .lt (.spaceship true) (.ordering .greater) = some true
#guard secondaryYield .ge (.spaceship false) (.ordering .equivalent) = some true
#guard secondaryYield .ne (.equality true) (.equality true) = some false
#guard secondaryYield .lt (.equality false) (.equality true) = none

/-! ## Paragraph 4: example -/

section Examples

private def C : EntityId := ⟨1⟩
private def HasNoLessThan : EntityId := ⟨2⟩
private def xC : Operand := { type := .mk .c (.class_ C) }

/-- ```
struct HasNoLessThan { };
struct C {
  friend HasNoLessThan operator<=>(const C&, const C&);
  bool operator<(const C&) const = default;             // OK, function is deleted
};
```
With the defaulted `operator<` excluded, `x < y` selects the rewritten
candidate `operator<=>`; `HasNoLessThan < 0` has no viable candidate. -/
private def table : ResolutionContext → CompOp → Operand → Operand → OverloadResult
  | ctx, op, ⟨.mk _ (.class_ ⟨1⟩), _⟩, ⟨.mk _ (.class_ ⟨1⟩), _⟩ =>
    let spaceship : Candidate :=
      { isFunction := true, rewritten := if op == .spaceship then none else some (.spaceship false),
        call := { type := .unqual (.class_ HasNoLessThan), category := .prvalue } }
    if op == .eq || op == .ne then .noViable
    else if op == .lt && !ctx.excludeFunction then
      -- the defaulted `operator<` itself (deleted) is a better match than the rewritten candidate
      .selected { isFunction := true, deleted := true,
                  call := { type := boolType, category := .prvalue } }
    else .selected spaceship
  | _, _, _, _ => .noViable

private def sem : Semantics := exampleSemantics table

-- [class.compare.default]/1 and [class.compare.secondary]/2: the declaration is OK …
#guard secondaryReturnConformance (.type boolType) = .wellFormed
-- … and [class.compare.secondary]/3: the function is deleted (second overload resolution fails).
#guard secondaryDeleted sem ⟨10⟩ .lt xC xC = true
#guard (match sem.resolve (secondaryContext ⟨10⟩) .lt xC xC with
        | .selected c => c.usable && c.rewritten == some (.spaceship false) &&
            !secondResolutionUsable sem (secondaryContext ⟨10⟩) .lt c
        | _ => false)

/-- Variant: `operator<=>` returns `std::strong_ordering`, and
`strong_ordering < 0` is usable and yields `bool`. -/
private def table2 : ResolutionContext → CompOp → Operand → Operand → OverloadResult
  | _, op, ⟨.mk _ (.class_ ⟨1⟩), _⟩, ⟨.mk _ (.class_ ⟨1⟩), _⟩ =>
    if op == .eq || op == .ne then .noViable
    else .selected
      { isFunction := true, rewritten := if op == .spaceship then none else some (.spaceship false),
        call := { type := .unqual (exampleCategoryType .strongOrdering), category := .prvalue } }
  | _, op, ⟨.mk _ (.class_ ⟨902⟩), _⟩, ⟨.mk _ (.fundamental .int), _⟩ =>
    if op == .spaceship then .noViable
    else .selected { isFunction := true, call := { type := boolType, category := .prvalue } }
  | _, _, _, _ => .noViable

-- not deleted: yields `(x <=> y) < 0`
#guard secondaryDeleted (exampleSemantics table2) ⟨10⟩ .lt xC xC = false
#guard secondaryDeleted (exampleSemantics table2) ⟨10⟩ .ge xC xC = false
-- `!=` needs a (rewritten) `==`, which this class lacks: first overload resolution fails
#guard secondaryDeleted (exampleSemantics table2) ⟨10⟩ .ne xC xC = true

/-- Variant: a user-declared non-rewritten `operator<` is selected. -/
private def table3 : ResolutionContext → CompOp → Operand → Operand → OverloadResult
  | _, .lt, _, _ => .selected { isFunction := true, call := { type := boolType, category := .prvalue } }
  | _, _, _, _ => .noViable

-- deleted: "the selected candidate is not a rewritten candidate"
#guard secondaryDeleted (exampleSemantics table3) ⟨10⟩ .lt xC xC = true

end Examples

end CppStd.Classes.Part04
