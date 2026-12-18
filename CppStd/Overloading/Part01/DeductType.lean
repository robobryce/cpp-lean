import CppStd.Overloading.Part01.Init

/-!
# Template arguments, dependent types and template argument deduction

Deduction guides are function templates whose parameter types mention template
parameters ([temp.deduct.call]) and whose return type is a simple-template-id
([temp.names]). This file gives the vocabulary for them: template parameters,
type expressions that may mention template parameters (used both as template
arguments and as parameter types), and an executable model of deducing a
simple-template-id pattern against a type ([temp.deduct.type]).
-/

namespace CppStd.Overloading.Part01

/-- A template parameter of a class template, constructor template or
deduction guide ([temp.param]). -/
structure TemplateParameter where
  name : String := "T"
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A type expression that may mention template parameters: a template
argument ([temp.arg]), or the type of a parameter of a function template as
template argument deduction sees it ([temp.deduct.call], [temp.deduct.type]). -/
inductive TemplateArgument where
  /-- A type that does not mention a template parameter ([temp.arg.type]). -/
  | type (q : QualType)
  /-- A type template parameter used as a type or argument ([temp.arg.type]). -/
  | param (name : String)
  /-- A non-type template argument ([temp.arg.nontype]), e.g. an array bound. -/
  | value (n : Nat)
  /-- Pointer to `a` ([dcl.ptr]), e.g. `V*`. -/
  | pointer (a : TemplateArgument)
  /-- Reference to `a` ([dcl.ref]). -/
  | reference (k : RefKind) (a : TemplateArgument)
  /-- Array of `a` with bound `n` ([dcl.array]); the bound may be a non-type
  template parameter. -/
  | array (a : TemplateArgument) (n : TemplateArgument)
  /-- cv-qualified `a`. -/
  | qualified (cv : CV) (a : TemplateArgument)
  /-- A simple-template-id `name<args>` used as a type or argument, e.g. `B<T>`. -/
  | templateId (name : String) (args : List TemplateArgument)
  /-- `a` in a non-deducible context ([temp.deduct.type]/5), e.g.
  `std::type_identity_t<a>`: deduction against it neither deduces `a` nor
  fails. -/
  | wrapped (a : TemplateArgument)
  /-- A pack expansion `p...` of the template parameter named `name`
  ([temp.variadic]). -/
  | pack (name : String)
  /-- The deduced arguments of a pack expansion. -/
  | packExpansion (args : List TemplateArgument)
  deriving Repr, Inhabited, BEq

/-- A simple-template-id ([temp.names]). -/
structure SimpleTemplateId where
  name : String := "C"
  args : List TemplateArgument := []
  deriving Repr, Inhabited, BEq

/-- A class-type name together with its template arguments, standing for the
type `C<A1, ..., An>` in a guide's parameter list. The template arguments are
carried by the guide, not by the type (see `TemplateArgument.toQualType`). -/
def classTemplateType (id : SimpleTemplateId) : QualType :=
  .mk {} (.class_ ⟨id.name.hash.toNat⟩)

instance : Coe QualType TemplateArgument := ⟨TemplateArgument.type⟩

/-! ### Erasure to plain types -/

mutual
  /-- The type a type expression denotes once every template parameter is
  treated as a single named class type; template arguments of a simple-template-id
  are not part of the resulting type ([over.match.class.deduct]/4: the
  deductions are carried by the guide). -/
  def TemplateArgument.toQualType : TemplateArgument → QualType
    | .type q => q
    | .param n => .unqual (.class_ ⟨n.hash.toNat⟩)
    | .pack n => .unqual (.class_ ⟨n.hash.toNat⟩)
    | .value _ => .unqual (.fundamental .unsignedLong)
    | .pointer a => .unqual (.pointer a.toQualType)
    | .reference k a => .unqual (.reference k a.toQualType)
    | .array a n => .unqual (.array a.toQualType (match n with | .value k => some k | _ => none))
    | .qualified cv a => a.toQualType.addCV cv
    | .templateId n args => classTemplateType ⟨n, args⟩
    | .wrapped a => a.toQualType
    | .packExpansion as => match as with | [a] => a.toQualType | _ => .unqual (.fundamental .void)

  /-- The types denoted by a list of type expressions. -/
  def TemplateArgument.listToQualType : List TemplateArgument → List QualType
    | [] => []
    | a :: as => a.toQualType :: listToQualType as
end

/-- Remove the top-level cv-qualifiers of a type expression. -/
def TemplateArgument.stripTop (a : TemplateArgument) : TemplateArgument :=
  match a with
  | .qualified _ a' => a'
  | a => a

/-- Add qualifiers to a type expression (skipping the empty qualifier). -/
def TemplateArgument.addCV' (a : TemplateArgument) (cv : CV) : TemplateArgument :=
  if cv == {} then a else .qualified cv a

/-- A plain type as a type expression: pointers, references, arrays and
cv-qualifiers are preserved, so that deduction can match them structurally. -/
def TemplateArgument.ofQualType (q : QualType) : TemplateArgument :=
  match q with
  | .mk cv (.pointer p) => TemplateArgument.addCV' (.pointer (.ofQualType p)) cv
  | .mk cv (.reference k r) => TemplateArgument.addCV' (.reference k (.ofQualType r)) cv
  | .mk cv (.array e n) => TemplateArgument.addCV' (.array (.ofQualType e) (match n with | some k => .value k | none => .value 0)) cv
  | q => .type q

mutual
  /-- Whether a type expression mentions the template parameter `name`. -/
  def TemplateArgument.mentions (name : String) : TemplateArgument → Bool
    | .param n => n == name
    | .pack n => n == name
    | .pointer a => a.mentions name
    | .reference _ a => a.mentions name
    | .array a n => a.mentions name || n.mentions name
    | .qualified _ a => a.mentions name
    | .templateId _ args => listMentions name args
    | .wrapped a => a.mentions name
    | .packExpansion args => listMentions name args
    | _ => false

  /-- Whether any of the type expressions mentions the template parameter. -/
  def TemplateArgument.listMentions (name : String) : List TemplateArgument → Bool
    | [] => false
    | a :: as => a.mentions name || listMentions name as

  /-- Whether a type expression mentions any template parameter at all. -/
  def TemplateArgument.hasParam : TemplateArgument → Bool
    | .param _ => true
    | .pack _ => true
    | .pointer a | .reference _ a | .qualified _ a | .wrapped a => a.hasParam
    | .array a n => a.hasParam || n.hasParam
    | .templateId _ args | .packExpansion args => listHasParam args
    | _ => false

  /-- Whether any of the type expressions mentions a template parameter. -/
  def TemplateArgument.listHasParam : List TemplateArgument → Bool
    | [] => false
    | a :: as => a.hasParam || listHasParam as
end

/-- Expose the structure of a named type argument: `.type q` becomes the
structured form of `q` ([temp.deduct.type] deduces structurally). -/
def TemplateArgument.normalize (a : TemplateArgument) : TemplateArgument :=
  match a with
  | .type q => .ofQualType q
  | a => a


/-- Whether a simple-template-id mentions the template parameter `name`. -/
def SimpleTemplateId.mentions (name : String) (id : SimpleTemplateId) : Bool :=
  TemplateArgument.listMentions name id.args

mutual
  /-- Whether every template parameter mentioned by a type expression is
  accepted by `bound`. -/
  def TemplateArgument.paramsBound (bound : String → Bool) : TemplateArgument → Bool
    | .param n => bound n
    | .pack n => bound n
    | .pointer a => a.paramsBound bound
    | .reference _ a => a.paramsBound bound
    | .array a n => a.paramsBound bound && n.paramsBound bound
    | .qualified _ a => a.paramsBound bound
    | .templateId _ args => listParamsBound bound args
    | .wrapped a => a.paramsBound bound
    | .packExpansion args => listParamsBound bound args
    | _ => true

  /-- Whether every template parameter mentioned by one of the type
  expressions is accepted by `bound`. -/
  def TemplateArgument.listParamsBound (bound : String → Bool) : List TemplateArgument → Bool
    | [] => true
    | a :: as => a.paramsBound bound && listParamsBound bound as
end

/-! ### Substitution -/

mutual
  /-- Substitute the template parameters of a type expression: `.param n` is
  replaced by `m n`, if any ([temp.apply]: substitution into `f` of
  [over.match.class.deduct]/4). -/
  def TemplateArgument.subst (m : String → Option TemplateArgument) : TemplateArgument → TemplateArgument
    | .param n => m n |>.getD (.param n)
    | .pointer a => .pointer (a.subst m)
    | .reference k a => .reference k (a.subst m)
    | .array a n => .array (a.subst m) (n.subst m)
    | .qualified cv a => .qualified cv (a.subst m)
    | .templateId n args => .templateId n (listSubst m args)
    -- a non-deducible context whose content no longer depends on a template
    -- parameter is an ordinary type (e.g. `std::type_identity_t<int>` is `int`)
    | .wrapped a =>
        let a' := a.subst m
        if a'.hasParam then .wrapped a' else a'
    | .packExpansion args => .packExpansion (listSubst m args)
    | a => a

  /-- Substitute into every type expression of a list. -/
  def TemplateArgument.listSubst (m : String → Option TemplateArgument) :
      List TemplateArgument → List TemplateArgument
    | [] => []
    | a :: as => a.subst m :: listSubst m as
end

/-- Substitute into the template arguments of a simple-template-id. -/
def SimpleTemplateId.subst (m : String → Option TemplateArgument) (id : SimpleTemplateId) : SimpleTemplateId :=
  ⟨id.name, TemplateArgument.listSubst m id.args⟩

/-- A type expression without nested type expressions. -/
def TemplateArgument.isShallow : TemplateArgument → Bool
  | .type _ | .param _ | .value _ | .pack _ => true
  | _ => false

/-- Substitution by a map that maps every template parameter to itself leaves
a list of shallow type expressions unchanged. -/
theorem TemplateArgument.listSubst_self (m : String → Option TemplateArgument)
    (hm : ∀ n, m n = some (.param n)) (l : List TemplateArgument)
    (hl : ∀ a ∈ l, a.isShallow = true) : TemplateArgument.listSubst m l = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have iha : TemplateArgument.listSubst m as = as :=
        ih (fun a' h => hl a' (List.mem_cons_of_mem _ h))
      simp only [TemplateArgument.listSubst, iha]
      have ha : a.isShallow = true := hl a (List.mem_cons_self ..)
      cases a with
      | type _ => rfl
      | param n => simp [TemplateArgument.subst, hm n]
      | value _ => rfl
      | pack _ => rfl
      | _ => simp [TemplateArgument.isShallow] at ha

/-! ### Template argument deduction ([temp.deduct.type]) -/

/-- The template arguments deduced for the template parameters of a pattern:
a finite map from template parameter names to the argument deduced for them. -/
abbrev Deduction := List (String × TemplateArgument)

/-- The argument deduced for `n`, if any. -/
def Deduction.lookup? : Deduction → String → Option TemplateArgument
  | [], _ => none
  | (n, a) :: d, n' => if n' == n then some a else lookup? d n'

/-- Extend a deduction with `n ↦ a`; if `n` was deduced already with a
different argument, deduction fails ([temp.deduct.type]/4: if deduction gives
conflicting results for a template parameter, deduction fails). -/
def Deduction.add (d : Deduction) (n : String) (a : TemplateArgument) : Option Deduction :=
  match d.lookup? n with
  | none => some ((n, a) :: d)
  | some b => if b == a then some d else none

mutual
  /-- Size of a type expression: the number of constructors in it. -/
  def TemplateArgument.size : TemplateArgument → Nat
    | .type _ | .param _ | .value _ | .pack _ => 1
    | .pointer a => a.size + 1
    | .reference _ a => a.size + 1
    | .array a n => a.size + n.size + 1
    | .qualified _ a => a.size + 1
    | .templateId _ args => sizeList args + args.length + 1
    | .wrapped a => a.size + 1
    | .packExpansion args => sizeList args + args.length + 1

  /-- Total size of a list of type expressions. -/
  def TemplateArgument.sizeList : List TemplateArgument → Nat
    | [] => 0
    | a :: as => a.size + sizeList as
end

/-- Every type expression has positive size. -/
theorem TemplateArgument.size_pos (a : TemplateArgument) : 0 < a.size := by
  cases a <;> simp [TemplateArgument.size]

/-- Total size of the patterns in a list of pattern/actual pairs. -/
def pairMeasure : List (TemplateArgument × TemplateArgument) → Nat
  | [] => 0
  | (p, _) :: rest => p.size + pairMeasure rest

/-- Zipping a pattern list with an actual list yields pairs whose total
pattern size is at most the size of the pattern list. -/
theorem pairMeasure_zip_le (ps : List TemplateArgument) (as : List TemplateArgument) :
    pairMeasure (ps.zip as) ≤ TemplateArgument.sizeList ps := by
  induction ps generalizing as with
  | nil => simp [pairMeasure]
  | cons p ps ih =>
      cases as with
      | nil => simp [pairMeasure]
      | cons a as =>
          simp only [List.zip_cons_cons, pairMeasure, TemplateArgument.sizeList]
          have := ih as
          omega

mutual
/-- Deduce template arguments from a pattern `P` against a type or argument
`A` ([temp.deduct.type]): a template parameter of `P` is deduced to `A`
([temp.deduct.type]/4); pointers, references, arrays, cv-qualified types and
simple-template-ids are deduced recursively; a non-deducible context
(`.wrapped`) deduces nothing and does not fail ([temp.deduct.type]/5); any
other mismatch makes deduction fail. -/
def deduceArg (d : Deduction) (pattern actual : TemplateArgument) : Option Deduction :=
  match pattern, actual with
  | .param n, a => d.add n a
  | .type p, .type a => if p == a then some d else none
  | .value p, .value a => if p == a then some d else none
  | .pointer p, a =>
      -- a named type argument (`std::type_identity_t<U>`, a typedef) is
      -- structurally the type it names
      match a.normalize with
      | .pointer a' => deduceArg d p a'
      | _ => none
  | .reference k p, a =>
      match a.normalize with
      | .reference k' a' => if k == k' then deduceArg d p a' else none
      | _ => none
  | .array p n, a =>
      match a.normalize with
      | .array p' n' =>
          match deduceArg d p p' with
          | none => none
          | some d => deduceArg d n n'
      | _ => none
  | .qualified _ p, a => deduceArg d p (match a.normalize with | .qualified _ a' => a' | a' => a')
  | .templateId n ps, .templateId n' as =>
      if n == n' && ps.length == as.length then deduceArgs d (ps.zip as) else none
  | .wrapped _, _ => some d
  | .pack n, .pack n' => if n == n' then some d else none
  | .pack n, .packExpansion as => d.add n (.packExpansion as)
  | _, _ => none
termination_by pattern.size
decreasing_by
  all_goals simp only [TemplateArgument.size, List.length_zip]
  all_goals first
    | omega
    | (have h1 := pairMeasure_zip_le ps as; omega)

/-- Deduce the arguments of a pattern argument list against an actual
argument list pairwise; a failure of any pair fails the whole deduction. -/
def deduceArgs (d : Deduction) (l : List (TemplateArgument × TemplateArgument)) : Option Deduction :=
  match l with
  | [] => some d
  | (p, a) :: rest =>
      match deduceArg d p a with
      | none => none
      | some d => deduceArgs d rest
termination_by pairMeasure l + l.length
decreasing_by
  all_goals simp only [pairMeasure, List.length_cons]
  all_goals (have := p.size_pos; omega)
end

/-- Deduce the template arguments of a simple-template-id pattern `P<...>`
from a simple-template-id `A<...>`: the names and the number of arguments must
agree and the arguments are deduced pairwise ([temp.deduct.type]/9); a pattern
whose only argument is a pack expansion `P...` matches any argument list and
deduces the pack ([temp.deduct.type]/9.2). -/
def deduceId (d : Deduction) (pattern actual : SimpleTemplateId) : Option Deduction :=
  if !(pattern.name == actual.name) then none
  else
    match pattern.args with
    | [.pack n] => d.add n (.packExpansion actual.args)
    | _ => if pattern.args.length != actual.args.length then none
           else deduceArgs d (pattern.args.zip actual.args)

/-- Deduction of an empty argument list succeeds. -/
theorem deduceArgs_nil (d : Deduction) : deduceArgs d [] = some d := by
  simp [deduceArgs]

/-- Pairwise deduction fails as soon as a pair fails. -/
theorem deduceArgs_cons_fail (d : Deduction) (p a : TemplateArgument)
    (rest : List (TemplateArgument × TemplateArgument)) (h : deduceArg d p a = none) :
    deduceArgs d ((p, a) :: rest) = none := by
  simp [deduceArgs, h]

/-- Pairwise deduction continues with the extended deduction. -/
theorem deduceArgs_cons_some (d d' : Deduction) (p a : TemplateArgument)
    (rest : List (TemplateArgument × TemplateArgument)) (h : deduceArg d p a = some d') :
    deduceArgs d ((p, a) :: rest) = deduceArgs d' rest := by
  simp [deduceArgs, h]

/-- Deduction fails when the template names differ. -/
theorem deduceId_name (d : Deduction) (pattern actual : SimpleTemplateId)
    (h : (pattern.name == actual.name) = false) : deduceId d pattern actual = none := by
  simp only [deduceId, h, Bool.not_false, reduceIte]

/-- Deduction fails when the numbers of template arguments differ. -/
theorem deduceId_arity (d : Deduction) (pattern actual : SimpleTemplateId)
    (h : (pattern.name == actual.name) = true) (hl : (pattern.args.length == actual.args.length) = false)
    (hp : ∀ n, pattern.args ≠ [.pack n]) : deduceId d pattern actual = none := by
  have hne : pattern.args.length ≠ actual.args.length := fun he' => by
    rw [he'] at hl; simp at hl
  match he : pattern.args with
  | [] =>
      rw [he] at hne
      have hne' : (0 : Nat) ≠ actual.args.length := by
        rw [← List.length_nil]; exact hne
      simp [deduceId, h, he, bne_iff_ne, hne']
  | [.pack n] => exact absurd he (hp n)
  | [a] =>
      rw [he] at hne
      have hne' : (1 : Nat) ≠ actual.args.length := by
        rw [← List.length_singleton]; exact hne
      simp only [deduceId, h, he, Bool.not_true, bne_iff_ne]
      cases a with
      | pack n => exact absurd he (hp n)
      | _ => simp [hne']
  | a :: b :: bs =>
      rw [he] at hne
      have hne' : bs.length + 1 + 1 ≠ actual.args.length := by
        simpa only [List.length_cons] using hne
      simp [deduceId, h, he, bne_iff_ne, hne']

/-- Deduction of a simple-template-id without template arguments from itself
succeeds. -/
theorem deduceId_self (d : Deduction) (n : String) : deduceId d ⟨n, []⟩ ⟨n, []⟩ = some d := by
  simp [deduceId, deduceArgs]

/-- Deducing a template parameter from an argument records the argument. -/
theorem deduceArg_param (d : Deduction) (n : String) (a : TemplateArgument) (h : d.lookup? n = none) :
    deduceArg d (.param n) a = some ((n, a) :: d) := by
  simp only [deduceArg, Deduction.add, h]

/-- Conflicting deductions for a template parameter make deduction fail. -/
theorem deduceArg_param_conflict (d : Deduction) (n : String) (a b : TemplateArgument)
    (h : d.lookup? n = some b) (hne : (b == a) = false) : deduceArg d (.param n) a = none := by
  simp [deduceArg, Deduction.add, h, hne]

/-- An argument in a non-deducible context deduces nothing and never fails. -/
theorem deduceArg_wrapped (d : Deduction) (a : TemplateArgument) (actual : TemplateArgument) :
    deduceArg d (.wrapped a) actual = some d := by
  simp [deduceArg]

/-- A template parameter deduced from a pack expansion is deduced to the
arguments of the expansion. -/
theorem deduceArg_pack (d : Deduction) (n : String) (as : List TemplateArgument)
    (h : d.lookup? n = none) :
    deduceArg d (.pack n) (.packExpansion as) = some ((n, .packExpansion as) :: d) := by
  simp only [deduceArg, Deduction.add, h]

/-- `int`. -/
private def intT' : QualType := .unqual (.fundamental .int)
/-- `double`. -/
private def doubleT' : QualType := .unqual (.fundamental .double)
/-- `char`. -/
private def charT' : QualType := .unqual (.fundamental .char)

-- Check: deducing `C<T, U>` from `C<V*, V*>` ([over.match.class.deduct]/8).
#guard (deduceId [] ⟨"C", [.param "T", .param "U"]⟩ ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩
  == some [("U", .pointer (.param "V")), ("T", .pointer (.param "V"))])
-- Check: deducing `C<T, type_identity_t<U>>` from `C<V*, V*>` deduces `T` only.
#guard (deduceId [] ⟨"C", [.param "T", .wrapped (.param "U")]⟩ ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩
  == some [("T", .pointer (.param "V"))])
-- Check: deducing `C<V*, V*>` from `C<int*, double*>` fails.
#guard (deduceId [] ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩
  ⟨"C", [.pointer (.type (.unqual (.pointer intT'))), .pointer (.type (.unqual (.pointer doubleT')))]⟩).isNone
-- Check: deducing `B<T>` from `B<char>` deduces `T = char`.
#guard (deduceId [] ⟨"B", [.param "T"]⟩ ⟨"B", [.type charT']⟩ == some [("T", .type charT')])
-- Check: deducing `const T[N]` from `const char[4]` deduces `T = char` and `N = 4`
-- ([over.match.class.deduct]/2: `H h = {"abc"};`).
#guard (deduceId [] ⟨"X", [.array (.param "T") (.param "N")]⟩
  ⟨"X", [.array (.type charT') (.value 4)]⟩ == some [("N", .value 4), ("T", .type charT')])
-- Check: deducing `const unsigned char[N]` from `const char[4]` fails (`J j = {"ghi"};`).
#guard (deduceId [] ⟨"X", [.array (.type (.unqual (.fundamental .unsignedChar))) (.param "N")]⟩
  ⟨"X", [.array (.type charT') (.value 4)]⟩).isNone
-- Check: deducing `volatile T[N]` from `char[4]` deduces `T = char` and
-- `N = 4` (the cv-qualifiers of the pattern are ignored, [temp.deduct.type]/5).
#guard (deduceId [] ⟨"X", [.array (.qualified CV.v (.param "T")) (.param "N")]⟩
  ⟨"X", [.array (.type charT') (.value 4)]⟩ == some [("N", .value 4), ("T", .type charT')])
-- Check: the type of `"abc"` as a type expression is `const char[4]`.
#guard ((TemplateArgument.ofQualType (.mk CV.c (.array (.unqual (.fundamental .char)) (some 4))))
  == .qualified CV.c (.array (.type charT') (.value 4)))
-- Check: deducing `Types<T...>` from `Types<X, Y, Z>` deduces the pack.
private def X3 : TemplateArgument := .type (.unqual (.class_ ⟨1⟩))
private def Y3 : TemplateArgument := .type (.unqual (.class_ ⟨2⟩))
private def Z3 : TemplateArgument := .type (.unqual (.class_ ⟨3⟩))
#guard (deduceId [] ⟨"Types", [.pack "T"]⟩ ⟨"Types", [X3, Y3, Z3]⟩ == some [("T", .packExpansion [X3, Y3, Z3])])

end CppStd.Overloading.Part01
