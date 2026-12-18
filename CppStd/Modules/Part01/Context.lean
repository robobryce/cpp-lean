import CppStd.Modules.Part01.Import
import CppStd.Modules.Part01.GlobalFrag
import CppStd.Modules.Part01.PrivateFrag

/-!
# [module.context]: instantiation context
-/

namespace CppStd.Modules.Part01

/-! ## [module.context]/1–/7: the instantiation context -/

/-- What determines a instantiation context ([module.context]/2–/7). -/
inductive InstantiationKind where
  /-- [module.context]/2: implicit definition of a defaulted function, with
  the instantiation context of the definition of the class and that of the
  program construct that resulted in the implicit definition. -/
  | defaultedFunction (classContext triggerContext : List Point)
  /-- [module.context]/3: implicit instantiation of a template whose point of
  instantiation is that of an enclosing specialization, with the context of
  the enclosing specialization, the module whose interface unit defines the
  template (if any), and the point of instantiation. -/
  | enclosingSpecialization (enclosingContext : List Point) (templateModule : Option ModuleName)
    (poi : Point)
  /-- [module.context]/4: implicit instantiation of a template referenced
  from within the implicit definition of a defaulted function. -/
  | fromDefaultedFunction (defaultedContext : List Point)
  /-- [module.context]/5: instantiation of any other template
  specialization, at its point of instantiation. -/
  | otherTemplate (poi : Point)
  /-- [module.context]/6: implicit instantiation of a construct resulting from
  the evaluation of a core constant expression, with the evaluation context
  ([expr.const.reflect]). -/
  | constantEvaluation (evaluationContext : List Point)
  /-- [module.context]/7: any other case. -/
  | other (P : Point)
  deriving Repr, DecidableEq, Inhabited

/-- The point at the end of the `declaration-seq` of the primary module
interface unit of `m`, prior to the private-module-fragment ([module.context]/3). -/
def Program.endOfPrimaryInterfacePoint (p : Program) (m : ModuleName) : Option Point :=
  match p.primaryInterfaceUnit? m with
  | some u => some ⟨p.idxOf u, u.gmfDeclarations.length + 1 + u.decls.length, none⟩
  | none => none

/-- Whether a point lies in a module interface unit of the module `m`. -/
def Program.inInterfaceUnitOf (p : Program) (P : Point) (m : ModuleName) : Bool :=
  match p[P.tu]? with
  | some u => u.isModuleInterfaceUnit && u.moduleName == some m
  | none => false

/-- [module.context]/1–/7: the instantiation context determined by the kind of
instantiation. -/
def Program.instantiationContext (p : Program) : InstantiationKind → List Point
  | .defaultedFunction classContext triggerContext => classContext ++ triggerContext
  | .enclosingSpecialization enclosingContext templateModule _poi =>
      enclosingContext ++
        (match templateModule with
        | some m => match p.endOfPrimaryInterfacePoint m with
          | some Q => if p.inInterfaceUnitOf _poi m then [] else [Q]
          | none => []
        | none => [])
  | .fromDefaultedFunction defaultedContext => defaultedContext
  | .otherTemplate _poi => [_poi]
  | .constantEvaluation evaluationContext => evaluationContext
  | .other P => [P]

/-- The _points contributed to a context by the kind of instantiation; the
context contains only _points specified by [module.context]/2–/7, i.e. these. -/
def Program.contextContributors (p : Program) : InstantiationKind → List Point
  | .defaultedFunction classContext triggerContext => classContext ++ triggerContext
  | .enclosingSpecialization enclosingContext templateModule _poi =>
      enclosingContext ++ (match templateModule with
        | some m => (p.endOfPrimaryInterfacePoint m).toList
        | none => [])
  | .fromDefaultedFunction defaultedContext => defaultedContext
  | .otherTemplate _poi => [_poi]
  | .constantEvaluation evaluationContext => evaluationContext
  | .other P => [P]

/-- [module.context]/8: the instantiation context contains only the _points
specified above. -/
theorem Program.instantiationContext_subset (p : Program) (k : InstantiationKind) :
    p.instantiationContext k ⊆ p.contextContributors k := by
  intro Q hQ
  cases k with
  | defaultedFunction => exact hQ
  | enclosingSpecialization enclosingContext templateModule _poi =>
    simp only [instantiationContext, contextContributors] at hQ ⊢
    rcases List.mem_append.mp hQ with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · cases templateModule with
      | none => exact absurd h (by simp)
      | some m =>
        dsimp only at h ⊢
        cases hp : p.endOfPrimaryInterfacePoint m with
        | none => rw [hp] at h; dsimp only at h; cases h
        | some Q =>
          rw [hp] at h
          dsimp only at h
          by_cases hi : p.inInterfaceUnitOf _poi m = true
          · rw [if_pos hi] at h; exact absurd h (by simp)
          · rw [if_neg hi] at h
            exact List.mem_append.mpr (Or.inr h)
  | fromDefaultedFunction => exact hQ
  | otherTemplate => exact hQ
  | constantEvaluation => exact hQ
  | other => exact hQ

/-- [module.context]/3: the _point at the end of the declaration-seq of the
primary module interface unit is added exactly when the template is defined in
a module interface unit and the _point of instantiation is outside it. -/
theorem Program.instantiationContext_enclosingSpecialization (p : Program)
    (enclosingContext : List Point) (m : ModuleName) (_poi : Point)
    (houtside : p.inInterfaceUnitOf _poi m = false) (Q : Point)
    (hQ : p.endOfPrimaryInterfacePoint m = some Q) :
    p.instantiationContext (.enclosingSpecialization enclosingContext (some m) _poi) =
      enclosingContext ++ [Q] := by
  simp only [instantiationContext, hQ, houtside, ite_false]
  rfl

theorem Program.instantiationContext_enclosingSpecialization_inside (p : Program)
    (enclosingContext : List Point) (m : ModuleName) (_poi : Point)
    (hinside : p.inInterfaceUnitOf _poi m = true) :
    p.instantiationContext (.enclosingSpecialization enclosingContext (some m) _poi) = enclosingContext := by
  simp only [instantiationContext]
  cases hp : p.endOfPrimaryInterfacePoint m with
  | none => dsimp only; exact List.append_nil _
  | some Q =>
    dsimp only
    rw [if_pos hinside]
    exact List.append_nil _

/-! ## [module.context]/9: example -/

namespace ContextExample

/-- `export template<typename T, typename U> void foo(T, U u) { auto v = u; }` -/
def foo : Declaration :=
  { id := 1, declaresEntity := some { id := 1 }, isFunctionOrTemplate := true, isDefinition := true, withinExport := true }

/-- `export template<typename T, typename U> void bar(T, U u) { auto v = *u; }` -/
def bar : Declaration :=
  { id := 2, declaresEntity := some { id := 2 }, isFunctionOrTemplate := true, isDefinition := true, withinExport := true }

/-- Translation unit #1: `export module stuff;` -/
def stuff : TranslationUnit :=
  { id := 1, moduleDecl := some { hasExport := true, name := { ident := "stuff" } }, decls := [foo, bar] }

/-- `struct X {};` of `defn.h`. -/
def xDef : Declaration := { id := 3, declaresEntity := some { id := 3 }, declaresClass := some { id := 3 }, isDefinition := true }

/-- `struct X;` of `decl.h`. -/
def xDecl : Declaration := { id := 4, declaresEntity := some { id := 3 }, declaresClass := some { id := 3 } }

/-- Translation unit #2: `export module M1; import "defn.h"; import stuff;
export template<typename T> void f(T t) { X x; foo(t, x); }` -/
def m1 : TranslationUnit :=
  { id := 2, moduleDecl := some { hasExport := true, name := { ident := "M1" } },
    imports := [{ target := .header "\"defn.h\"" }, { target := .module_ { ident := "stuff" } }],
    decls := [
      { id := 5, declaresEntity := some { id := 5 }, isFunctionOrTemplate := true, isDefinition := true,
        withinExport := true, names := [{ id := 3 }], namesFunction := [{ id := 1 }] }] }

/-- Translation unit #3: `export module M2; import "decl.h"; import stuff;
export template<typename T> void g(T t) { X *x; bar(t, x); }` -/
def m2 : TranslationUnit :=
  { id := 3, moduleDecl := some { hasExport := true, name := { ident := "M2" } },
    imports := [{ target := .header "\"decl.h\"" }, { target := .module_ { ident := "stuff" } }],
    decls := [
      { id := 6, declaresEntity := some { id := 6 }, isFunctionOrTemplate := true, isDefinition := true,
        withinExport := true, names := [{ id := 3 }], namesFunction := [{ id := 2 }] }] }

/-- Translation unit #4: `import M1; import M2; void test() { f(0); g(0); }` -/
def test : TranslationUnit :=
  { id := 4, imports := [{ target := .module_ { ident := "M1" } }, { target := .module_ { ident := "M2" } }],
    decls := [
      { id := 7, declaresEntity := some { id := 7 }, isFunctionOrTemplate := true, isDefinition := true,
        namesFunction := [{ id := 5 }, { id := 6 }] }] }

/-- The program. -/
def prog : Program := [stuff, m1, m2, test]

/-- The _point of the call to `f(0)`: within `test`, in translation unit #4. -/
def callF : Point := ⟨3, 0, none⟩

/-- The _point at the end of the declaration-seq of `M1`'s interface unit. -/
def endM1 : Point := ⟨1, 2, none⟩

/-- The _point at the end of the declaration-seq of `M2`'s interface unit. -/
def endM2 : Point := ⟨2, 2, none⟩

/-- The _point at the end of translation unit #1. -/
def endStuff : Point := ⟨0, 3, none⟩

#guard prog.endOfPrimaryInterfacePoint { ident := "M1" } = some endM1
#guard prog.endOfPrimaryInterfacePoint { ident := "M2" } = some endM2
#guard !prog.inInterfaceUnitOf callF { ident := "M1" }
#guard prog.inInterfaceUnitOf endM1 { ident := "M1" }

/-- The context of the enclosing specialization `f<int>`. -/
def enclosingF : List Point := [endM1, callF]

-- The instantiation context of `foo<int, X>`: the end of `stuff` (its
-- interface unit defines `foo`, and the _point of instantiation is elsewhere),
-- the end of `M1`, and the call to `f(0)`.
#guard prog.instantiationContext (.enclosingSpecialization enclosingF (some { ident := "stuff" }) callF) =
  [endM1, callF, endStuff]
-- That of `bar<int, X>`: the end of `stuff`, the end of `M2`, and the call to `g(0)`.
#guard prog.instantiationContext (.enclosingSpecialization [endM2, callF] (some { ident := "stuff" }) callF) =
  [endM2, callF, endStuff]
-- The context of `f<int>` itself: the end of `M1` and the call, since `f` is
-- defined in `M1` and instantiated from `test`.
#guard prog.instantiationContext (.enclosingSpecialization [callF] (some { ident := "M1" }) callF) =
  [callF, endM1]
-- An instantiation at a _point inside the defining interface unit adds nothing.
#guard prog.instantiationContext (.enclosingSpecialization [callF] (some { ident := "M1" }) endM1) = [callF]

end ContextExample

end CppStd.Modules.Part01
