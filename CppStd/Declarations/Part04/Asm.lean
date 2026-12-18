import CppStd.Declarations.Part04.Namespace.Udecl

/-!
# [dcl.asm]: the `asm` declaration

[declarations.tex] lines 9403–9424 (one paragraph) and its grammar.
-/

namespace CppStd.Declarations.Part04

/-- [dcl.asm] grammar: `asm-declaration : attribute-specifier-seq? asm
( balanced-token-seq ) ;`. -/
structure AsmDeclaration where
  /-- The optional attribute-specifier-seq; it appertains to the asm
  declaration. -/
  attrs : List String := []
  /-- The balanced-token-seq. -/
  tokens : List String
  deriving Repr, DecidableEq, Inhabited

/-- A balanced-token-seq: every `(`, `[`, `{` is closed by the matching
token, with no unbalanced token in between. -/
def balanced (tokens : List String) : Bool :=
  let rec go : List String → List String → Bool
    | [], [] => true
    | [], _ => false
    | "(" :: rest, stack => go rest (")" :: stack)
    | "[" :: rest, stack => go rest ("]" :: stack)
    | "{" :: rest, stack => go rest ("}" :: stack)
    | ")" :: rest, ")" :: stack => go rest stack
    | "]" :: rest, "]" :: stack => go rest stack
    | "}" :: rest, "}" :: stack => go rest stack
    | t :: rest, stack => if t == ")" || t == "]" || t == "}" then false else go rest stack
  go tokens []

theorem balanced_nil : balanced [] = true := by decide
theorem balanced_parens : balanced ["(", "a", ")"] = true := by decide
theorem balanced_unbalanced : balanced ["(", ")"] = true ∧ balanced [")"] = false := by decide

/-- [dcl.asm]/1: the asm declaration is conditionally-supported. -/
def asmSupport : BehaviorClass := .conditionallySupported

/-- [dcl.asm]/1: any restrictions on the balanced-token-seq and its meaning
are implementation-defined. -/
def asmMeaning : BehaviorClass := .implementationDefined

/-- The declaration is well-formed as far as this clause is concerned; its
support is conditional on the implementation. -/
def AsmDeclaration.conformance (d : AsmDeclaration) : Conformance :=
  if balanced d.tokens then .wellFormed else .illFormed

theorem AsmDeclaration_balanced_wellFormed (d : AsmDeclaration) (h : balanced d.tokens = true) :
    d.conformance = .wellFormed := by simp [AsmDeclaration.conformance, h]

theorem AsmDeclaration_unbalanced_illFormed (d : AsmDeclaration) (h : ¬balanced d.tokens) :
    d.conformance = .illFormed := by simp [AsmDeclaration.conformance, h]

/-- The example of [dcl.asm]: `asm("...");`. -/
def exampleAsm : AsmDeclaration := AsmDeclaration.mk [] ["\"nop\""]

#guard exampleAsm.conformance == .wellFormed

end CppStd.Declarations.Part04
