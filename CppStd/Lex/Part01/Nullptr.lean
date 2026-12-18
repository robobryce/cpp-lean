import CppStd.Core
import CppStd.Lex.Part01.Literal
import CppStd.Lex.Part01.Key

/-!
# [lex.nullptr] Pointer literals
-/

namespace CppStd.Lex.Part01

/-- [lex.nullptr]/1: the pointer literal is the keyword `nullptr`; it is a
prvalue of type `std::nullptr_t`. -/
def PointerLiteral.type : Fundamental := .nullptrT

theorem PointerLiteral.isKeyword : "nullptr" ∈ keywordTable := by decide

/-- A prvalue of this type is a null pointer constant and can be converted
to a null pointer value ([conv.ptr]) or null member pointer value
([conv.mem]). -/
def NullPointerConstant (t : CppType) : Prop := t.isNullptrT

/-- `nullptr` as a literal token is a prvalue. -/
theorem PointerLiteral.valueCategory : (LiteralKind.pointer).valueCategory = .prvalue := rfl

end CppStd.Lex.Part01
