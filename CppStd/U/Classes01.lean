import CppStd.U.Classes01.Model
import CppStd.U.Classes01.Pre
import CppStd.U.Classes01.Prop
import CppStd.U.Classes01.Name
import CppStd.U.Classes01.Mem
import CppStd.U.Classes01.MemLayout
import CppStd.U.Classes01.Mfct
import CppStd.U.Classes01.Special
import CppStd.U.Classes01.Ops
import CppStd.U.Classes01.Ctor
import CppStd.U.Classes01.CopyCtor
import CppStd.U.Classes01.CopyAssign
import CppStd.U.Classes01.Dtor
import CppStd.U.Classes01.Notes
/-!
# [class] Classes — unit `classes-01`

Formalization of [class.pre], [class.prop], [class.name], [class.mem.general],
[class.mfct], [class.mfct.non.static], [special], [class.ctor.general],
[class.default.ctor], [class.copy.ctor], [class.copy.assign] and [class.dtor]
of the C++ working draft (`classes.tex`, lines 1–2402).

The module `CppStd.U.Classes01.Model` defines the class model (`ClassShape`,
`DataMember`, `BaseClass`, `ClassFacts`, `SMF`, ...) and the derived
decidable equality for the shared `CppType`/`QualType`; the other helper
modules each cover one group of subclauses, in draft order; `Notes.lean` formalizes
the cross-referenced content of the notes [class.prop]/5, /7 and
[class.mem.general]/21–22.
-/
