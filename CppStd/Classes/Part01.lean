import CppStd.Classes.Part01.Model
import CppStd.Classes.Part01.Pre
import CppStd.Classes.Part01.Prop
import CppStd.Classes.Part01.Name
import CppStd.Classes.Part01.Mem
import CppStd.Classes.Part01.MemLayout
import CppStd.Classes.Part01.Mfct
import CppStd.Classes.Part01.Special
import CppStd.Classes.Part01.Ops
import CppStd.Classes.Part01.Ctor
import CppStd.Classes.Part01.CopyCtor
import CppStd.Classes.Part01.CopyAssign
import CppStd.Classes.Part01.Dtor
import CppStd.Classes.Part01.Notes
/-!
# [class] Classes — unit `classes-01`

Formalization of [class.pre], [class.prop], [class.name], [class.mem.general],
[class.mfct], [class.mfct.non.static], [special], [class.ctor.general],
[class.default.ctor], [class.copy.ctor], [class.copy.assign] and [class.dtor]
of the C++ working draft (`classes.tex`, lines 1–2402).

The module `CppStd.Classes.Part01.Model` defines the class model (`ClassShape`,
`DataMember`, `BaseClass`, `ClassFacts`, `SMF`, ...) and the derived
decidable equality for the shared `CppType`/`QualType`; the other helper
modules each cover one group of subclauses, in draft order; `Notes.lean` formalizes
the cross-referenced content of the notes [class.prop]/5, /7 and
[class.mem.general]/21–22.
-/
