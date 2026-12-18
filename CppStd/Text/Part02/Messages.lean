import CppStd.Text.Part02.Money

/-!
# [locale.messages]: class template `messages`, and `messages_byname`
-/

namespace CppStd.Text.Part02

/-- [locale.messages.general]/1: `messages_base::catalog` is an unspecified
signed integer type; a negative value denotes "no catalog". -/
abbrev Catalog := Int

/-- [locale.messages.general]/1: `messages_base`. -/
structure MessagesBase where
  /-- A catalog value less than `0` denotes failure of `open`. -/
  none : Catalog
  /-- `none` is negative ([locale.messages.virtuals]/1). -/
  none_lt : none < 0

/-- [locale.messages.general]/1: the facet `messages<charT>` with its virtual
functions. `open(name, loc)` is `do_open(name, loc)`; a message catalog is an
abstract value of type `cat`. -/
structure Messages (cat : Type) (α : Type) where
  /-- `do_open(name, loc)`: `some c` is a catalog; `none` when no such catalog
  can be opened ([locale.messages.virtuals]/1). -/
  do_open : String → Locale α → Option cat
  /-- `do_get(cat, set, msgid, dfault)`. -/
  do_get : cat → Int → Int → List α → List α
  /-- `do_close(cat)`: returns the implementation's state after releasing the
  resources associated with `cat`. -/
  do_close : cat → Unit

/- [locale.messages.general]/2: values of type `catalog` usable as arguments
to `get` and `close` can be obtained only by calling `open`: the `cat` type
is abstract, and the only way to obtain a value is `Messages.open`. -/

/-! ## [locale.messages.members]: members -/

/-- [locale.messages.members]/1: `open(name, loc)` returns `do_open(name, loc)`. -/
def Messages.open (m : Messages cat α) (name : String) (loc : Locale α) : Option cat :=
  m.do_open name loc

/-- [locale.messages.members]/2: `get(cat, set, msgid, dfault)` returns
`do_get(cat, set, msgid, dfault)`. -/
def Messages.get (m : Messages cat α) (c : cat) (set msgid : Int) (dfault : List α) : List α :=
  m.do_get c set msgid dfault

/-- [locale.messages.members]/3: `close(cat)` calls `do_close(cat)`. -/
def Messages.close (m : Messages cat α) (c : cat) : Unit := m.do_close c

theorem Messages.open_eq (m : Messages cat α) (name : String) (loc : Locale α) :
    m.open name loc = m.do_open name loc := rfl

theorem Messages.get_eq (m : Messages cat α) (c : cat) (set msgid : Int) (dfault : List α) :
    m.get c set msgid dfault = m.do_get c set msgid dfault := rfl

theorem Messages.close_eq (m : Messages cat α) (c : cat) :
    m.close c = m.do_close c := rfl

/-! ## [locale.messages.virtuals]: virtual functions -/

/-- [locale.messages.general]/2, [locale.messages.virtuals]/3, /6: the
precondition of `do_get` and `do_close`: `cat` was obtained from `open()` with
some name and locale, and has not yet been closed. -/
def Messages.isOpen (m : Messages cat α) (c : cat) : Prop :=
  ∃ name loc, m.do_open name loc = some c

/-- [locale.messages.virtuals]/3: `do_get` is only specified for open catalogs. -/
def Messages.getPrecondition (m : Messages cat α) (c : cat) (_set _msgid : Int) (_dfault : List α) : Prop :=
  m.isOpen c

/-- [locale.messages.virtuals]/6: `do_close` is only specified for open catalogs. -/
def Messages.closePrecondition (m : Messages cat α) (c : cat) : Prop := m.isOpen c



/-- [locale.messages.virtuals]/2: `do_get` returns the message identified by
`set`, `msgid` and `dfault` according to an implementation-defined mapping, and
`dfault` if no such message can be found. -/
structure MessageTable (cat : Type) (α : Type) where
  /-- The implementation-defined mapping from `(cat, set, msgid)` to a message. -/
  lookup : cat → Int → Int → Option (List α)

/-- The reference `messages` facet for a mapping: `do_get` returns the looked-up
message or `dfault`. -/
def messagesRef (tbl : MessageTable cat α) : Messages cat α where
  do_open := fun _ _ => none
  do_get := fun c set msgid dfault => tbl.lookup c set msgid |>.getD dfault
  do_close := fun _ => ()

/-- [locale.messages.virtuals]/2: the looked-up message is returned when found. -/
theorem messagesRef_get_found (tbl : MessageTable cat α) (c : cat) (set msgid : Int) (dfault msg : List α)
    (h : tbl.lookup c set msgid = some msg) : (messagesRef tbl).get c set msgid dfault = msg := by
  simp [Messages.get, messagesRef, h]

/-- [locale.messages.virtuals]/2: `dfault` is returned when no such message can be found. -/
theorem messagesRef_get_default (tbl : MessageTable cat α) (c : cat) (set msgid : Int) (dfault : List α)
    (h : tbl.lookup c set msgid = none) : (messagesRef tbl).get c set msgid dfault = dfault := by
  simp [Messages.get, messagesRef, h]

/-! ## [locale.messages.byname]: class template `messages_byname` -/

/-- [locale.messages.byname]: `messages_byname<charT>` is a `messages<charT>`
constructed from a locale name ([locale.category]). -/
def messagesByName (cat : Type) (α : Type) (name : String) (data : String → Messages cat α) :
    Messages cat α := data name

/-- A catalog as the content of a message table: `do_open` yields the table
named `name` when one exists, `none` otherwise ([locale.messages.virtuals]/1). -/
def catalogByName (α : Type) (tables : List (String × List (Int × Int × List α)))
    (name : String) : Option (List (Int × Int × List α)) :=
  (tables.filterMap (fun (n, t) => if n = name then some t else none)).head?

def messagesByNameRef (α : Type) (tables : List (String × List (Int × Int × List α))) :
    Messages (List (Int × Int × List α)) α where
  do_open := fun name _ => catalogByName α tables name
  do_get := fun cat set msgid dfault =>
    (cat.filterMap (fun (s, i, m) => if s = set && i = msgid then some m else none)).head? |>.getD dfault
  do_close := fun _ => ()

#guard (messagesByNameRef Char [("msgs", [(1, 2, "hello".toList)])]).open "msgs" cIosBase.loc
  = some [(1, 2, "hello".toList)]
#guard (messagesByNameRef Char [("msgs", [(1, 2, "hello".toList)])]).open "other" cIosBase.loc = none
#guard (messagesByNameRef Char [("msgs", [(1, 2, "hello".toList)])]).get [(1, 2, "hello".toList)] 1 2
  "dfault".toList = "hello".toList
#guard (messagesByNameRef Char [("msgs", [(1, 2, "hello".toList)])]).get [(1, 2, "hello".toList)] 1 3
  "dfault".toList = "dfault".toList
#guard (messagesByNameRef Char [("msgs", [(1, 2, "hello".toList)])]).close [(1, 2, "hello".toList)] = ()

theorem messagesByNameRef_open_isOpen (tables : List (String × List (Int × Int × List α))) (name : String)
    (loc : Locale α) (c : List (Int × Int × List α)) (h : (messagesByNameRef α tables).do_open name loc = some c) :
    (messagesByNameRef α tables).isOpen c := ⟨name, loc, h⟩

end CppStd.Text.Part02
