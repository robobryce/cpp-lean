import CppStd.Core

/-!
# [memory.syn] Header `<memory>` synopsis, as data

Every declaration of the synopsis code block of [memory.syn] (draft lines
74–786), in order. The table is generated from the LaTeX source; one row per
declaration (one row per overload).
-/

namespace CppStd.Memory.Part01

/-- [memory.syn] The freestanding status a synopsis comment gives a
declaration ([freestanding.item]): no comment, `// freestanding`, or
`// freestanding-deleted`. -/
inductive Freestanding where
  | no | yes | deleted
  deriving Repr, DecidableEq

/-- [memory.syn] The kind of entity a synopsis declaration introduces. -/
inductive DeclKind where
  | class_ | classSpecialization | function | deletedFunction | variable | alias | concept
  deriving Repr, DecidableEq

/-- [memory.syn] One declaration of the `<memory>` synopsis: the subclause
the preceding `// see` comment refers to, the namespace inside `std`
(`""`, `"ranges"` or `"pmr"`), the declared name, its kind, whether it is a
template, its freestanding status and whether it is exposition-only. -/
structure SynopsisEntry where
  section_ : String
  ns : String
  name : String
  kind : DeclKind
  isTemplate : Bool
  freestanding : Freestanding
  expositionOnly : Bool
  deriving Repr, DecidableEq

/-- [memory.syn] Synopsis, first half (through the `uninitialized_fill`
family). -/
def synopsisA : List SynopsisEntry := [
  ⟨"pointer.traits", "", "pointer_traits", .class_, true, .yes, false⟩,
  ⟨"pointer.traits", "", "pointer_traits", .classSpecialization, true, .yes, false⟩,
  ⟨"pointer.conversion", "", "to_address", .function, true, .yes, false⟩,
  ⟨"pointer.conversion", "", "to_address", .function, true, .yes, false⟩,
  ⟨"ptr.align", "", "align", .function, false, .yes, false⟩,
  ⟨"ptr.align", "", "assume_aligned", .function, true, .yes, false⟩,
  ⟨"ptr.align", "", "is_sufficiently_aligned", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as_array", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as_array", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as_array", .function, true, .yes, false⟩,
  ⟨"obj.lifetime", "", "start_lifetime_as_array", .function, true, .yes, false⟩,
  ⟨"allocator.tag", "", "allocator_arg_t", .class_, false, .yes, false⟩,
  ⟨"allocator.tag", "", "allocator_arg", .variable, false, .yes, false⟩,
  ⟨"allocator.uses", "", "uses_allocator", .class_, true, .yes, false⟩,
  ⟨"allocator.uses.trait", "", "uses_allocator_v", .variable, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uses_allocator_construction_args", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "make_obj_using_allocator", .function, true, .yes, false⟩,
  ⟨"allocator.uses.construction", "", "uninitialized_construct_using_allocator", .function, true, .yes, false⟩,
  ⟨"allocator.traits", "", "allocator_traits", .class_, true, .yes, false⟩,
  ⟨"allocator.traits", "", "allocation_result", .class_, true, .yes, false⟩,
  ⟨"default.allocator", "", "allocator", .class_, true, .no, false⟩,
  ⟨"default.allocator", "", "operator==", .function, true, .no, false⟩,
  ⟨"specialized.addressof", "", "addressof", .function, true, .yes, false⟩,
  ⟨"specialized.addressof", "", "addressof", .deletedFunction, true, .yes, false⟩,
  ⟨"special.mem.concepts", "", "nothrow-input-iterator", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-forward-iterator", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-bidirectional-iterator", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-random-access-iterator", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-sentinel-for", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-sized-sentinel-for", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-input-range", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-forward-range", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-bidirectional-range", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-random-access-range", .concept, true, .no, true⟩,
  ⟨"special.mem.concepts", "", "nothrow-sized-random-access-range", .concept, true, .no, true⟩,
  ⟨"specialized.algorithms", "", "uninitialized_default_construct", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_default_construct", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_default_construct_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_default_construct_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_default_construct", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_default_construct", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_default_construct_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_default_construct", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_default_construct", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_default_construct_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_value_construct", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_value_construct", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_value_construct_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_value_construct_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_value_construct", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_value_construct", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_value_construct_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_value_construct", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_value_construct", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_value_construct_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_copy", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_copy", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_copy_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_copy_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy_result", .alias, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy_n_result", .alias, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_copy_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_move", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_move", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_move_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_move_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move_result", .alias, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move_n_result", .alias, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_move_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_fill", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_fill", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_fill_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "", "uninitialized_fill_n", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_fill", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_fill", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_fill_n", .function, true, .yes, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_fill", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_fill", .function, true, .deleted, false⟩,
  ⟨"specialized.algorithms", "ranges", "uninitialized_fill_n", .function, true, .deleted, false⟩ ]

/-- [memory.syn] Synopsis, second half (`construct_at` onwards). -/
def synopsisB : List SynopsisEntry := [
  ⟨"specialized.construct", "", "construct_at", .function, true, .yes, false⟩,
  ⟨"specialized.construct", "ranges", "construct_at", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "", "destroy_at", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "", "destroy", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "", "destroy", .function, true, .deleted, false⟩,
  ⟨"specialized.destroy", "", "destroy_n", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "", "destroy_n", .function, true, .deleted, false⟩,
  ⟨"specialized.destroy", "ranges", "destroy_at", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "ranges", "destroy", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "ranges", "destroy", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "ranges", "destroy_n", .function, true, .yes, false⟩,
  ⟨"specialized.destroy", "ranges", "destroy", .function, true, .deleted, false⟩,
  ⟨"specialized.destroy", "ranges", "destroy", .function, true, .deleted, false⟩,
  ⟨"specialized.destroy", "ranges", "destroy_n", .function, true, .deleted, false⟩,
  ⟨"ptrtag", "", "max_pointer_bits_available", .variable, false, .yes, false⟩,
  ⟨"ptrtag", "", "pointer_bits_available", .function, false, .yes, false⟩,
  ⟨"ptrtag", "", "bits-available", .variable, true, .no, true⟩,
  ⟨"ptrtag", "", "element-of", .alias, true, .no, true⟩,
  ⟨"ptrtag", "", "pointer_tag_pair", .class_, true, .yes, false⟩,
  ⟨"ptrtag", "", "tuple_size", .classSpecialization, true, .yes, false⟩,
  ⟨"ptrtag", "", "tuple_element", .classSpecialization, true, .yes, false⟩,
  ⟨"ptrtag", "", "tuple_element", .classSpecialization, true, .yes, false⟩,
  ⟨"ptrtag", "", "tuple_element", .classSpecialization, true, .yes, false⟩,
  ⟨"ptrtag", "", "tuple_element", .classSpecialization, true, .yes, false⟩,
  ⟨"ptrtag", "", "get", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "default_delete", .class_, true, .yes, false⟩,
  ⟨"unique.ptr", "", "default_delete", .classSpecialization, true, .yes, false⟩,
  ⟨"unique.ptr", "", "unique_ptr", .class_, true, .yes, false⟩,
  ⟨"unique.ptr", "", "unique_ptr", .classSpecialization, true, .yes, false⟩,
  ⟨"unique.ptr", "", "make_unique", .function, true, .no, false⟩,
  ⟨"unique.ptr", "", "make_unique", .function, true, .no, false⟩,
  ⟨"unique.ptr", "", "make_unique", .deletedFunction, true, .no, false⟩,
  ⟨"unique.ptr", "", "make_unique_for_overwrite", .function, true, .no, false⟩,
  ⟨"unique.ptr", "", "make_unique_for_overwrite", .function, true, .no, false⟩,
  ⟨"unique.ptr", "", "make_unique_for_overwrite", .deletedFunction, true, .no, false⟩,
  ⟨"unique.ptr", "", "swap", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator==", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator>", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<=", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator>=", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<=>", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator==", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator>", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator>", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<=", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<=", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator>=", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator>=", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<=>", .function, true, .yes, false⟩,
  ⟨"unique.ptr", "", "operator<<", .function, true, .no, false⟩,
  ⟨"util.smartptr.weak.bad", "", "bad_weak_ptr", .class_, false, .no, false⟩,
  ⟨"util.smartptr.shared", "", "shared_ptr", .class_, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "make_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "allocate_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "make_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "allocate_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "make_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "allocate_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "make_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "allocate_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "make_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "allocate_shared", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "make_shared_for_overwrite", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "allocate_shared_for_overwrite", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "make_shared_for_overwrite", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.create", "", "allocate_shared_for_overwrite", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cmp", "", "operator==", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cmp", "", "operator<=>", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cmp", "", "operator==", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cmp", "", "operator<=>", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.spec", "", "swap", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "static_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "static_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "dynamic_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "dynamic_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "const_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "const_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "reinterpret_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.cast", "", "reinterpret_pointer_cast", .function, true, .no, false⟩,
  ⟨"util.smartptr.getdeleter", "", "get_deleter", .function, true, .no, false⟩,
  ⟨"util.smartptr.shared.io", "", "operator<<", .function, true, .no, false⟩,
  ⟨"util.smartptr.weak", "", "weak_ptr", .class_, true, .no, false⟩,
  ⟨"util.smartptr.weak.spec", "", "swap", .function, true, .no, false⟩,
  ⟨"util.smartptr.ownerless", "", "owner_less", .class_, true, .no, false⟩,
  ⟨"util.smartptr.owner.hash", "", "owner_hash", .class_, false, .no, false⟩,
  ⟨"util.smartptr.owner.equal", "", "owner_equal", .class_, false, .no, false⟩,
  ⟨"util.smartptr.enab", "", "enable_shared_from_this", .class_, true, .no, false⟩,
  ⟨"util.smartptr.hash", "", "hash", .class_, true, .yes, false⟩,
  ⟨"util.smartptr.hash", "", "hash", .classSpecialization, true, .yes, false⟩,
  ⟨"util.smartptr.hash", "", "hash", .classSpecialization, true, .no, false⟩,
  ⟨"util.smartptr.atomic", "", "atomic", .class_, true, .yes, false⟩,
  ⟨"util.smartptr.atomic", "", "atomic", .classSpecialization, true, .no, false⟩,
  ⟨"util.smartptr.atomic", "", "atomic", .classSpecialization, true, .no, false⟩,
  ⟨"out.ptr.t", "", "out_ptr_t", .class_, true, .yes, false⟩,
  ⟨"out.ptr", "", "out_ptr", .function, true, .yes, false⟩,
  ⟨"inout.ptr.t", "", "inout_ptr_t", .class_, true, .yes, false⟩,
  ⟨"inout.ptr", "", "inout_ptr", .function, true, .yes, false⟩,
  ⟨"indirect", "", "indirect", .class_, true, .no, false⟩,
  ⟨"indirect.hash", "", "hash", .classSpecialization, true, .no, false⟩,
  ⟨"polymorphic", "", "polymorphic", .class_, true, .no, false⟩,
  ⟨"polymorphic", "pmr", "indirect", .alias, true, .no, false⟩,
  ⟨"polymorphic", "pmr", "polymorphic", .alias, true, .no, false⟩ ]

/-- [memory.syn] The complete synopsis of header `<memory>`. -/
def synopsis : List SynopsisEntry := synopsisA ++ synopsisB

/-- [memory.syn] The overloads declared under a given name in a given
namespace. -/
def overloads (ns name : String) : List SynopsisEntry :=
  synopsis.filter fun e => e.ns == ns && e.name == name

/-- [memory.syn] The subclauses the synopsis refers to, in order of first
appearance. -/
def synopsisSections : List String := (synopsis.map (·.section_)).eraseDups

#guard synopsis.length == 208
-- [memory.syn]/1: pointer traits come first, smart pointers and `indirect`/`polymorphic` last.
#guard synopsisSections.head? == some "pointer.traits"
#guard synopsisSections.getLast? == some "polymorphic"
#guard synopsisSections.length == 40
-- the four cv overloads of `start_lifetime_as` and of `start_lifetime_as_array`
#guard (overloads "" "start_lifetime_as").length == 4
#guard (overloads "" "start_lifetime_as_array").length == 4
-- ten overloads of `uses_allocator_construction_args`
#guard (overloads "" "uses_allocator_construction_args").length == 10
-- `addressof(const T&&)` is deleted
#guard (overloads "" "addressof").map (·.kind) == [.function, .deletedFunction]
-- every parallel-algorithm overload (and nothing else) is freestanding-deleted
#guard (synopsis.filter (·.freestanding == .deleted)).length == 30
#guard (synopsis.filter (·.freestanding == .deleted)).all
  (fun e => e.section_ == "specialized.algorithms" || e.section_ == "specialized.destroy")
-- the default allocator and `shared_ptr` are not freestanding; `allocator_traits` is
#guard (overloads "" "allocator").all (·.freestanding == .no)
#guard (overloads "" "shared_ptr").all (·.freestanding == .no)
#guard (overloads "" "allocator_traits").all (·.freestanding == .yes)
-- exposition-only declarations: the 11 nothrow concepts, bits-available, element-of
#guard (synopsis.filter (·.expositionOnly)).length == 13

/-- [memory.syn]/1: the class templates the summary paragraph names
explicitly: `pointer_tag_pair` and the smart-pointer templates of
[smartptr]. -/
def summaryNamedTemplates : List String :=
  ["pointer_tag_pair", "unique_ptr", "shared_ptr", "weak_ptr", "out_ptr_t", "inout_ptr_t"]

/-- [memory.syn]/1: the range of subclauses the summary gives for the
pointer/allocator/uninitialized-memory facilities:
[pointer.traits]–[specialized.addressof] and [specialized.algorithms]. -/
def summaryFacilitySections : List String :=
  (synopsisSections.takeWhile (· != "specialized.algorithms")) ++ ["specialized.algorithms"]

-- [memory.syn]/1: each named template is declared by the synopsis as a class template.
#guard summaryNamedTemplates.all fun n =>
  (overloads "" n).any fun e => e.kind == .class_ && e.isTemplate
-- [memory.syn]/1: [pointer.traits] … [specialized.addressof], then [specialized.algorithms].
#guard summaryFacilitySections.head? == some "pointer.traits"
#guard summaryFacilitySections.contains "specialized.addressof"
#guard !summaryFacilitySections.contains "ptrtag.pair"

end CppStd.Memory.Part01
