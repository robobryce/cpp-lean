import CppStd.Core

/-!
# [version.syn] Header `<version>` synopsis: the macro tables

Data transcribed from the synopsis of [version.syn]/2 (295 macros) and
[version.syn]/3 (19 macros); the rules of the paragraphs are in
`CppStd.Support.Part01.Version`.
-/

set_option maxRecDepth 10000

namespace CppStd.Support.Part01

/-- Value of a feature-test macro: an integer literal, or "see below"
(defined by a later paragraph of [version.syn]). -/
inductive MacroValue where
  | intLit (value : Nat)
  | seeBelow
  deriving Repr, DecidableEq, Inhabited

/-- One `#define` of the `<version>` synopsis: the macro name, its value,
whether the comment says "freestanding", and the headers listed in "also in"
([version.syn]/2). -/
structure FeatureMacro where
  name : String
  value : MacroValue
  freestanding : Bool
  alsoIn : List String
  deriving Repr, DecidableEq, Inhabited

/-- [version.syn]/2: whether macro `m` is also defined after inclusion of
header `h`, i.e. `h` is among the headers listed in its comment. -/
def FeatureMacro.definedAfterInclusion (m : FeatureMacro) (h : String) : Prop :=
  h ∈ m.alsoIn

/-- The feature-test macros of the `<version>` synopsis ([version.syn]/2):
name, value, "freestanding" marker and the headers of the "also in" comment. -/
def featureTestMacros : List FeatureMacro :=
  (FeatureMacro.mk "cpp_lib_adaptor_iterator_pair_constructor" (MacroValue.intLit 202106) false ["stack", "queue"]) ::
  (FeatureMacro.mk "cpp_lib_addressof_constexpr" (MacroValue.intLit 201603) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_algorithm_default_value_type" (MacroValue.intLit 202603) false ["algorithm", "ranges", "string", "deque", "list", "forward_list", "vector", "memory"]) ::
  (FeatureMacro.mk "cpp_lib_algorithm_iterator_requirements" (MacroValue.intLit 202207) false ["algorithm", "numeric", "memory"]) ::
  (FeatureMacro.mk "cpp_lib_aligned_accessor" (MacroValue.intLit 202411) true ["mdspan"]) ::
  (FeatureMacro.mk "cpp_lib_allocate_at_least" (MacroValue.intLit 202302) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_allocator_traits_is_always_equal" (MacroValue.intLit 201411) true ["memory", "scoped_allocator", "string", "deque", "forward_list", "list", "vector", "map", "set", "unordered_map", "unordered_set"]) ::
  (FeatureMacro.mk "cpp_lib_any" (MacroValue.intLit 201606) false ["any"]) ::
  (FeatureMacro.mk "cpp_lib_apply" (MacroValue.intLit 202603) true ["tuple", "type_traits", "meta"]) ::
  (FeatureMacro.mk "cpp_lib_array_constexpr" (MacroValue.intLit 201811) true ["iterator", "array"]) ::
  (FeatureMacro.mk "cpp_lib_as_const" (MacroValue.intLit 201510) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_associative_heterogeneous_erasure" (MacroValue.intLit 202110) false ["map", "set", "unordered_map", "unordered_set"]) ::
  (FeatureMacro.mk "cpp_lib_associative_heterogeneous_insertion" (MacroValue.intLit 202306) false ["map", "set", "unordered_map", "unordered_set"]) ::
  (FeatureMacro.mk "cpp_lib_assume_aligned" (MacroValue.intLit 201811) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_flag_test" (MacroValue.intLit 201907) true ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_float" (MacroValue.intLit 201711) true ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_is_always_lock_free" (MacroValue.intLit 201603) true ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_lock_free_type_aliases" (MacroValue.intLit 201907) false ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_min_max" (MacroValue.intLit 202506) true ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_reductions" (MacroValue.intLit 202506) true ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_ref" (MacroValue.intLit 202603) true ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_shared_ptr" (MacroValue.intLit 201711) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_value_initialization" (MacroValue.intLit 201911) true ["atomic", "memory"]) ::
  (FeatureMacro.mk "cpp_lib_atomic_wait" (MacroValue.intLit 201907) true ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_barrier" (MacroValue.intLit 202302) false ["barrier"]) ::
  (FeatureMacro.mk "cpp_lib_bind_back" (MacroValue.intLit 202306) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_bind_front" (MacroValue.intLit 202306) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_bit_cast" (MacroValue.intLit 201806) true ["bit"]) ::
  (FeatureMacro.mk "cpp_lib_bitops" (MacroValue.intLit 202607) true ["bit"]) ::
  (FeatureMacro.mk "cpp_lib_bitset" (MacroValue.intLit 202306) false ["bitset"]) ::
  (FeatureMacro.mk "cpp_lib_bool_constant" (MacroValue.intLit 201505) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_bounded_array_traits" (MacroValue.intLit 201902) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_boyer_moore_searcher" (MacroValue.intLit 201603) false ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_byte" (MacroValue.intLit 201603) true ["cstddef"]) ::
  (FeatureMacro.mk "cpp_lib_byteswap" (MacroValue.intLit 202110) true ["bit"]) ::
  (FeatureMacro.mk "cpp_lib_char8_t" (MacroValue.intLit 201907) true ["atomic", "filesystem", "iosfwd", "istream", "limits", "locale", "ostream", "string", "string_view"]) ::
  (FeatureMacro.mk "cpp_lib_chrono" (MacroValue.intLit 202306) false ["chrono"]) ::
  (FeatureMacro.mk "cpp_lib_chrono_udls" (MacroValue.intLit 201304) false ["chrono"]) ::
  (FeatureMacro.mk "cpp_lib_clamp" (MacroValue.intLit 201603) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_common_reference" (MacroValue.intLit 202302) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_common_reference_wrapper" (MacroValue.intLit 202302) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_complex_udls" (MacroValue.intLit 201309) false ["complex"]) ::
  (FeatureMacro.mk "cpp_lib_concepts" (MacroValue.intLit 202207) true ["concepts", "compare"]) ::
  (FeatureMacro.mk "cpp_lib_constant_wrapper" (MacroValue.intLit 202606) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_algorithms" (MacroValue.intLit 202306) false ["algorithm", "utility"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_atomic" (MacroValue.intLit 202411) false ["atomic"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_bitset" (MacroValue.intLit 202207) false ["bitset"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_charconv" (MacroValue.intLit 202207) true ["charconv"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_cmath" (MacroValue.intLit 202306) false ["cmath", "cstdlib"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_complex" (MacroValue.intLit 202306) false ["complex"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_deque" (MacroValue.intLit 202502) false ["deque"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_dynamic_alloc" (MacroValue.intLit 201907) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_exceptions" (MacroValue.intLit 202502) false ["exception", "stdexcept", "expected", "optional", "variant", "format"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_flat_map" (MacroValue.intLit 202502) false ["flat_map"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_flat_set" (MacroValue.intLit 202502) false ["flat_set"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_format" (MacroValue.intLit 202511) false ["format"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_forward_list" (MacroValue.intLit 202502) false ["forward_list"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_functional" (MacroValue.intLit 201907) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_inplace_vector" (MacroValue.intLit 202502) false ["inplace_vector"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_iterator" (MacroValue.intLit 201811) true ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_list" (MacroValue.intLit 202502) false ["list"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_map" (MacroValue.intLit 202502) false ["map"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_memory" (MacroValue.intLit 202506) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_new" (MacroValue.intLit 202406) true ["new"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_numeric" (MacroValue.intLit 201911) true ["numeric"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_queue" (MacroValue.intLit 202502) false ["queue"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_set" (MacroValue.intLit 202502) false ["set"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_stack" (MacroValue.intLit 202502) false ["stack"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_string" (MacroValue.intLit 202511) false ["string"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_string_view" (MacroValue.intLit 201811) false ["string_view"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_tuple" (MacroValue.intLit 201811) true ["tuple"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_typeinfo" (MacroValue.intLit 202106) true ["typeinfo"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_unordered_map" (MacroValue.intLit 202502) false ["unordered_map"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_unordered_set" (MacroValue.intLit 202502) false ["unordered_set"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_utility" (MacroValue.intLit 201811) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_constexpr_vector" (MacroValue.intLit 201907) false ["vector"]) ::
  (FeatureMacro.mk "cpp_lib_constrained_equality" (MacroValue.intLit 202411) true ["utility", "tuple", "optional", "variant", "expected"]) ::
  (FeatureMacro.mk "cpp_lib_containers_ranges" (MacroValue.intLit 202202) false ["vector", "list", "forward_list", "map", "set", "unordered_map", "unordered_set", "deque", "queue", "stack", "string"]) ::
  (FeatureMacro.mk "cpp_lib_contracts" (MacroValue.intLit 202611) true ["contracts"]) ::
  (FeatureMacro.mk "cpp_lib_copyable_function" (MacroValue.intLit 202306) false ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_coroutine" (MacroValue.intLit 201902) true ["coroutine"]) ::
  (FeatureMacro.mk "cpp_lib_counting_scope" (MacroValue.intLit 202506) false ["execution"]) ::
  (FeatureMacro.mk "cpp_lib_debugging" (MacroValue.intLit 202403) true ["debugging"]) ::
  (FeatureMacro.mk "cpp_lib_define_static" (MacroValue.intLit 202506) true ["meta"]) ::
  (FeatureMacro.mk "cpp_lib_destroying_delete" (MacroValue.intLit 201806) true ["new"]) ::
  (FeatureMacro.mk "cpp_lib_enable_shared_from_this" (MacroValue.intLit 201603) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_endian" (MacroValue.intLit 201907) true ["bit"]) ::
  (FeatureMacro.mk "cpp_lib_erase_if" (MacroValue.intLit 202002) false ["string", "deque", "forward_list", "list", "vector", "map", "set", "unordered_map", "unordered_set"]) ::
  (FeatureMacro.mk "cpp_lib_exception_ptr_cast" (MacroValue.intLit 202603) false ["exception"]) ::
  (FeatureMacro.mk "cpp_lib_exchange_function" (MacroValue.intLit 201304) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_execution" (MacroValue.intLit 201902) false ["execution"]) ::
  (FeatureMacro.mk "cpp_lib_expected" (MacroValue.intLit 202606) false ["expected"]) ::
  (FeatureMacro.mk "cpp_lib_filesystem" (MacroValue.intLit 201703) false ["filesystem"]) ::
  (FeatureMacro.mk "cpp_lib_flat_map" (MacroValue.intLit 202511) false ["flat_map"]) ::
  (FeatureMacro.mk "cpp_lib_flat_set" (MacroValue.intLit 202511) false ["flat_set"]) ::
  (FeatureMacro.mk "cpp_lib_format" (MacroValue.intLit 202603) false ["format"]) ::
  (FeatureMacro.mk "cpp_lib_format_path" (MacroValue.intLit 202506) false ["filesystem"]) ::
  (FeatureMacro.mk "cpp_lib_format_ranges" (MacroValue.intLit 202207) false ["format"]) ::
  (FeatureMacro.mk "cpp_lib_format_uchar" (MacroValue.intLit 202311) false ["format"]) ::
  (FeatureMacro.mk "cpp_lib_formatters" (MacroValue.intLit 202302) false ["stacktrace", "thread"]) ::
  (FeatureMacro.mk "cpp_lib_forward_like" (MacroValue.intLit 202207) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_algorithm" (MacroValue.intLit 202502) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_array" (MacroValue.intLit 202311) true ["array"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_char_traits" (MacroValue.intLit 202306) true ["string"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_charconv" (MacroValue.intLit 202306) true ["charconv"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_cstdlib" (MacroValue.intLit 202306) true ["cstdlib", "cmath"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_cstring" (MacroValue.intLit 202311) true ["cstring"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_cwchar" (MacroValue.intLit 202306) true ["cwchar"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_errc" (MacroValue.intLit 202306) true ["cerrno", "system_error"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_execution" (MacroValue.intLit 202502) true ["execution"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_expected" (MacroValue.intLit 202311) true ["expected"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_feature_test_macros" (MacroValue.intLit 202306) true []) ::
  (FeatureMacro.mk "cpp_lib_freestanding_functional" (MacroValue.intLit 202306) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_iterator" (MacroValue.intLit 202306) true ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_mdspan" (MacroValue.intLit 202311) true ["mdspan"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_memory" (MacroValue.intLit 202502) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_numeric" (MacroValue.intLit 202502) true ["numeric"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_operator_new" (MacroValue.seeBelow) true ["new"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_optional" (MacroValue.intLit 202506) true ["optional"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_random" (MacroValue.intLit 202502) true ["random"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_ranges" (MacroValue.intLit 202306) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_ratio" (MacroValue.intLit 202306) true ["ratio"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_string_view" (MacroValue.intLit 202311) true ["string_view"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_tuple" (MacroValue.intLit 202306) true ["tuple"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_utility" (MacroValue.intLit 202306) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_freestanding_variant" (MacroValue.intLit 202311) true ["variant"]) ::
  (FeatureMacro.mk "cpp_lib_fstream_native_handle" (MacroValue.intLit 202306) false ["fstream"]) ::
  (FeatureMacro.mk "cpp_lib_function_ref" (MacroValue.intLit 202604) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_gcd_lcm" (MacroValue.intLit 201606) true ["numeric"]) ::
  (FeatureMacro.mk "cpp_lib_generator" (MacroValue.intLit 202207) false ["generator"]) ::
  (FeatureMacro.mk "cpp_lib_generic_associative_lookup" (MacroValue.intLit 201304) false ["map", "set"]) ::
  (FeatureMacro.mk "cpp_lib_generic_unordered_lookup" (MacroValue.intLit 201811) false ["unordered_map", "unordered_set"]) ::
  (FeatureMacro.mk "cpp_lib_hardware_interference_size" (MacroValue.intLit 201703) true ["new"]) ::
  (FeatureMacro.mk "cpp_lib_has_unique_object_representations" (MacroValue.intLit 201606) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_hazard_pointer" (MacroValue.intLit 202606) false ["hazard_pointer"]) ::
  (FeatureMacro.mk "cpp_lib_hive" (MacroValue.intLit 202502) false ["hive"]) ::
  (FeatureMacro.mk "cpp_lib_hypot" (MacroValue.intLit 201603) false ["cmath"]) ::
  (FeatureMacro.mk "cpp_lib_incomplete_container_elements" (MacroValue.intLit 201505) false ["forward_list", "list", "vector"]) ::
  (FeatureMacro.mk "cpp_lib_indirect" (MacroValue.intLit 202502) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_initializer_list" (MacroValue.intLit 202511) true ["initializer_list"]) ::
  (FeatureMacro.mk "cpp_lib_inplace_vector" (MacroValue.intLit 202603) false ["inplace_vector"]) ::
  (FeatureMacro.mk "cpp_lib_int_pow2" (MacroValue.intLit 202002) true ["bit"]) ::
  (FeatureMacro.mk "cpp_lib_integer_comparison_functions" (MacroValue.intLit 202002) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_integer_sequence" (MacroValue.intLit 202511) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_integral_constant_callable" (MacroValue.intLit 201304) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_interpolate" (MacroValue.intLit 201902) false ["cmath", "numeric"]) ::
  (FeatureMacro.mk "cpp_lib_invoke" (MacroValue.intLit 201411) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_invoke_r" (MacroValue.intLit 202106) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_ios_noreplace" (MacroValue.intLit 202207) false ["ios"]) ::
  (FeatureMacro.mk "cpp_lib_is_aggregate" (MacroValue.intLit 201703) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_constant_evaluated" (MacroValue.intLit 201811) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_final" (MacroValue.intLit 201402) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_implicit_lifetime" (MacroValue.intLit 202302) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_invocable" (MacroValue.intLit 201703) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_layout_compatible" (MacroValue.intLit 201907) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_nothrow_convertible" (MacroValue.intLit 201806) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_null_pointer" (MacroValue.intLit 201309) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_pointer_interconvertible" (MacroValue.intLit 201907) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_scoped_enum" (MacroValue.intLit 202011) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_structural" (MacroValue.intLit 202603) true ["meta", "type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_sufficiently_aligned" (MacroValue.intLit 202411) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_is_swappable" (MacroValue.intLit 201603) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_virtual_base_of" (MacroValue.intLit 202406) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_is_within_lifetime" (MacroValue.intLit 202603) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_jthread" (MacroValue.intLit 201911) false ["stop_token", "thread"]) ::
  (FeatureMacro.mk "cpp_lib_latch" (MacroValue.intLit 201907) false ["latch"]) ::
  (FeatureMacro.mk "cpp_lib_launder" (MacroValue.intLit 201606) true ["new"]) ::
  (FeatureMacro.mk "cpp_lib_linalg" (MacroValue.intLit 202511) false ["linalg"]) ::
  (FeatureMacro.mk "cpp_lib_list_remove_return_type" (MacroValue.intLit 201806) false ["forward_list", "list"]) ::
  (FeatureMacro.mk "cpp_lib_logical_traits" (MacroValue.intLit 201510) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_make_from_tuple" (MacroValue.intLit 201606) true ["tuple"]) ::
  (FeatureMacro.mk "cpp_lib_make_reverse_iterator" (MacroValue.intLit 201402) true ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_make_unique" (MacroValue.intLit 201304) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_map_lookup" (MacroValue.intLit 202606) false ["map", "unordered_map", "flat_map"]) ::
  (FeatureMacro.mk "cpp_lib_map_try_emplace" (MacroValue.intLit 201411) false ["map"]) ::
  (FeatureMacro.mk "cpp_lib_math_constants" (MacroValue.intLit 201907) false ["numbers"]) ::
  (FeatureMacro.mk "cpp_lib_math_special_functions" (MacroValue.intLit 201603) false ["cmath"]) ::
  (FeatureMacro.mk "cpp_lib_mdspan" (MacroValue.intLit 202406) true ["mdspan"]) ::
  (FeatureMacro.mk "cpp_lib_mdspan_copy" (MacroValue.intLit 202606) false ["mdspan"]) ::
  (FeatureMacro.mk "cpp_lib_memory_resource" (MacroValue.intLit 201603) false ["memory_resource"]) ::
  (FeatureMacro.mk "cpp_lib_modules" (MacroValue.intLit 202207) true []) ::
  (FeatureMacro.mk "cpp_lib_move_iterator_concept" (MacroValue.intLit 202207) true ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_move_only_function" (MacroValue.intLit 202110) false ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_node_extract" (MacroValue.intLit 201606) false ["map", "set", "unordered_map", "unordered_set"]) ::
  (FeatureMacro.mk "cpp_lib_nonmember_container_access" (MacroValue.intLit 201411) true ["array", "deque", "forward_list", "iterator", "list", "map", "regex", "set", "string", "unordered_map", "unordered_set", "vector"]) ::
  (FeatureMacro.mk "cpp_lib_not_fn" (MacroValue.intLit 202306) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_null_iterators" (MacroValue.intLit 201304) true ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_observable_checkpoint" (MacroValue.intLit 202506) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_optional" (MacroValue.intLit 202506) false ["optional"]) ::
  (FeatureMacro.mk "cpp_lib_optional_range_support" (MacroValue.intLit 202406) true ["optional"]) ::
  (FeatureMacro.mk "cpp_lib_out_ptr" (MacroValue.intLit 202311) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_parallel_algorithm" (MacroValue.intLit 202506) false ["algorithm", "numeric", "memory"]) ::
  (FeatureMacro.mk "cpp_lib_parallel_scheduler" (MacroValue.intLit 202506) false ["execution"]) ::
  (FeatureMacro.mk "cpp_lib_philox_engine" (MacroValue.intLit 202406) false ["random"]) ::
  (FeatureMacro.mk "cpp_lib_pointer_tag_pair" (MacroValue.intLit 202606) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_polymorphic" (MacroValue.intLit 202502) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_polymorphic_allocator" (MacroValue.intLit 201902) false ["memory_resource"]) ::
  (FeatureMacro.mk "cpp_lib_print" (MacroValue.intLit 202406) false ["print", "ostream"]) ::
  (FeatureMacro.mk "cpp_lib_quoted_string_io" (MacroValue.intLit 201304) false ["iomanip"]) ::
  (FeatureMacro.mk "cpp_lib_ranges" (MacroValue.intLit 202406) false ["algorithm", "functional", "iterator", "memory", "ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_as_const" (MacroValue.intLit 202311) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_as_input" (MacroValue.intLit 202502) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_as_rvalue" (MacroValue.intLit 202207) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_cache_latest" (MacroValue.intLit 202411) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_cartesian_product" (MacroValue.intLit 202207) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_chunk" (MacroValue.intLit 202202) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_chunk_by" (MacroValue.intLit 202202) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_concat" (MacroValue.intLit 202403) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_contains" (MacroValue.intLit 202207) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_enumerate" (MacroValue.intLit 202302) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_filter" (MacroValue.intLit 202603) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_find_last" (MacroValue.intLit 202207) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_fold" (MacroValue.intLit 202207) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_generate_random" (MacroValue.intLit 202403) false ["random"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_indices" (MacroValue.intLit 202506) false ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_iota" (MacroValue.intLit 202202) true ["numeric"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_join_with" (MacroValue.intLit 202202) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_repeat" (MacroValue.intLit 202207) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_reserve_hint" (MacroValue.intLit 202502) false ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_slide" (MacroValue.intLit 202202) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_starts_ends_with" (MacroValue.intLit 202106) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_stride" (MacroValue.intLit 202207) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_to_container" (MacroValue.intLit 202202) true ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_ranges_zip" (MacroValue.intLit 202110) true ["ranges", "tuple", "utility"]) ::
  (FeatureMacro.mk "cpp_lib_ratio" (MacroValue.intLit 202306) true ["ratio"]) ::
  (FeatureMacro.mk "cpp_lib_raw_memory_algorithms" (MacroValue.intLit 202411) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_rcu" (MacroValue.intLit 202306) false ["rcu"]) ::
  (FeatureMacro.mk "cpp_lib_reference_from_temporary" (MacroValue.intLit 202202) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_reference_wrapper" (MacroValue.intLit 202403) true ["functional"]) ::
  (FeatureMacro.mk "cpp_lib_reflection" (MacroValue.intLit 202603) false ["meta"]) ::
  (FeatureMacro.mk "cpp_lib_remove_cvref" (MacroValue.intLit 201711) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_replaceable_contract_violation_handler" (MacroValue.seeBelow) true ["contracts"]) ::
  (FeatureMacro.mk "cpp_lib_result_of_sfinae" (MacroValue.intLit 201210) true ["functional", "type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_robust_nonmodifying_seq_ops" (MacroValue.intLit 201304) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_sample" (MacroValue.intLit 201603) true ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_saturation_arithmetic" (MacroValue.intLit 202603) true ["numeric"]) ::
  (FeatureMacro.mk "cpp_lib_scoped_lock" (MacroValue.intLit 201703) false ["mutex"]) ::
  (FeatureMacro.mk "cpp_lib_semaphore" (MacroValue.intLit 201907) false ["semaphore"]) ::
  (FeatureMacro.mk "cpp_lib_senders" (MacroValue.intLit 202506) false ["execution"]) ::
  (FeatureMacro.mk "cpp_lib_shared_mutex" (MacroValue.intLit 201505) false ["shared_mutex"]) ::
  (FeatureMacro.mk "cpp_lib_shared_ptr_arrays" (MacroValue.intLit 201707) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_shared_ptr_weak_type" (MacroValue.intLit 201606) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_shared_timed_mutex" (MacroValue.intLit 201402) false ["shared_mutex"]) ::
  (FeatureMacro.mk "cpp_lib_shift" (MacroValue.intLit 202202) false ["algorithm"]) ::
  (FeatureMacro.mk "cpp_lib_simd" (MacroValue.intLit 202606) false ["simd"]) ::
  (FeatureMacro.mk "cpp_lib_simd_bitops" (MacroValue.intLit 202607) false ["simd"]) ::
  (FeatureMacro.mk "cpp_lib_simd_complex" (MacroValue.intLit 202502) false ["simd"]) ::
  (FeatureMacro.mk "cpp_lib_simd_permutations" (MacroValue.intLit 202506) false ["simd"]) ::
  (FeatureMacro.mk "cpp_lib_smart_ptr_for_overwrite" (MacroValue.intLit 202002) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_smart_ptr_owner_equality" (MacroValue.intLit 202306) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_source_location" (MacroValue.intLit 201907) true ["source_location"]) ::
  (FeatureMacro.mk "cpp_lib_span" (MacroValue.intLit 202311) true ["span"]) ::
  (FeatureMacro.mk "cpp_lib_spanstream" (MacroValue.intLit 202106) false ["iosfwd", "spanstream"]) ::
  (FeatureMacro.mk "cpp_lib_ssize" (MacroValue.intLit 201902) true ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_sstream_from_string_view" (MacroValue.intLit 202306) false ["sstream"]) ::
  (FeatureMacro.mk "cpp_lib_stacktrace" (MacroValue.intLit 202011) false ["stacktrace"]) ::
  (FeatureMacro.mk "cpp_lib_start_lifetime" (MacroValue.intLit 202603) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_start_lifetime_as" (MacroValue.intLit 202207) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_starts_ends_with" (MacroValue.intLit 201711) false ["string", "string_view"]) ::
  (FeatureMacro.mk "cpp_lib_stdatomic_h" (MacroValue.intLit 202011) false ["stdatomic.h"]) ::
  (FeatureMacro.mk "cpp_lib_stdbit_h" (MacroValue.intLit 202603) false ["stdbit.h"]) ::
  (FeatureMacro.mk "cpp_lib_stdckdint_h" (MacroValue.intLit 202603) false ["stdckdint.h"]) ::
  (FeatureMacro.mk "cpp_lib_string_contains" (MacroValue.intLit 202011) false ["string", "string_view"]) ::
  (FeatureMacro.mk "cpp_lib_string_resize_and_overwrite" (MacroValue.intLit 202110) false ["string"]) ::
  (FeatureMacro.mk "cpp_lib_string_subview" (MacroValue.intLit 202506) false ["string", "string_view"]) ::
  (FeatureMacro.mk "cpp_lib_string_udls" (MacroValue.intLit 201304) false ["string"]) ::
  (FeatureMacro.mk "cpp_lib_string_view" (MacroValue.intLit 202403) false ["string", "string_view"]) ::
  (FeatureMacro.mk "cpp_lib_structural_types" (MacroValue.intLit 202611) true ["string_view", "span", "tuple", "variant", "optional"]) ::
  (FeatureMacro.mk "cpp_lib_submdspan" (MacroValue.intLit 202603) true ["mdspan"]) ::
  (FeatureMacro.mk "cpp_lib_syncbuf" (MacroValue.intLit 201803) false ["iosfwd", "syncstream"]) ::
  (FeatureMacro.mk "cpp_lib_task" (MacroValue.intLit 202506) false ["execution"]) ::
  (FeatureMacro.mk "cpp_lib_text_encoding" (MacroValue.intLit 202306) false ["text_encoding"]) ::
  (FeatureMacro.mk "cpp_lib_thread_attributes" (MacroValue.intLit 202606) false ["thread"]) ::
  (FeatureMacro.mk "cpp_lib_three_way_comparison" (MacroValue.intLit 201907) true ["compare"]) ::
  (FeatureMacro.mk "cpp_lib_to_address" (MacroValue.intLit 201711) true ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_to_array" (MacroValue.intLit 201907) true ["array"]) ::
  (FeatureMacro.mk "cpp_lib_to_chars" (MacroValue.intLit 202606) false ["charconv"]) ::
  (FeatureMacro.mk "cpp_lib_to_string" (MacroValue.intLit 202306) false ["string"]) ::
  (FeatureMacro.mk "cpp_lib_to_underlying" (MacroValue.intLit 202102) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_transformation_trait_aliases" (MacroValue.intLit 201304) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_transparent_operators" (MacroValue.intLit 201510) true ["memory", "functional"]) ::
  (FeatureMacro.mk "cpp_lib_tuple_element_t" (MacroValue.intLit 201402) true ["tuple"]) ::
  (FeatureMacro.mk "cpp_lib_tuple_like" (MacroValue.intLit 202311) false ["utility", "tuple", "map", "unordered_map"]) ::
  (FeatureMacro.mk "cpp_lib_tuples_by_type" (MacroValue.intLit 201304) true ["utility", "tuple"]) ::
  (FeatureMacro.mk "cpp_lib_type_identity" (MacroValue.intLit 201806) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_type_order" (MacroValue.intLit 202506) false ["compare"]) ::
  (FeatureMacro.mk "cpp_lib_type_trait_variable_templates" (MacroValue.intLit 201510) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_uncaught_exceptions" (MacroValue.intLit 201411) true ["exception"]) ::
  (FeatureMacro.mk "cpp_lib_unordered_map_try_emplace" (MacroValue.intLit 201411) false ["unordered_map"]) ::
  (FeatureMacro.mk "cpp_lib_unreachable" (MacroValue.intLit 202202) true ["utility"]) ::
  (FeatureMacro.mk "cpp_lib_unwrap_ref" (MacroValue.intLit 201811) true ["type_traits"]) ::
  (FeatureMacro.mk "cpp_lib_valarray" (MacroValue.intLit 202511) false ["valarray"]) ::
  (FeatureMacro.mk "cpp_lib_variant" (MacroValue.intLit 202306) false ["variant"]) ::
  (FeatureMacro.mk "cpp_lib_view_interface" (MacroValue.intLit 202606) false ["ranges"]) ::
  (FeatureMacro.mk "cpp_lib_void_t" (MacroValue.intLit 201411) true ["type_traits"]) :: []

/-- The macros additionally defined in a hardened implementation ([version.syn]/3). -/
def hardenedMacros : List FeatureMacro :=
  (FeatureMacro.mk "cpp_lib_hardened_array" (MacroValue.intLit 202502) false ["array"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_basic_stacktrace" (MacroValue.intLit 202506) false ["stacktrace"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_basic_string" (MacroValue.intLit 202502) false ["string"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_basic_string_view" (MacroValue.intLit 202502) false ["string_view"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_bitset" (MacroValue.intLit 202502) false ["bitset"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_common_iterator" (MacroValue.intLit 202506) false ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_counted_iterator" (MacroValue.intLit 202506) false ["iterator"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_deque" (MacroValue.intLit 202502) false ["deque"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_expected" (MacroValue.intLit 202502) false ["expected"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_forward_list" (MacroValue.intLit 202502) false ["forward_list"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_inplace_vector" (MacroValue.intLit 202502) false ["inplace_vector"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_list" (MacroValue.intLit 202502) false ["list"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_mdspan" (MacroValue.intLit 202502) false ["mdspan"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_optional" (MacroValue.intLit 202502) false ["optional"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_shared_ptr_array" (MacroValue.intLit 202506) false ["memory"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_span" (MacroValue.intLit 202502) false ["span"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_valarray" (MacroValue.intLit 202502) false ["valarray"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_vector" (MacroValue.intLit 202502) false ["vector"]) ::
  (FeatureMacro.mk "cpp_lib_hardened_view_interface" (MacroValue.intLit 202506) false ["ranges"]) :: []
end CppStd.Support.Part01
