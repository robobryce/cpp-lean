/-
Copyright (c) 2026 the CppStd project. See CONTRIBUTING.md for terms of use.
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
/-
Predefined macro names ([cpp.predefined]).
-/
import CppStd.Preprocessor.Part01.Cond

namespace CppStd.Preprocessor.Part01

/-! ### Predefined macro names ([cpp.predefined]) -/

/-- The value of `__cplusplus`. -/
def cppVersion : String := "202603L"

/-- Table [cpp.predefined.ft]: the feature-test macros. -/
def featureTestMacros : List (String × String) :=
  [("cpp_0o_octals", "202611L"), ("cpp_aggregate_bases", "201603L"), ("cpp_aggregate_nsdmi", "201304L"),
   ("cpp_aggregate_paren_init", "201902L"), ("cpp_alias_templates", "200704L"), ("cpp_aligned_new", "201606L"),
   ("cpp_attributes", "200809L"), ("cpp_auto_cast", "202110L"), ("cpp_binary_literals", "201304L"),
   ("cpp_break_label", "202611L"), ("cpp_capture_star_this", "201603L"), ("cpp_char8_t", "202207L"),
   ("cpp_concepts", "202606L"), ("cpp_conditional_explicit", "201806L"), ("cpp_consteval", "202606L"),
   ("cpp_constexpr", "202406L"), ("cpp_constexpr_dynamic_alloc", "201907L"), ("cpp_constexpr_exceptions", "202411L"),
   ("cpp_constexpr_in_decltype", "201711L"), ("cpp_constexpr_virtual_inheritance", "202506L"), ("cpp_constinit", "201907L"),
   ("cpp_contracts", "202612L"), ("cpp_decltype", "200707L"), ("cpp_decltype_auto", "201304L"),
   ("cpp_deduction_guides", "202207L"), ("cpp_delegating_constructors", "200604L"), ("cpp_deleted_function", "202403L"),
   ("cpp_designated_initializers", "202606L"), ("cpp_enumerator_attributes", "201411L"), ("cpp_expansion_statements", "202506L"),
   ("cpp_explicit_this_parameter", "202110L"), ("cpp_fold_expressions", "201603L"), ("cpp_generic_lambdas", "201707L"),
   ("cpp_guaranteed_copy_elision", "201606L"), ("cpp_hex_float", "201603L"), ("cpp_if_consteval", "202106L"),
   ("cpp_if_constexpr", "201606L"), ("cpp_impl_coroutine", "202606L"), ("cpp_impl_destroying_delete", "201806L"),
   ("cpp_impl_reflection", "202603L"), ("cpp_impl_three_way_comparison", "201907L"), ("cpp_implicit_move", "202207L"),
   ("cpp_inheriting_constructors", "201511L"), ("cpp_init_captures", "201803L"), ("cpp_initializer_lists", "200806L"),
   ("cpp_inline_variables", "201606L"), ("cpp_lambdas", "200907L"), ("cpp_modules", "201907L"),
   ("cpp_multidimensional_subscript", "202211L"), ("cpp_named_character_escapes", "202606L"), ("cpp_namespace_attributes", "201411L"),
   ("cpp_noexcept_function_type", "201510L"), ("cpp_nontype_template_args", "201911L"), ("cpp_nontype_template_parameter_auto", "201606L"),
   ("cpp_nsdmi", "200809L"), ("cpp_pack_indexing", "202606L"), ("cpp_placeholder_variables", "202306L"),
   ("cpp_pp_embed", "202606L"), ("cpp_range_based_for", "202211L"), ("cpp_raw_strings", "200710L"),
   ("cpp_ref_qualifiers", "200710L"), ("cpp_return_type_deduction", "201304L"), ("cpp_rvalue_references", "200610L"),
   ("cpp_size_t_suffix", "202011L"), ("cpp_sized_deallocation", "201309L"), ("cpp_static_assert", "202306L"),
   ("cpp_static_call_operator", "202207L"), ("cpp_structured_bindings", "202411L"), ("cpp_template_parameters", "202502L"),
   ("cpp_template_template_args", "201611L"), ("cpp_threadsafe_static_init", "200806L"), ("cpp_trivial_union", "202603L"),
   ("cpp_unicode_characters", "200704L"), ("cpp_unicode_literals", "200710L"), ("cpp_user_defined_literals", "200809L"),
   ("cpp_using_enum", "201907L"), ("cpp_variable_templates", "201304L"), ("cpp_variadic_friend", "202403L"),
   ("cpp_variadic_templates", "200704L"), ("cpp_variadic_using", "201611L")]

theorem featureTestMacros_nodup : (featureTestMacros.map Prod.fst).Nodup := by decide

theorem featureTestMacros_length : featureTestMacros.length = 80 := by decide

/-- The predefined macro names whose values do not depend on the source
position ([cpp.predefined]/1). -/
def fixedPredefinedMacros : List (String × String) :=
  ("__cplusplus", cppVersion) :: featureTestMacros ++
  [("__STDC_EMBED_NOT_FOUND__", "0"), ("__STDC_EMBED_FOUND__", "1"), ("__STDC_EMBED_EMPTY__", "2"),
   ("__STDC_UTF_16__", "1"), ("__STDC_UTF_32__", "1")]

theorem fixedPredefinedMacros_nodup : (fixedPredefinedMacros.map Prod.fst).Nodup := by
  have h : fixedPredefinedMacros.map Prod.fst =
      "__cplusplus" :: (featureTestMacros.map Prod.fst ++
        ["__STDC_EMBED_NOT_FOUND__", "__STDC_EMBED_FOUND__", "__STDC_EMBED_EMPTY__",
         "__STDC_UTF_16__", "__STDC_UTF_32__"]) := rfl
  rw [h, List.nodup_cons, List.nodup_append]
  have hd3 : ∀ a ∈ featureTestMacros.map Prod.fst, ∀ b ∈
      ["__STDC_EMBED_NOT_FOUND__", "__STDC_EMBED_FOUND__", "__STDC_EMBED_EMPTY__",
        "__STDC_UTF_16__", "__STDC_UTF_32__"], a ≠ b := by
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · intro hab; subst hab; exact absurd ha (by decide)
    · rcases List.mem_cons.mp hb with rfl | hb
      · intro hab; subst hab; exact absurd ha (by decide)
      · rcases List.mem_cons.mp hb with rfl | hb
        · intro hab; subst hab; exact absurd ha (by decide)
        · rcases List.mem_cons.mp hb with rfl | hb
          · intro hab; subst hab; exact absurd ha (by decide)
          · rcases List.mem_cons.mp hb with rfl | hb
            · intro hab; subst hab; exact absurd ha (by decide)
            · exact absurd hb (by simp)
  refine ⟨?_, featureTestMacros_nodup, by decide, hd3⟩
  intro h1
  rcases List.mem_append.mp h1 with h1 | h1
  · rcases List.mem_map.mp h1 with ⟨p, hp, hpf⟩
    obtain ⟨n', v⟩ := p
    obtain rfl := hpf
    simp [fixedPredefinedMacros, featureTestMacros] at hp
  · rcases List.mem_cons.mp h1 with h1 | h1
    · exact absurd h1 (by decide)
    · rcases List.mem_cons.mp h1 with h1 | h1
      · exact absurd h1 (by decide)
      · rcases List.mem_cons.mp h1 with h1 | h1
        · exact absurd h1 (by decide)
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd h1 (by decide)
          · rcases List.mem_cons.mp h1 with h1 | h1
            · exact absurd h1 (by decide)
            · exact absurd h1 (by simp)

/-- [cpp.predefined]/1: the macro table of predefined macros. `__FILE__`,
`__LINE__` depend on the presumed location, `__DATE__` and `__TIME__` on the
date and time of translation, and `__STDC_HOSTED__` on whether the
implementation is hosted. -/
def predefinedMacros (env : CondEnv) (st : LineState) : MacroTable :=
  (fixedPredefinedMacros.map (fun p => (⟨p.1, false, [], false, tokList [p.2]⟩ : MacroDef))) ++
  [⟨"__STDC__", false, [], false, tokList ["1"]⟩,
   ⟨"__STDC_HOSTED__", false, [], false, tokList [if env.hosted then "1" else "0"]⟩,
   ⟨"__FILE__", false, [], false, tokList ["\"" ++ st.file ++ "\""]⟩,
   ⟨"__LINE__", false, [], false, tokList [toString st.line]⟩,
   ⟨"__DATE__", false, [], false, tokList [env.date]⟩,
   ⟨"__TIME__", false, [], false, tokList [env.time]⟩]

/-- The names of the macros that [cpp.predefined] requires to be defined. -/
def predefinedNames : List String :=
  fixedPredefinedMacros.map Prod.fst ++
    ["__STDC__", "__STDC_HOSTED__", "__FILE__", "__LINE__", "__DATE__", "__TIME__"]

/-- A macro definition in a table is defined. -/
theorem isDefined_of_mem {l : MacroTable} {d : MacroDef} (h : d ∈ l) : l.isDefined d.name := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [MacroTable.isDefined, MacroTable.lookup?, List.find?_cons]
    · have := ih h
      simp only [MacroTable.isDefined, MacroTable.lookup?, List.find?_cons] at this ⊢
      cases hb : a.name == d.name
      · exact this
      · rfl

theorem fixed_lookup_none (n : String) (h : n ∉ fixedPredefinedMacros.map Prod.fst) :
    ((fixedPredefinedMacros.map (fun p => (⟨p.1, false, [], false, tokList [p.2]⟩ : MacroDef))).find?
      (·.name == n)) = none := by
  rw [List.find?_eq_none]
  intro a ha
  obtain ⟨p, hm, hp⟩ := List.mem_map.mp ha
  obtain ⟨n', v⟩ := p
  obtain rfl := hp
  simp only [List.mem_map] at h
  simp only [beq_iff_eq]
  intro heq
  exact h ⟨(n', v), hm, heq⟩

/-- [cpp.predefined]/1: the macros that shall be defined are defined. -/
theorem predefinedMacros_defined (env : CondEnv) (st : LineState) {n : String} (h : n ∈ predefinedNames) :
    (predefinedMacros env st).isDefined n := by
  simp only [predefinedNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨p, hm, hnp⟩ := List.mem_map.mp h
    obtain ⟨n', v⟩ := p
    obtain rfl := hnp
    simp only [predefinedMacros]
    exact isDefined_of_mem (List.mem_append_left _ (List.mem_map.2 ⟨(n', v), hm, rfl⟩))
  · exact isDefined_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
  · exact isDefined_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact isDefined_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · exact isDefined_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  · exact isDefined_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  · exact isDefined_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))


/-- [cpp.line]/4: the presumed file name changes with `#line`. -/
theorem predefinedMacros_file (env : CondEnv) (st : LineState) :
    (predefinedMacros env st).lookup? "__FILE__" =
      some ⟨"__FILE__", false, [], false, tokList ["\"" ++ st.file ++ "\""]⟩ := by
  have hn := fixed_lookup_none "__FILE__" (by decide)
  simp [predefinedMacros, MacroTable.lookup?, List.find?_cons, hn]

/-- [cpp.line]/3: the presumed line number changes with `#line`. -/
theorem predefinedMacros_line (env : CondEnv) (st : LineState) :
    (predefinedMacros env st).lookup? "__LINE__" =
      some ⟨"__LINE__", false, [], false, tokList [toString st.line]⟩ := by
  have hn := fixed_lookup_none "__LINE__" (by decide)
  simp [predefinedMacros, MacroTable.lookup?, List.find?_cons, hn]

/-- [cpp.predefined]/2: `#define` or `#undef` of a predefined macro name, or
of `defined`, renders the program ill-formed. -/
def directiveNameAllowed (n : String) : Bool :=
  !(n ∈ predefinedNames) && n != "defined"

/-- The names of predefined macros other than those of [cpp.predefined]/1 shall
begin with a leading underscore followed by an uppercase letter or by a
second underscore. -/
def isReservedPredefinedName (n : String) : Bool :=
  match n.toList with
  | '_' :: '_' :: _ => true
  | '_' :: c :: _ => c.isUpper
  | _ => false

/-- [cpp.predefined]/1: `__DATE__` has the form `"Mmm dd yyyy"`. -/
def validDate (s : String) : Bool :=
  let months := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  match s.toList with
  | ['"', m1, m2, m3, ' ', d1, d2, ' ', y1, y2, y3, y4, '"'] =>
    (toString (String.ofList [m1, m2, m3])) ∈ months ∧
      ((d1.isDigit && d2.isDigit) || (d1 == ' ' && d2.isDigit)) ∧
      y1.isDigit && y2.isDigit && y3.isDigit && y4.isDigit
  | _ => false

/-- [cpp.predefined]/1: `__TIME__` has the form `"hh:mm:ss"`. -/
def validTime (s : String) : Bool :=
  match s.toList with
  | ['"', h1, h2, ':', m1, m2, ':', s1, s2, '"'] =>
    h1.isDigit && h2.isDigit && m1.isDigit && m2.isDigit && s1.isDigit && s2.isDigit
  | _ => false

/-- `__LINE__` is `0` or a decimal integer literal with no digit separator and
no suffix. -/
def isDecimalLiteral (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-! ### Checks -/

-- [cpp.predefined]/1: the macros that shall be defined are defined, with the
-- values required by the working draft.
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "__cplusplus"
    == some ⟨"__cplusplus", false, [], false, tokList ["202603L"]⟩)
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "__STDC__"
    == some ⟨"__STDC__", false, [], false, tokList ["1"]⟩)
#eval check ((predefinedMacros { hosted := true } { file := "f.c", line := 1 }).lookup? "__STDC_HOSTED__"
    == some ⟨"__STDC_HOSTED__", false, [], false, tokList ["1"]⟩)
#eval check ((predefinedMacros { hosted := false } { file := "f.c", line := 1 }).lookup? "__STDC_HOSTED__"
    == some ⟨"__STDC_HOSTED__", false, [], false, tokList ["0"]⟩)
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "__STDC_EMBED_NOT_FOUND__"
    == some ⟨"__STDC_EMBED_NOT_FOUND__", false, [], false, tokList ["0"]⟩)
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "__STDC_UTF_16__"
    == some ⟨"__STDC_UTF_16__", false, [], false, tokList ["1"]⟩)
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "cpp_constexpr"
    == some ⟨"cpp_constexpr", false, [], false, tokList ["202406L"]⟩)
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "__LINE__"
    == some ⟨"__LINE__", false, [], false, tokList ["1"]⟩)
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "__cpp_concepts").isNone
#eval check ((predefinedMacros {} { file := "f.c", line := 1 }).lookup? "X").isNone
#eval check (featureTestMacros.length == 80)

-- [cpp.predefined]/1: the name of a predefined macro is reserved; a name
-- beginning with an underscore followed by an uppercase letter, or with two
-- underscores, is reserved.
#eval check (isReservedPredefinedName "__cplusplus")
#eval check (isReservedPredefinedName "_X")
#eval check (!isReservedPredefinedName "_x")
#eval check (!isReservedPredefinedName "cpp_constexpr")
#eval check (!directiveNameAllowed "__cplusplus" && directiveNameAllowed "if" && !directiveNameAllowed "defined")

-- [cpp.predefined]/1: `__DATE__` and `__TIME__` have the required forms.
#eval check (validDate "\"Jan  1 2026\"" && !validDate "\"Jan 1 2026\"" && !validDate "\"Xyz 1 2026\"")
#eval check (validTime "\"00:00:00\"" && !validTime "\"00-00-00\"" && !validTime "\"00:00:0\"")
#eval check (isDecimalLiteral "0" && isDecimalLiteral "123" && !isDecimalLiteral "" && !isDecimalLiteral "1'0")

end CppStd.Preprocessor.Part01
