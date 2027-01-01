/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalExpansionPairing

/-! # The top endpoint of the original diagonal expansion -/

public section

noncomputable section
namespace Smoothability
variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The first projection top cup action slants to the original top test class. -/
theorem singularModuleSlant_fst_top_cup_expansion_four
    (T : singularModuleCohomology (ZMod 2) 4 X) (z : singularModuleHomology (ZMod 2) 4 X)
    (hT : singularModuleEvaluation (ZMod 2) 4 T z = 1)
    (b c : ι → singularModuleCohomology (ZMod 2) 2 X)
    (v : singularModuleCohomology (ZMod 2) 0 X)
    (d : singularModuleCohomology (ZMod 2) 4 (X × X))
    (hd : d = singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X) T +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i) (c i)) +
      singularModuleCross (ZMod 2) 4 0 4 rfl T v)
    (a : singularModuleCohomology (ZMod 2) 4 X) :
    singularModuleSlant (ZMod 2) 4 4 8 rfl
      (singularModuleCup (ZMod 2) 4 4 8 rfl
        (singularModuleCohomologyMap (ZMod 2) 4 (ContinuousMap.fst : C(X × X, X)) a) d) z = a := by
  rw [hd]
  simp only [map_add, map_sum, singularModuleSlant_add_left, singularModuleSlant_sum,
    singularModuleCup_fst_cross (ZMod 2) 4 0 4 4 4 8 rfl rfl rfl rfl,
    singularModuleCup_fst_cross (ZMod 2) 4 2 2 4 6 8 rfl rfl rfl rfl,
    singularModuleCup_fst_cross (ZMod 2) 4 4 0 4 8 8 rfl rfl rfl rfl,
    singularModuleCup_one_right, singularModuleSlant_cross,
    singularModuleSlant_cross_of_ne (ZMod 2) 4 4 6 2 8 rfl rfl (by decide),
    singularModuleSlant_cross_of_ne (ZMod 2) 4 4 8 0 8 rfl rfl (by decide),
    hT, one_smul, Finset.sum_const_zero, add_zero]

/-- The second projection top cup action detects the final coefficient by actual evaluation. -/
theorem singularModuleSlant_snd_top_cup_expansion_four
    (T : singularModuleCohomology (ZMod 2) 4 X) (z : singularModuleHomology (ZMod 2) 4 X)
    (b c : ι → singularModuleCohomology (ZMod 2) 2 X)
    (v : singularModuleCohomology (ZMod 2) 0 X)
    (d : singularModuleCohomology (ZMod 2) 4 (X × X))
    (hd : d = singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X) T +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i) (c i)) +
      singularModuleCross (ZMod 2) 4 0 4 rfl T v)
    (a : singularModuleCohomology (ZMod 2) 4 X) :
    singularModuleSlant (ZMod 2) 4 4 8 rfl
      (singularModuleCup (ZMod 2) 4 4 8 rfl
        (singularModuleCohomologyMap (ZMod 2) 4 (ContinuousMap.snd : C(X × X, X)) a) d) z =
      singularModuleEvaluation (ZMod 2) 4 (singularModuleCup (ZMod 2) 4 0 4 rfl a v) z • T := by
  rw [hd]
  simp only [map_add, map_sum, singularModuleSlant_add_left, singularModuleSlant_sum,
    singularModuleCup_snd_cross_modTwo 4 0 4 4 8 8 rfl rfl rfl rfl,
    singularModuleCup_snd_cross_modTwo 4 2 2 4 6 8 rfl rfl rfl rfl,
    singularModuleCup_snd_cross_modTwo 4 4 0 4 4 8 rfl rfl rfl rfl,
    singularModuleSlant_cross,
    singularModuleSlant_cross_of_ne (ZMod 2) 4 4 0 8 8 rfl rfl (by decide),
    singularModuleSlant_cross_of_ne (ZMod 2) 4 4 2 6 8 rfl rfl (by decide),
    Finset.sum_const_zero, zero_add]

end Smoothability
