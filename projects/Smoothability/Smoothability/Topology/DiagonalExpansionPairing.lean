/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Smoothability.Topology.ModuleCrossCup
public import Smoothability.Topology.ModuleSlant
public import Smoothability.Topology.ModuleCohomologyUnit

/-! # Slant of the two projection cup actions on a normalized degree-four expansion -/

public section

noncomputable section
namespace Smoothability
variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- Actual slant commutes with finite sums of actual product cohomology classes. -/
theorem singularModuleSlant_sum (K : Type) [Field K] {Y : Type} [TopologicalSpace Y]
    (p q n : ℕ) (h : p + q = n) (u : ι → singularModuleCohomology K n (X × Y))
    (z : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h (∑ i, u i) z = ∑ i, singularModuleSlant K p q n h (u i) z := by
  simpa only [LinearMap.sum_apply, singularModuleSlantLinear_apply] using
    LinearMap.congr_fun (map_sum (singularModuleSlantLinear K p q n h) u Finset.univ) z

/-- First-projection cup followed by slant retains only the normalized (0,4) term. -/
theorem singularModuleSlant_fst_cup_expansion_four
    (T : singularModuleCohomology (ZMod 2) 4 X) (z : singularModuleHomology (ZMod 2) 4 X)
    (hT : singularModuleEvaluation (ZMod 2) 4 T z = 1)
    (b c : ι → singularModuleCohomology (ZMod 2) 2 X)
    (v : singularModuleCohomology (ZMod 2) 0 X)
    (d : singularModuleCohomology (ZMod 2) 4 (X × X))
    (hd : d = singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X) T +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i) (c i)) +
      singularModuleCross (ZMod 2) 4 0 4 rfl T v)
    (a : singularModuleCohomology (ZMod 2) 2 X) :
    singularModuleSlant (ZMod 2) 2 4 6 rfl
      (singularModuleCup (ZMod 2) 2 4 6 rfl
        (singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.fst : C(X × X, X)) a) d) z = a := by
  rw [hd]
  simp only [map_add, map_sum, singularModuleSlant_add_left, singularModuleSlant_sum,
    singularModuleCup_fst_cross (ZMod 2) 2 0 4 4 2 6 rfl rfl rfl rfl,
    singularModuleCup_fst_cross (ZMod 2) 2 2 2 4 4 6 rfl rfl rfl rfl,
    singularModuleCup_fst_cross (ZMod 2) 2 4 0 4 6 6 rfl rfl rfl rfl,
    singularModuleCup_one_right, singularModuleSlant_cross,
    singularModuleSlant_cross_of_ne (ZMod 2) 2 4 4 2 6 rfl rfl (by decide),
    singularModuleSlant_cross_of_ne (ZMod 2) 2 4 6 0 6 rfl rfl (by decide),
    hT, one_smul, Finset.sum_const_zero, add_zero]

/-- Second-projection cup followed by slant retains the middle cup evaluations. -/
theorem singularModuleSlant_snd_cup_expansion_four
    (T : singularModuleCohomology (ZMod 2) 4 X) (z : singularModuleHomology (ZMod 2) 4 X)
    (b c : ι → singularModuleCohomology (ZMod 2) 2 X)
    (v : singularModuleCohomology (ZMod 2) 0 X)
    (d : singularModuleCohomology (ZMod 2) 4 (X × X))
    (hd : d = singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X) T +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i) (c i)) +
      singularModuleCross (ZMod 2) 4 0 4 rfl T v)
    (a : singularModuleCohomology (ZMod 2) 2 X) :
    singularModuleSlant (ZMod 2) 2 4 6 rfl
      (singularModuleCup (ZMod 2) 2 4 6 rfl
        (singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.snd : C(X × X, X)) a) d) z =
      ∑ i, singularModuleEvaluation (ZMod 2) 4
        (singularModuleCup (ZMod 2) 2 2 4 rfl a (c i)) z • b i := by
  rw [hd]
  simp only [map_add, map_sum, singularModuleSlant_add_left, singularModuleSlant_sum,
    singularModuleCup_snd_cross_modTwo 2 0 4 4 6 6 rfl rfl rfl rfl,
    singularModuleCup_snd_cross_modTwo 2 2 2 4 4 6 rfl rfl rfl rfl,
    singularModuleCup_snd_cross_modTwo 2 4 0 4 2 6 rfl rfl rfl rfl,
    singularModuleSlant_cross,
    singularModuleSlant_cross_of_ne (ZMod 2) 2 4 0 6 6 rfl rfl (by decide),
    singularModuleSlant_cross_of_ne (ZMod 2) 2 4 4 2 6 rfl rfl (by decide),
    zero_add, add_zero]

end Smoothability
