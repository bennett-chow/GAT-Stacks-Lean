/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.MixedJetUniformBounds
import Mathlib.Data.Matrix.Basic

/-! # Common first-order coefficient bounds from actual mixed-jet convergence -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff NNReal
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus.Compactness
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]

/-- Smooth limiting coefficients and their actual mixed-jet convergence supply
one eventual bound for all six coefficient quantities used by slice mass. -/
theorem exists_eventual_first_coefficient_bound
    {J : Set ℝ} {U K : Set E} (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (A : ℕ → ℝ → E → Matrix ι ι ℝ) (A₀ : ℝ → E → Matrix ι ι ℝ)
    (b : ℕ → ℝ → E → E) (b₀ : ℝ → E → E)
    (c : ℕ → ℝ → E → ℝ) (c₀ : ℝ → E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × E => A₀ z.1 z.2 i j) (J ×ˢ U))
    (hb : ContDiffOn ℝ ∞ (Function.uncurry b₀) (J ×ˢ U))
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c₀) (J ×ˢ U))
    (hAj : ∀ i j q r, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => A n t y i j) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => A₀ t y i j) J z.1) z.2) atTop (J ×ˢ K))
    (hbj : ∀ q r, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => b n t y) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => b₀ t y) J z.1) z.2) atTop (J ×ˢ K))
    (hcj : ∀ q r, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => c n t y) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => c₀ t y) J z.1) z.2) atTop (J ×ˢ K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ J, ∀ x ∈ K,
      (∀ i j, |A n t x i j| ≤ C) ∧ ‖b n t x‖ ≤ C ∧
      (∀ i j, ‖fderiv ℝ (fun y => A n t y i j) x‖ ≤ C) ∧
      ‖fderiv ℝ (b n t) x‖ ≤ C ∧ ‖fderiv ℝ (c n t) x‖ ≤ C ∧ |c n t x| ≤ C := by
  obtain ⟨CA, hCA⟩ := exists_eventual_mixed_jet_rectangle_bound hJ hJc hU hK hKU
    (fun ij : ι × ι => fun n t x => A n t x ij.1 ij.2)
    (fun ij : ι × ι => fun t x => A₀ t x ij.1 ij.2)
    (fun ij => hA ij.1 ij.2) (fun ij => hAj ij.1 ij.2) 0 1
  obtain ⟨CB, hCB⟩ := exists_eventual_mixed_jet_rectangle_bound hJ hJc hU hK hKU
    (fun _ : Unit => b) (fun _ : Unit => b₀) (fun _ => hb) (fun _ => hbj) 0 1
  obtain ⟨CC, hCC⟩ := exists_eventual_mixed_jet_rectangle_bound hJ hJc hU hK hKU
    (fun _ : Unit => c) (fun _ : Unit => c₀) (fun _ => hc) (fun _ => hcj) 0 1
  let C : ℝ := CA + CB + CC
  have hAC : (CA : ℝ) ≤ C := by dsimp [C]; linarith [CA.coe_nonneg, CB.coe_nonneg, CC.coe_nonneg]
  have hBC : (CB : ℝ) ≤ C := by dsimp [C]; linarith [CA.coe_nonneg, CB.coe_nonneg, CC.coe_nonneg]
  have hCC' : (CC : ℝ) ≤ C := by
    dsimp [C]; linarith [CA.coe_nonneg, CB.coe_nonneg, CC.coe_nonneg]
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hCA, hCB, hCC] with n hAn hbn hcn
  intro t ht x hx
  refine ⟨fun i j => ?_, ?_, fun i j => ?_, ?_, ?_, ?_⟩
  · simpa only [iteratedDerivWithin_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (hAn (i, j) 0 le_rfl 0 (by omega) t ht x hx).trans hAC
  · simpa only [iteratedDerivWithin_zero, norm_iteratedFDeriv_zero] using
      (hbn () 0 le_rfl 0 (by omega) t ht x hx).trans hBC
  · simpa only [iteratedDerivWithin_zero, norm_iteratedFDeriv_one] using
      (hAn (i, j) 0 le_rfl 1 le_rfl t ht x hx).trans hAC
  · simpa only [iteratedDerivWithin_zero, norm_iteratedFDeriv_one] using
      (hbn () 0 le_rfl 1 le_rfl t ht x hx).trans hBC
  · simpa only [iteratedDerivWithin_zero, norm_iteratedFDeriv_one] using
      (hcn () 0 le_rfl 1 le_rfl t ht x hx).trans hCC'
  · simpa only [iteratedDerivWithin_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (hcn () 0 le_rfl 0 (by omega) t ht x hx).trans hCC'

end RicciFlow.Analysis.Parabolic.LocalCylinder
