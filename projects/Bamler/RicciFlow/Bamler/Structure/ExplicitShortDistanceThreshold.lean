/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ShortDistanceExpansion
import Mathlib.Topology.Order.Compact

/-! # An explicit continuous threshold for the actual short-step loss -/

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace RicciFlow.Bamler.Structure

/-- An explicit choice controlling the original signed short-step loss. -/
def explicitShortDistanceExpansionThreshold (n : ℕ) (Y η A Lerr : ℝ) (D L : ℝ≥0) : ℝ :=
  let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
  let V := shortHeatSecondKernelCoefficient n Y η D L
  let E := selfsimilarHeatOverlapError n Y η η A |Lerr| 1
  min (η / 2) (min 1 ((shortHeatOverlapLower n Y η A D L / (2 * C * V * (E + 1))) ^ 4))

private theorem heat_error_expansion (n : ℕ) (Y η A Lerr δ : ℝ) :
    selfsimilarHeatOverlapError n Y η η A Lerr δ =
      ((η⁻¹ / η + (A / η) * η⁻¹) *
        Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) + Y * Real.exp (11 * (n : ℝ)))) *
          Real.sqrt δ +
      (2 * (A / η) * weightedTraceSolitonConstant n Y η) * Real.sqrt (Real.sqrt δ) +
      (A ^ 2 * Lerr) * δ := by
  unfold selfsimilarHeatOverlapError weightedScalarTraceSolitonError
    weightedScalarSolitonError weightedTraceSolitonError
  ring

private theorem unit_loss_nonneg (n : ℕ) (Y Lerr : ℝ) {η A : ℝ}
    (hη : 0 < η) (hA : 0 < A) :
    0 ≤ selfsimilarHeatOverlapError n Y η η A |Lerr| 1 := by
  rw [heat_error_expansion]
  have ht := weightedTraceSolitonConstant_pos n Y η
  positivity

private theorem heat_error_le_fourth_root (n : ℕ) (Y Lerr : ℝ) {η A δ : ℝ}
    (hη : 0 < η) (hA : 0 < A) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    selfsimilarHeatOverlapError n Y η η A Lerr δ ≤
      selfsimilarHeatOverlapError n Y η η A |Lerr| 1 * Real.sqrt (Real.sqrt δ) := by
  have hs : δ ≤ Real.sqrt δ := Real.le_sqrt_self_iff.mpr hδ1
  have hq : Real.sqrt δ ≤ Real.sqrt (Real.sqrt δ) :=
    Real.le_sqrt_self_iff.mpr (Real.sqrt_le_one.mpr hδ1)
  let a := (η⁻¹ / η + (A / η) * η⁻¹) *
    Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) + Y * Real.exp (11 * (n : ℝ)))
  let b := 2 * (A / η) * weightedTraceSolitonConstant n Y η
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hfirst := mul_le_mul_of_nonneg_left hq ha
  have hlast : (A ^ 2 * Lerr) * δ ≤ (A ^ 2 * |Lerr|) * Real.sqrt (Real.sqrt δ) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self Lerr) (sq_nonneg A)) hδ).trans
        (mul_le_mul_of_nonneg_left (hs.trans hq) (by positivity))
  rw [heat_error_expansion, heat_error_expansion]
  simp only [Real.sqrt_one, mul_one]
  change a * Real.sqrt δ + b * Real.sqrt (Real.sqrt δ) + (A ^ 2 * Lerr) * δ ≤
    (a + b + A ^ 2 * |Lerr|) * Real.sqrt (Real.sqrt δ)
  calc
    _ ≤ a * Real.sqrt (Real.sqrt δ) + b * Real.sqrt (Real.sqrt δ) +
        (A ^ 2 * |Lerr|) * Real.sqrt (Real.sqrt δ) :=
      add_le_add (add_le_add hfirst le_rfl) hlast
    _ = _ := by ring

private theorem second_kernel_coefficient_pos {n : ℕ} (hn : 0 < n)
    (Y : ℝ) {η : ℝ} (hη : 0 < η) (D L : ℝ≥0) :
    0 < shortHeatSecondKernelCoefficient n Y η D L := by
  unfold shortHeatSecondKernelCoefficient
  exact mul_pos (RicciFlow.Bamler.HeatKernelBootstrap.kernelBound_pos hn
    (mul_nonneg hη.le (by positivity))) (Real.exp_pos _)

/-- The new explicit choice fits the band and controls the actual numerical loss. -/
theorem explicitShortDistanceExpansionThreshold_spec {n : ℕ} (hn : 0 < n)
    (Y Lerr : ℝ) {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (D L : ℝ≥0) :
    0 < explicitShortDistanceExpansionThreshold n Y η A Lerr D L ∧
      explicitShortDistanceExpansionThreshold n Y η A Lerr D L ≤ η / 2 ∧
      explicitShortDistanceExpansionThreshold n Y η A Lerr D L ≤ 1 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (explicitShortDistanceExpansionThreshold n Y η A Lerr D L),
        selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1)) *
          shortHeatSecondKernelCoefficient n Y η D L *
            selfsimilarHeatOverlapError n Y η η A Lerr δ ≤
              shortHeatOverlapLower n Y η A D L / 2 := by
  let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
  let V := shortHeatSecondKernelCoefficient n Y η D L
  let E := selfsimilarHeatOverlapError n Y η η A |Lerr| 1
  let c := shortHeatOverlapLower n Y η A D L
  let q := c / (2 * C * V * (E + 1))
  have hC : 0 < C := selfsimilarHeatTestConstant_pos n hA
  have hV : 0 < V := second_kernel_coefficient_pos hn Y hη D L
  have hE : 0 ≤ E := unit_loss_nonneg n Y Lerr hη hA
  have hc : 0 < c := shortHeatOverlapLower_pos n Y η A D L
  have hq : 0 < q := by dsimp only [q]; positivity
  change 0 < min (η / 2) (min 1 (q ^ 4)) ∧
    min (η / 2) (min 1 (q ^ 4)) ≤ η / 2 ∧
    min (η / 2) (min 1 (q ^ 4)) ≤ 1 ∧ _
  refine ⟨lt_min (half_pos hη) (lt_min zero_lt_one (pow_pos hq 4)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro δ hδ
  have hδ1 : δ ≤ 1 := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hfour : δ ≤ q ^ 4 := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsqrt : Real.sqrt δ ≤ q ^ 2 := by
    have hh := Real.sqrt_le_sqrt hfour
    rwa [show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg q)] at hh
  have hroot : Real.sqrt (Real.sqrt δ) ≤ q := by
    have hh := Real.sqrt_le_sqrt hsqrt
    rwa [Real.sqrt_sq hq.le] at hh
  have hmajor : selfsimilarHeatOverlapError n Y η η A Lerr δ ≤ (E + 1) * q :=
    (heat_error_le_fourth_root n Y Lerr hη hA hδ.1.le hδ1).trans
      ((mul_le_mul_of_nonneg_left hroot hE).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hq.le))
  have hcancel : C * V * ((E + 1) * q) = c / 2 := by
    dsimp only [q]
    field_simp
  exact (mul_le_mul_of_nonneg_left hmajor (mul_pos hC hV).le).trans_eq hcancel


private theorem base_coefficients_continuity (n : ℕ) :
    Continuous (weightedPotentialLowerConstant n) ∧
    Continuous (weightedSolitonTimeConstant n) ∧
    Continuous (weightedBracketScalarTimeConstant n) := by
  have hp : Continuous (weightedPotentialLowerConstant n) := by
    unfold weightedPotentialLowerConstant
    fun_prop
  have hs : Continuous (weightedEnergySourceConstant n) := by
    unfold weightedEnergySourceConstant
    fun_prop
  have hb : Continuous (weightedEnergyBoundaryConstant n) := by
    unfold weightedEnergyBoundaryConstant
    fun_prop
  have hc : Continuous (weightedCurvatureTimeConstant n) := by
    unfold weightedCurvatureTimeConstant
    fun_prop
  have hi : Continuous (improvedL2TimeConstant n) := by
    unfold improvedL2TimeConstant
    fun_prop
  refine ⟨hp, ?_, ?_⟩
  · unfold weightedSolitonTimeConstant
    fun_prop
  · unfold weightedBracketScalarTimeConstant
    fun_prop

private theorem continuous_threshold_constituents {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {Y η A Lerr : X → ℝ} {D L : X → ℝ≥0}
    (hY : Continuous Y) (hη : Continuous η) (hA : Continuous A)
    (herr : Continuous Lerr) (hD : Continuous (fun x => (D x : ℝ)))
    (hL : Continuous (fun x => (L x : ℝ)))
    (hη0 : ∀ x, 0 < η x) (hA0 : ∀ x, 0 < A x) :
    Continuous (fun x => selfsimilarHeatTestConstant n (A x)
      (weightedPotentialLowerConstant n (Y x + 1))) ∧
    Continuous (fun x => shortHeatSecondKernelCoefficient n (Y x) (η x) (D x) (L x)) ∧
    Continuous (fun x => shortHeatOverlapLower n (Y x) (η x) (A x) (D x) (L x)) ∧
    Continuous (fun x => selfsimilarHeatOverlapError n (Y x) (η x) (η x) (A x) |Lerr x| 1) := by
  have hp : Continuous (fun x => (kernelProfileLipschitz n 1 (-η x) : ℝ)) := by
    change Continuous (fun x =>
      (2 / Real.sqrt 1 + Real.sqrt ((n : ℝ) / (2 * 1) - -η x)) / 2)
    fun_prop
  have hl : Continuous (fun x => kernelPowerSmallExponent n (-η x) (L x)) := by
    unfold kernelPowerSmallExponent
    exact (continuous_const.add ((continuous_const.mul (hp.pow 2)).mul hL)).inv₀
      (fun x => by
        change 2 + 32 * (kernelProfileLipschitz n 1 (-η x) : ℝ) ^ 2 * (L x : ℝ) ≠ 0
        positivity)
  have hl0 (x : X) := (kernelPowerSmallExponent_mem n (-η x) (L x)).1
  have hl1 (x : X) := (kernelPowerSmallExponent_mem n (-η x) (L x)).2
  have hc := continuous_kernelPowerComparisonConstant hn hl hη.neg
    (hY.add (continuous_const (y := (1 : ℝ)))) hD hL hL hl0 hl1
  have hcLog := hc.log (fun x =>
    (kernelPowerComparisonConstant_pos n _ _ _ _ _ _).ne')
  have hAlog := hA.log (fun x => (hA0 x).ne')
  have hlinv := hl.inv₀ (fun x => (hl0 x).ne')
  have ho : Continuous (fun x => shortHeatOverlapLower n (Y x) (η x) (A x) (D x) (L x)) := by
    unfold shortHeatOverlapLower uniformHeatOverlapLower
    exact (((continuous_const.sub hcLog).div hl (fun x => (hl0 x).ne')).add
      (((continuous_const.mul (continuous_const.sub hlinv)).mul hAlog))).sub
        (hA.mul hY.abs) |>.sub ((hA.add hlinv |>.sub continuous_const).mul continuous_const)
          |>.rexp
  have hB : Continuous (fun x => weightedPotentialLowerConstant n (Y x + 1)) :=
    (base_coefficients_continuity n).1.comp (hY.add continuous_const)
  have hC : Continuous (fun x => selfsimilarHeatTestConstant n (A x)
      (weightedPotentialLowerConstant n (Y x + 1))) := by
    unfold selfsimilarHeatTestConstant
    exact (hA.rpow_const (fun x => Or.inl (hA0 x).ne')).mul
      (((hA.sub continuous_const).mul hB).rexp)
  have hτ : Continuous (fun x => η x * (1 + (L x : ℝ))) :=
    hη.mul (continuous_const.add hL)
  have hk := (RicciFlow.Bamler.HeatKernelBootstrap.continuousOn_kernelBound hn).comp_continuous
    hτ (fun x => by
      change 0 ≤ η x * (1 + (L x : ℝ))
      exact mul_nonneg (hη0 x).le (by positivity))
  have hlogL := ((continuous_const (y := (1 : ℝ))).add hL).log
    (fun x => by change 1 + (L x : ℝ) ≠ 0; positivity)
  have hV : Continuous (fun x => shortHeatSecondKernelCoefficient n (Y x) (η x) (D x) (L x)) := by
    unfold shortHeatSecondKernelCoefficient RicciFlow.Bamler.Entropy.nashTransportLowerBudget
    apply hk.mul
    fun_prop
  have hs := (base_coefficients_continuity n).2.1
  have hb := (base_coefficients_continuity n).2.2
  have hscalar : Continuous (fun x => Real.sqrt
      (weightedBracketScalarTimeConstant n (Y x + 1) + Y x * Real.exp (11 * (n : ℝ)))) := by
    fun_prop
  have hinv : Continuous (fun x => (η x)⁻¹) := hη.inv₀ (fun x => (hη0 x).ne')
  have hlogη : Continuous (fun x => Real.log ((η x) ^ 2 / 2)) :=
    ((hη.pow 2).div_const 2).log
      (fun x => div_ne_zero (pow_ne_zero 2 (hη0 x).ne') (by norm_num))
  have htrace : Continuous (fun x => weightedTraceSolitonConstant n (Y x) (η x)) := by
    unfold weightedTraceSolitonConstant selfsimilarWeightedTensorBound
    exact (((hs.comp (hY.add continuous_const)).mul hlogη.abs).add continuous_const).add
      (((continuous_const.mul (hinv.pow 2)).mul continuous_const).div_const 4)
  refine ⟨hC, hV, ho, ?_⟩
  unfold selfsimilarHeatOverlapError weightedScalarTraceSolitonError
    weightedScalarSolitonError weightedTraceSolitonError
  simp only [Real.sqrt_one, one_mul, div_eq_mul_inv]
  exact (((hinv.mul hinv).mul hscalar).add
    ((hA.mul hinv).mul ((hinv.mul hscalar).add (continuous_const.mul htrace)))).add
      ((hA.pow 2).mul herr.abs)

/-- The explicit choice varies continuously along every admissible parameter family. -/
theorem continuous_explicitShortDistanceExpansionThreshold
    {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 0 < n)
    {Y η A Lerr : X → ℝ} {D L : X → ℝ≥0}
    (hY : Continuous Y) (hη : Continuous η) (hA : Continuous A)
    (herr : Continuous Lerr) (hD : Continuous (fun x => (D x : ℝ)))
    (hL : Continuous (fun x => (L x : ℝ)))
    (hη0 : ∀ x, 0 < η x) (hA0 : ∀ x, 0 < A x) :
    Continuous (fun x => explicitShortDistanceExpansionThreshold n
      (Y x) (η x) (A x) (Lerr x) (D x) (L x)) := by
  obtain ⟨hC, hV, hc, hE⟩ := continuous_threshold_constituents hn hY hη hA herr hD hL hη0 hA0
  unfold explicitShortDistanceExpansionThreshold
  exact (hη.div_const 2).inf (continuous_const.inf
    ((hc.div (((continuous_const.mul hC).mul hV).mul (hE.add continuous_const)) (fun x => by
      have hCp := selfsimilarHeatTestConstant_pos n
        (B := weightedPotentialLowerConstant n (Y x + 1)) (hA0 x)
      have hVp := second_kernel_coefficient_pos hn (Y x) (hη0 x) (D x) (L x)
      have hEp := unit_loss_nonneg n (Y x) (Lerr x) (hη0 x) (hA0 x)
      change 2 * selfsimilarHeatTestConstant n (A x) (weightedPotentialLowerConstant n (Y x + 1)) *
        shortHeatSecondKernelCoefficient n (Y x) (η x) (D x) (L x) *
          (selfsimilarHeatOverlapError n (Y x) (η x) (η x) (A x) |Lerr x| 1 + 1) ≠ 0
      positivity)).pow 4))

/-- Compact parameter budgets have one positive lower bound for the explicit choice. -/
theorem exists_uniform_explicitShortDistanceExpansionThreshold_on_isCompact
    {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 0 < n)
    {Y η A Lerr : X → ℝ} {D L : X → ℝ≥0}
    (hY : Continuous Y) (hη : Continuous η) (hA : Continuous A)
    (herr : Continuous Lerr) (hD : Continuous (fun x => (D x : ℝ)))
    (hL : Continuous (fun x => (L x : ℝ)))
    (hη0 : ∀ x, 0 < η x) (hA0 : ∀ x, 0 < A x)
    {B : Set X} (hB : IsCompact B) :
    ∃ δ₀ > 0, ∀ x ∈ B, δ₀ ≤ explicitShortDistanceExpansionThreshold n
      (Y x) (η x) (A x) (Lerr x) (D x) (L x) := by
  exact hB.exists_forall_le'
    (continuous_explicitShortDistanceExpansionThreshold hn hY hη hA herr hD hL hη0 hA0).continuousOn
    (fun x _ => (explicitShortDistanceExpansionThreshold_spec hn (Y x) (Lerr x)
      (hη0 x) (hA0 x) (D x) (L x)).1)

end RicciFlow.Bamler.Structure
