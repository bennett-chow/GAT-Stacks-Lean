/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeakTesting
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Compact test functions for negative-order estimates on shells

A fixed smooth nonnegative unit-mass bump gives all the translates and dilates
needed for the passage from distributional estimates to pointwise estimates.
-/

noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace BryantBlueprint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]

/-- A fixed smooth test, normalized against the chosen Haar measure. -/
def unitTest (μ : Measure E) : E → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).normed μ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem unitTest_smooth (μ : Measure E) : ContDiff ℝ ∞ (unitTest μ) :=
  ContDiffBump.contDiff_normed _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem unitTest_nonneg (μ : Measure E) (x : E) : 0 ≤ unitTest μ x :=
  ContDiffBump.nonneg_normed _ _

theorem unitTest_support (μ : Measure E) [μ.IsAddHaarMeasure] :
    support (unitTest μ) = ball 0 1 := ContDiffBump.support_normed_eq _

theorem integral_unitTest (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∫ z in closedBall 0 1, unitTest μ z ∂μ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ContDiffBump.integral_normed _
  · intro x hx
    exact notMem_support.mp fun h => hx (ball_subset_closedBall (unitTest_support μ ▸ h))

/-- A translated scaled unit test, prior to multiplication by its normalization factor. -/
def testAt (μ : Measure E) (x : E) (r : ℝ) (y : E) : ℝ :=
  unitTest μ (r⁻¹ • (-x + y))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem testAt_smooth (μ : Measure E) (x : E) (r : ℝ) : ContDiff ℝ ∞ (testAt μ x r) :=
  (unitTest_smooth μ).comp (contDiff_const.smul (contDiff_const.add contDiff_id))

theorem support_testAt_subset (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) {r : ℝ} (hr : 0 < r) :
    support (testAt μ x r) ⊆ closedBall x r := by
  intro y hy
  change r⁻¹ • (-x + y) ∈ support (unitTest μ) at hy
  rw [unitTest_support, mem_ball_zero_iff] at hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,
    div_lt_one hr] at hy
  simpa [mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm] using hy.le

/-- Integral change of variables for the translated dilation. The power of the radius
is exactly the ambient dimension and is accounted for in the distributional order loss. -/
theorem localTestAverage_eq_scaled_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    localTestAverage μ (unitTest μ) u x r =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y, testAt μ x r y * u y ∂μ := by
  rw [localTestAverage, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · let F (y : E) := testAt μ x r y * u y
    have hφ (z : E) : F (x + r • z) = unitTest μ z * u (x + r • z) := by
      simp [F, testAt, smul_smul, hr.ne']
    simp_rw [← hφ]
    change (∫ z, (fun y => F (x + y)) (r • z) ∂μ) = _
    rw [Measure.integral_comp_smul μ (fun y => F (x + y)) r, integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr (pow_pos hr _))]
    rfl
  · intro z hz
    have hz' : z ∉ support (unitTest μ) := fun h => hz (ball_subset_closedBall
      (unitTest_support μ ▸ h))
    rw [notMem_support.mp hz', zero_mul]

/-- Each derivative of a radius-`r` probe costs one factor `r⁻¹`, uniformly over
centers. -/
theorem exists_bound_testAt_jets (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) :
    ∃ K > 0, ∀ (x : E) (r : ℝ), 0 < r → r ≤ 1 → ∀ j ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ j (testAt μ x r) y‖ ≤ K / r ^ k := by
  have hc : HasCompactSupport (unitTest μ) := ContDiffBump.hasCompactSupport_normed _
  obtain ⟨K, hK, hb⟩ := hc.exists_bound_iteratedFDeriv (unitTest_smooth μ) k
  refine ⟨K + 1, by positivity, ?_⟩
  intro x r hr hr₁ j hj y
  let D : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hD : ‖D‖ ≤ r⁻¹ := by
    calc
      ‖D‖ = r⁻¹ * ‖ContinuousLinearMap.id ℝ E‖ := by
        simp only [D, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      _ ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_pos.mpr hr).le
      _ = r⁻¹ := mul_one _
  change ‖iteratedFDeriv ℝ j (fun z => (unitTest μ ∘ D) (-x + z)) y‖ ≤ _
  rw [iteratedFDeriv_comp_add_left, D.iteratedFDeriv_comp_right (unitTest_smooth μ) _
    (by simp : (j : WithTop ℕ∞) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ K * (r⁻¹) ^ j := mul_le_mul (hb _ hj _) (pow_le_pow_left₀ (norm_nonneg _) hD j)
      (pow_nonneg (norm_nonneg _) _) hK
    _ ≤ (K + 1) * (r⁻¹) ^ k := mul_le_mul (by linarith)
      (pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hr, hr₁⟩) hj) (by positivity) (by positivity)
    _ = _ := by rw [inv_pow, div_eq_mul_inv]

/-- Uniform exponential control against unit-ball-supported tests of finite order. -/
def ShellDistributionDecay (μ : Measure E) (height u : E → ℝ) (k : ℕ) : Prop :=
  ∃ C > 0, ∃ b > 0, ∃ S : ℝ, ∀ x, S < height x → ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ →
    support ψ ⊆ closedBall x 1 → ∀ K : ℝ, (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ K) →
      |∫ y, ψ y * u y ∂μ| ≤ K * C * Real.exp (-b * height x)

/-- Smooth shell tests of fixed distributional order imply the scaled-average bound. -/
theorem ShellDistributionDecay.weakTestDecay {μ : Measure E} [μ.IsAddHaarMeasure]
    {height u : E → ℝ} {k : ℕ} (h : ShellDistributionDecay μ height u k) :
    WeakTestDecay μ (unitTest μ) height u := by
  obtain ⟨C, hC, b, hb, S, hs⟩ := h
  obtain ⟨K, hK, hjet⟩ := exists_bound_testAt_jets μ k
  refine ⟨K * C, mul_pos hK hC, b, hb, S, Module.finrank ℝ E + k, ?_⟩
  intro x hx r hr hr₁
  have h' := hs x hx (testAt μ x r) (testAt_smooth _ _ _)
    ((support_testAt_subset μ x hr).trans (closedBall_subset_closedBall hr₁))
    _ (hjet x r hr hr₁)
  rw [localTestAverage_eq_scaled_integral μ u x hr, abs_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  apply (mul_le_mul_of_nonneg_left h' (inv_pos.mpr (pow_pos hr _)).le).trans_eq
  rw [pow_add]
  ring

end BryantBlueprint
