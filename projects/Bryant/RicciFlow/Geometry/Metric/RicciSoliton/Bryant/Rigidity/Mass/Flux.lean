/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Contracts
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The four-dimensional Euclidean ADM flux

We parametrize the sphere of radius r by the Euclidean unit sphere. Its area element is
r³ times the angular measure associated to Euclidean Lebesgue measure.
-/
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace BryantBlueprint

/-- Standard Cartesian coordinate vector. -/
def coordinateAxis (i : Fin 4) : Euc 4 := PiLp.single 2 i 1

@[simp] theorem norm_coordinateAxis (i : Fin 4) : ‖coordinateAxis i‖ = 1 := by
  simp [coordinateAxis, PiLp.norm_single]

/-- Angular integrand of the Euclidean ADM flux, including the contraction with the normal. -/
def admDensity (G : Fin 4 → Fin 4 → Euc 4 → ℝ) (r : ℝ) (θ : sphere (0 : Euc 4) 1) : ℝ :=
  ∑ i, ∑ j, (fderiv ℝ (G i j) (r • (θ : Euc 4)) (coordinateAxis j) -
    fderiv ℝ (G j j) (r • (θ : Euc 4)) (coordinateAxis i)) * inner ℝ (θ : Euc 4) (coordinateAxis i)

/-- The unnormalized ADM boundary integral at a positive Euclidean radius. -/
def admFlux (G : Fin 4 → Fin 4 → Euc 4 → ℝ) (r : ℝ) : ℝ :=
  r ^ 3 * ∫ θ, admDensity G r θ ∂(volume : Measure (Euc 4)).toSphere

/-- With the usual four-dimensional normalization, mass m means convergence of the
coordinate flux to 6 |S³| m in the specified asymptotically Euclidean chart. -/
def HasADMMass (G : Fin 4 → Fin 4 → Euc 4 → ℝ) (m : ℝ) : Prop :=
  Tendsto (admFlux G) atTop (𝓝 (6 * (volume : Measure (Euc 4)).toSphere.real univ * m))

/-- Bound the angular integrand by a uniform bound on all metric-component differentials. -/
theorem norm_admDensity_le (G : Fin 4 → Fin 4 → Euc 4 → ℝ) (r H : ℝ)
    (θ : sphere (0 : Euc 4) 1) (h : ∀ i j, ‖fderiv ℝ (G i j) (r • (θ : Euc 4))‖ ≤ H) :
    ‖admDensity G r θ‖ ≤ 32 * H := by
  have hθ : ‖(θ : Euc 4)‖ = 1 := by simp
  have hD (i j k : Fin 4) : ‖fderiv ℝ (G i j) (r • (θ : Euc 4)) (coordinateAxis k)‖ ≤ H :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using h i j)
  have hN (i : Fin 4) : ‖inner ℝ (θ : Euc 4) (coordinateAxis i)‖ ≤ 1 := by
    simpa [hθ] using norm_inner_le_norm (𝕜 := ℝ) (θ : Euc 4) (coordinateAxis i)
  unfold admDensity
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (H + H) := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _) (hN i)).trans
      exact (norm_sub_le _ _).trans (add_le_add (hD i j j) (hD j j i))
    _ = _ := by simp; ring

/-- First derivatives of order O(r⁻⁴) make the ADM mass zero. -/
theorem hasADMMass_zero_of_derivative_bound (G : Fin 4 → Fin 4 → Euc 4 → ℝ)
    {C S : ℝ} (h : ∀ x : Euc 4, S < ‖x‖ → ∀ i j, ‖fderiv ℝ (G i j) x‖ ≤ C / ‖x‖ ^ 4) :
    HasADMMass G 0 := by
  let μ := (volume : Measure (Euc 4)).toSphere
  have hbound : ∀ᶠ r : ℝ in atTop, ‖admFlux G r‖ ≤ (32 * C * μ.real univ) / r := by
    filter_upwards [eventually_gt_atTop (max 0 S)] with r hr
    have hr₀ := lt_of_le_of_lt (le_max_left 0 S) hr
    have hS := lt_of_le_of_lt (le_max_right 0 S) hr
    have hi : ‖∫ θ, admDensity G r θ ∂μ‖ ≤ (32 * (C / r ^ 4)) * μ.real univ := by
      apply norm_integral_le_of_norm_le_const
      apply Filter.Eventually.of_forall
      intro θ
      apply norm_admDensity_le
      have hθ : ‖(θ : Euc 4)‖ = 1 := by simp
      have hrad : ‖r • (θ : Euc 4)‖ = r := by
        rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos hr₀]
      simpa only [hrad] using h (r • (θ : Euc 4)) (by rw [hrad]; exact hS)
    rw [admFlux, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hr₀]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ r ^ 3)).trans_eq (by field_simp)
  unfold HasADMMass
  rw [mul_zero, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun r => norm_nonneg (admFlux G r)) hbound
  change Tendsto (fun r : ℝ => (32 * C * μ.real univ) / r) _ _
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (32 * C * μ.real univ)

end BryantBlueprint
