/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Submanifold.Gauss
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for the regularity of tangent flows of surfaces

The Gauss equation bounds the intrinsic curvature in principal directions.
Further lemmas concern the radial estimate, a finite choice of scale,
the boundary turning of a cut, disk topology and the signed spherical area.
These statements do not assert convergence of the evolving surfaces.
-/

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace RicciFlow.MeanCurvature

section Gauss

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The intrinsic curvature term in the integral estimate for the full shape operator. -/
-- BEGIN READER gauss_absolute
theorem gauss_absolute [T2Space N] [T2Space M]
    {g : SmoothRiemannianMetric IN N} {G : SmoothRiemannianMetric I M} {f : N → M}
    (hf : ContMDiff IN I ∞ f)
    (hmetric : ∀ (x : N) (u v : TangentSpace IN x),
      G.inner (f x) (mfderiv IN I f x u) (mfderiv IN I f x v) = g.inner x u v)
    (a : N) (X Y : TangentSpace IN a) (ν : TangentSpace I (f a)) (k l : ℝ)
    (hflat : Curvature.metricRm04StandardAt G (f a)
      (mfderiv IN I f a X) (mfderiv IN I f a Y)
      (mfderiv IN I f a Y) (mfderiv IN I f a X) = 0)
    (hunit : G.inner (f a) ν ν = 1)
    (hx : secondFundamentalFormAmbientAt g G f a X X = (-k) • ν)
    (hy : secondFundamentalFormAmbientAt g G f a Y Y = (-l) • ν)
    (hxy : secondFundamentalFormAmbientAt g G f a X Y = 0) :
    |Curvature.metricRm04StandardAt g a X Y Y X| ≤ (k ^ 2 + l ^ 2) / 2 := by
  rw [gauss_equation_of_inner_map hf hmetric, hflat, hx, hy, hxy, map_zero,
    zero_apply, (G.inner (f a)).map_smul,
    smul_apply, (G.inner (f a) ν).map_smul, hunit]
  simp only [smul_eq_mul, mul_one, neg_mul_neg]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (k + l)], by nlinarith [sq_nonneg (k - l)]⟩
-- END READER gauss_absolute

end Gauss

/-- The radial first-variation error is absorbed by the square of the mean curvature. -/
-- BEGIN READER logarithmic_tilt
theorem logarithmic_tilt (t h : ℝ) :
    t ^ 2 - h ^ 2 / 4 ≤ 2 * t ^ 2 - h * t := by
  nlinarith [sq_nonneg (t - h / 2)]
-- END READER logarithmic_tilt

/-- A fixed finite list of radii suffices when the total tilt is controlled. -/
-- BEGIN READER quiet_annulus
theorem quiet_annulus {ι : Type*} (s : Finset ι) (tilt : ι → ℝ) (δ : ℝ)
    (h : ∑ i ∈ s, tilt i < s.card * δ) :
    ∃ i ∈ s, tilt i < δ := by
  by_contra! hall
  have le : ∑ _i ∈ s, δ ≤ ∑ i ∈ s, tilt i := Finset.sum_le_sum hall
  rw [Finset.sum_const, nsmul_eq_mul] at le
  exact h.not_ge le
-- END READER quiet_annulus

/-- The normal curvature and the radial tilt only cost three units of
weighted absolute normal curvature in the comparison with ambient turning. -/
-- BEGIN READER boundary_turning
theorem boundary_turning (c k h t g : ℝ)
    (hg : 0 < g) (hg' : g ≤ 1) (ht : |t| ≤ 1)
    (hr : 0 ≤ g * k + h * t) (hc : c ^ 2 = k ^ 2 + h ^ 2) :
    c ≤ k + 3 * (|h| / g) := by
  have upper : c ≤ |k| + |h| := by
    by_contra! bad
    nlinarith [sq_abs k, sq_abs h, mul_nonneg (abs_nonneg k) (abs_nonneg h),
      mul_pos (sub_pos.mpr bad) (show 0 < c + (|k| + |h|) by linarith [abs_nonneg k, abs_nonneg h])]
  have small : |h| ≤ |h| / g := by
    apply (le_div_iff₀ hg).mpr
    exact mul_le_of_le_one_right (abs_nonneg h) hg'
  have low : -k ≤ |h| / g := by
    apply (le_div_iff₀ hg).mpr
    have aux := (le_abs_self (h * t)).trans ((abs_mul h t).le.trans
      (mul_le_of_le_one_right (abs_nonneg h) ht))
    linarith
  rcases le_total 0 k with hpos | hneg
  · rw [abs_of_nonneg hpos] at upper
    linarith [abs_nonneg h]
  · rw [abs_of_nonpos hneg] at upper
    linarith
-- END READER boundary_turning

/-- On a unit sphere the inward conormal coefficient is k and the coefficient
along the surface normal is h. The exact radial identity saves one unit of
absolute normal curvature compared with the preceding estimate. -/
-- BEGIN READER spherical_boundary_turning
theorem spherical_boundary_turning (c k h t g : ℝ)
    (hg : 0 < g) (ht : g ^ 2 + t ^ 2 = 1)
    (hr : g * k - h * t = 1) (hc : c ^ 2 = k ^ 2 + h ^ 2) :
    c ≤ k + 2 * (|h| / g) := by
  have hrad : g * k = 1 + h * t := by linarith
  have ht' : |t| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg g], by nlinarith [sq_nonneg g]⟩
  have hprod : |h * t| ≤ |h| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg h) ht'
  have hid : (g * c) ^ 2 = 1 + 2 * (h * t) + h ^ 2 := by
    calc
      _ = (g * k) ^ 2 + g ^ 2 * h ^ 2 := by rw [mul_pow, hc]; ring
      _ = (1 + h * t) ^ 2 + (1 - t ^ 2) * h ^ 2 := by
        rw [hrad, show g ^ 2 = 1 - t ^ 2 by linarith]
      _ = _ := by ring
  have hab : g * c ≤ 1 + |h| := by
    by_contra! bad
    have hp : 0 < g * c + (1 + |h|) := by linarith [abs_nonneg h]
    nlinarith [mul_pos (sub_pos.mpr bad) hp, sq_abs h, (abs_le.mp hprod).2]
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub, ← mul_div_assoc, sub_nonpos, le_div_iff₀ hg]
  nlinarith [(abs_le.mp hprod).1]
-- END READER spherical_boundary_turning

/-- The first coordinate counts handles, the second counts boundary circles.
The two curvature integrals have been divided by 2π. -/
-- BEGIN READER disk_from_turning
theorem disk_from_turning (g b : ℕ) (K B : ℝ) (hb : 1 ≤ b)
    (gb : K + B = 2 - 2 * (g : ℝ) - (b : ℝ))
    (hK : -(1 / 4 : ℝ) < K) (hB : (b : ℝ) / 4 ≤ B) :
    g = 0 ∧ b = 1 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have pos : 0 < 2 - 2 * (g : ℝ) - (b : ℝ) := by linarith
  have step : 2 * g + b < 2 := by
    have h : 2 * (g : ℝ) + (b : ℝ) < 2 := by linarith
    exact_mod_cast h
  omega
-- END READER disk_from_turning

/-- There can be no nonzero integral period in a small signed area difference. -/
-- BEGIN READER cap_period_zero
theorem cap_period_zero (u v p : ℝ) (m : ℤ)
    (h : u - v = (m : ℝ) * p) (hu : |u| < p / 2) (hv : |v| < p / 2) :
    u = v := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hu
  obtain ⟨kl, kr⟩ := abs_lt.mp hv
  have hp : 0 < p := by linarith
  have hm : m = 0 := by
    by_contra hne
    rcases (show m ≤ -1 ∨ 1 ≤ m by omega) with le | ge
    · have hn : (m : ℝ) ≤ -1 := by exact_mod_cast le
      linarith [mul_le_mul_of_nonneg_right hn hp.le]
    · have hn : (1 : ℝ) ≤ m := by exact_mod_cast ge
      linarith [mul_le_mul_of_nonneg_right hn hp.le]
  rw [hm, Int.cast_zero, zero_mul] at h
  exact sub_eq_zero.mp h
-- END READER cap_period_zero

/-- In the paired Hessian test for the square root of distance,
the angular numerator is nonpositive once the normal cosine reaches one third. -/
-- BEGIN READER paired_root_sign
theorem paired_root_sign (c : ℝ) (h : 1 / 3 ≤ c) (hu : c ≤ 1) :
    2 * (1 - c) - 3 / 2 * (1 - c ^ 2) ≤ 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
-- END READER paired_root_sign

/-- The paired logarithmic Hessian leaves at least half the gradient square. -/
-- BEGIN READER paired_log_gain
theorem paired_log_gain (c : ℝ) (h : 1 / 3 ≤ c) (hu : c ≤ 1) :
    2 * (1 - c) - 2 * (1 - c ^ 2) ≤ -(1 - c ^ 2) / 2 := by
  linarith [paired_root_sign c h hu]
-- END READER paired_log_gain

open MeasureTheory

/-- In the weighted Gauss–Bonnet estimate take u to be the cutoff times the
norm of curvature and v the reciprocal radius restricted to the annulus.
The weighted coarea bound and integrability are inputs. -/
-- BEGIN READER annular_curvature_bound
theorem annular_curvature_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v : α → ℝ) (B : ℝ)
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (he : Integrable (fun x => 8 * (u x * v x + v x ^ 2)) μ)
    (hcut : (∫ x, u x ^ 2 ∂μ) ≤ B + ∫ x, 8 * (u x * v x + v x ^ 2) ∂μ) :
    (∫ x, u x ^ 2 ∂μ) ≤ 2 * B + 80 * ∫ x, v x ^ 2 ∂μ := by
  have point : ∀ x, 2 * (8 * (u x * v x + v x ^ 2)) ≤
      u x ^ 2 + 80 * v x ^ 2 := by
    intro x
    nlinarith [sq_nonneg (u x - 8 * v x)]
  have bound := integral_mono (he.const_mul 2) (hu.add (hv.const_mul 80)) point
  simp only [integral_add' hu (hv.const_mul 80), integral_const_mul] at bound
  simp only [integral_const_mul] at hcut
  linarith
-- END READER annular_curvature_bound

/-- The logarithmic distance inequality forces a spectral gap on test functions.
The differential inequality is used only where the test function is nonzero.
Here F is the negative drift Laplacian of the logarithm, and b and d represent
the gradient norms of the test function and the logarithm respectively. -/
-- BEGIN READER separation_integral
theorem separation_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (η F b d : α → ℝ)
    (hm : Integrable (fun x => η x ^ 2) μ)
    (he : Integrable (fun x => b x ^ 2) μ)
    (hf : Integrable (fun x => η x ^ 2 * F x) μ)
    (hc : Integrable (fun x => 2 * η x * b x * d x) μ)
    (hl : ∀ x, η x ≠ 0 → (1 + d x ^ 2) / 2 ≤ F x)
    (parts : (∫ x, η x ^ 2 * F x ∂μ) ≤ ∫ x, 2 * η x * b x * d x ∂μ) :
    (∫ x, η x ^ 2 ∂μ) ≤ 4 * ∫ x, b x ^ 2 ∂μ := by
  have point : ∀ x, η x ^ 2 - 4 * b x ^ 2 ≤
      2 * (η x ^ 2 * F x - 2 * η x * b x * d x) := by
    intro x
    by_cases hz : η x = 0
    · rw [hz]
      nlinarith [sq_nonneg (b x)]
    have low := mul_le_mul_of_nonneg_left (hl x hz) (sq_nonneg (η x))
    nlinarith [sq_nonneg (η x * d x - 2 * b x)]
  have aux := integral_mono (hm.sub (he.const_mul 4)) ((hf.sub hc).const_mul 2) point
  simp only [integral_sub' hm (he.const_mul 4), integral_const_mul, integral_sub' hf hc] at aux
  linarith
-- END READER separation_integral

open Filter Topology

/-- A single surface with test masses approaching a positive value and
energies approaching zero cannot obey the gap for the whole sequence. -/
-- BEGIN READER no_uniform_separation_gap
theorem no_uniform_separation_gap (mass energy : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hm : Tendsto mass atTop (𝓝 a)) (he : Tendsto energy atTop (𝓝 0)) :
    ∃ n, 4 * energy n < mass n := by
  by_contra! h
  have aux := le_of_tendsto_of_tendsto hm (he.const_mul 4) (Eventually.of_forall h)
  linarith
-- END READER no_uniform_separation_gap

end RicciFlow.MeanCurvature
