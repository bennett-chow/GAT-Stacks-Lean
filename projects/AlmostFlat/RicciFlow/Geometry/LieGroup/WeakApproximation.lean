/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MollifiedDefect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Actual smooth approximations of a continuous weak Maurer–Cartan form -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5
open Filter MeasureTheory Set Metric
open scoped Topology Convolution Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Continuous compactly supported weak MC coefficients admit actual globally
smooth uniformly convergent approximations, one common coefficient bound, and
actual defect bounds `(n+1)⁻¹ ‖u‖ ‖v‖` on a fixed smaller ball. -/
theorem exists_smooth_approximation_of_weak_maurerCartan
    {omega : P → P →L[ℝ] E} (homega : Continuous omega) (hc : HasCompactSupport omega)
    {R : ℝ} (hR : 0 < R)
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega (ball (0 : P) (2 * R)) μ) :
    ∃ M ≥ 0, ∃ a : ℕ → P → P →L[ℝ] E,
      (∀ n, ContDiff ℝ ∞ (a n)) ∧ (∀ n x, ‖a n x‖ ≤ M) ∧
      TendstoUniformly a omega atTop ∧
      ∀ n, ∀ x ∈ ball (0 : P) R, ∀ u v : P,
        ‖maurerCartanDefect (I := I) (G := G) (a n) x u v‖ ≤
          (1 / ((n : ℝ) + 1)) * ‖u‖ * ‖v‖ := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ρ : ℕ → ℝ := fun n => (R / 2) * δ n
  have hρ (n : ℕ) : 0 < ρ n := mul_pos (half_pos hR) (hδ n)
  have hρle (n : ℕ) : ρ n ≤ R / 2 := mul_le_of_le_one_right (half_pos hR).le (hδle n)
  let φ : ℕ → ContDiffBump (0 : P) := fun n =>
    ⟨ρ n / 2, ρ n, half_pos (hρ n), half_lt_self (hρ n)⟩
  have hφlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul (R / 2)
  have hsupport (n : ℕ) (x : P) (hx : x ∈ closedBall (0 : P) R) (y : P)
      (hy : x - y ∈ tsupport ((φ n).normed μ)) : y ∈ ball (0 : P) (2 * R) := by
    have hxy : dist y x ≤ ρ n := by
      simpa only [ContDiffBump.tsupport_normed_eq, mem_closedBall, dist_zero_right,
        dist_eq_norm, norm_sub_rev, sub_zero] using hy
    rw [mem_ball]
    calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ ρ n + R := add_le_add hxy hx
      _ ≤ R / 2 + R := by linarith [hρle n]
      _ < 2 * R := by linarith
  let b : ℕ → P → P →L[ℝ] E := fun n =>
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed homega.locallyIntegrable
  have hconv : TendstoUniformly b omega atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hφlim
      (hc.uniformContinuous_of_continuous homega)
  have hdefconv := tendstoUniformlyOn_maurerCartanDefectMap_normed_convolution
    homega hc hweak hφlim (isCompact_closedBall (0 : P) R) hsupport
  have hchoose (n : ℕ) : ∃ k : ℕ,
      (∀ x, dist (omega x) (b k x) < δ n) ∧
      ∀ x ∈ closedBall (0 : P) R,
        ‖maurerCartanDefectMap (I := I) (G := G) (b k) x‖ < δ n := by
    obtain ⟨k, hk, hk'⟩ := ((Metric.tendstoUniformly_iff.mp hconv (δ n) (hδ n)).and
      (Metric.tendstoUniformlyOn_iff.mp hdefconv (δ n) (hδ n))).exists
    exact ⟨k, hk, fun x hx => by simpa only [dist_zero_left] using hk' x hx⟩
  choose j hj hjdef using hchoose
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous homega
  have hC0 : 0 ≤ C := (norm_nonneg (omega 0)).trans (hC 0)
  refine ⟨C + 1, by positivity, (fun n => b (j n)), (fun n => hb (j n)), ?_, ?_, ?_⟩
  · intro n x
    calc
      ‖b (j n) x‖ = ‖(b (j n) x - omega x) + omega x‖ := by rw [sub_add_cancel]
      _ ≤ ‖b (j n) x - omega x‖ + ‖omega x‖ := norm_add_le _ _
      _ ≤ δ n + C := add_le_add
        (by simpa only [dist_eq_norm, norm_sub_rev] using (hj n x).le) (hC x)
      _ ≤ C + 1 := by linarith [hδle n]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hδlim (gt_mem_nhds hε)] with n hn
    intro x
    exact (hj n x).trans hn
  · intro n x hx u v
    change ‖maurerCartanDefectMap (I := I) (G := G) (b (j n)) x u v‖ ≤ _
    exact ((maurerCartanDefectMap (I := I) (G := G) (b (j n)) x).le_opNorm₂ u v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hjdef n x (ball_subset_closedBall hx)).le (norm_nonneg u))
        (norm_nonneg v))

end LieGroup
