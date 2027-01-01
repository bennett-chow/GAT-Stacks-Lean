/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence

/-! # Quadratic metric bounds uniform over compact time windows

The convergence index is chosen after the entire space/time window is fixed.
No exchange of pointwise-in-time and uniform convergence quantifiers is used.
-/

set_option autoImplicit false
noncomputable section
open Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Uniform C0 metric convergence gives one quadratic comparison on the whole
compact time window and compact spatial set. -/
theorem eventually_quadratic_bounds_on_time_window
    {gSeq : ℕ → ℝ → SmoothRiemannianMetric I M}
    {G : ℝ → SmoothRiemannianMetric I M} {R : SmoothRiemannianMetric I M}
    {J : Set ℝ} (hJ : IsCompact J) {K : Set M} (hK : IsCompact K)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (G t) x))
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ t ∈ J,
      metricDerivNormSupOn K 0 (gSeq i t) (G t) R < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ J, ∀ x ∈ K, ∀ v : TangentSpace I x,
      (1-ε)*(G t).inner x v v ≤ (gSeq i t).inner x v v ∧
      (gSeq i t).inner x v v ≤ (1+ε)*(G t).inner x v v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C, hC, hcompare⟩ := exists_metric_uniform_equivalent_on_compact G R hJ hK hG
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hnC : 0 ≤ n*C := mul_nonneg hn hCpos.le
  filter_upwards [hconv (ε/(n*C+1)) (by positivity)] with i hi
  intro t ht x hx v
  have hpoint := (derivNorm_le_sup hK (le_refl 0) (gSeq i t) (G t) R hx).trans_lt (hi t ht)
  have hbound := metricQuadFormDiff_le_metricDerivNorm (gSeq i t) (G t) R x v
  change |(gSeq i t).inner x v v - (G t).inner x v v| ≤
    n*metricDerivNorm 0 (gSeq i t) (G t) R x*R.inner x v v at hbound
  have hnn : 0 ≤ (G t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((G t).pos x v hv).le
  have href : R.inner x v v ≤ C*(G t).inner x v v := by
    have hh := mul_le_mul_of_nonneg_left ((hcompare t ht).2 x hx v).1 hCpos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] using hh
  have hsmall : n*C*metricDerivNorm 0 (gSeq i t) (G t) R x ≤ ε := by
    calc
      _ ≤ n*C*(ε/(n*C+1)) := mul_le_mul_of_nonneg_left hpoint.le hnC
      _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < n*C+1)]
        nlinarith
  have hb : |(gSeq i t).inner x v v - (G t).inner x v v| ≤ ε*(G t).inner x v v :=
    hbound.trans (calc
      _ ≤ n*metricDerivNorm 0 (gSeq i t) (G t) R x*(C*(G t).inner x v v) :=
        mul_le_mul_of_nonneg_left href (mul_nonneg hn (Real.sqrt_nonneg _))
      _ = (n*C*metricDerivNorm 0 (gSeq i t) (G t) R x)*(G t).inner x v v := by ring
      _ ≤ ε*(G t).inner x v v := mul_le_mul_of_nonneg_right hsmall hnn)
  have habs := abs_le.mp hb
  exact ⟨by nlinarith [habs.1], by nlinarith [habs.2]⟩

/-- One uniform comparison with the fixed reference metric, independent of both
time and every sufficiently large sequence index. -/
theorem exists_eventually_uniform_metric_equivalence
    {gSeq : ℕ → ℝ → SmoothRiemannianMetric I M}
    {G : ℝ → SmoothRiemannianMetric I M} {R : SmoothRiemannianMetric I M}
    {J : Set ℝ} (hJ : IsCompact J) {K : Set M} (hK : IsCompact K)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (G t) x))
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ t ∈ J,
      metricDerivNormSupOn K 0 (gSeq i t) (G t) R < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ J,
      MetricUniformEquivalentOn K R (gSeq i t) C := by
  obtain ⟨L, hL, hcompare⟩ := exists_metric_uniform_equivalent_on_compact G R hJ hK hG
  refine ⟨L*2, by linarith, ?_⟩
  filter_upwards [eventually_quadratic_bounds_on_time_window hJ hK hG hconv
    (by norm_num : (0 : ℝ) < 1/2)] with i hi
  intro t ht
  apply (hcompare t ht).trans
  refine ⟨by norm_num, fun x hx v => ?_⟩
  have h := hi t ht x hx v
  have hnn : 0 ≤ (G t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((G t).pos x v hv).le
  constructor <;> norm_num at * <;> nlinarith [h.1, h.2]
end DifferentialGeometry.CheegerGromovCompactness
