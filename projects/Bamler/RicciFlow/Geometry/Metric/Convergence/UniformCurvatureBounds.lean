/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.UniformQuadraticBounds
import DifferentialGeometry.Geometry.Metric.Convergence.Time.CompactBounds
import DifferentialGeometry.Geometry.Curvature.Bounds.MetricDerivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # Uniform curvature bounds from smooth metric convergence

The limit's metric derivatives are bounded using its smoothness on the whole
compact window. The approximating metrics inherit these bounds from convergence.
No curvature bound for the approximating family is an input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Uniform convergence through order `p` bounds the actual metric derivatives
of all sufficiently late metrics throughout the compact space/time window. -/
theorem exists_eventually_uniform_metricCovDerivNorm_bound
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D G) {a b : ℝ} (hreg : Icc a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ)
    {gSeq : ℕ → ℝ → SmoothRiemannianMetric I M}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K p (gSeq i t) (G t) R < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
      metricCovDerivNorm q (gSeq i t) R x ≤ B := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C, hC, hb⟩ := exists_metricCovDerivNorm_bound_on_compact_regular G hG hreg R hK p
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [hc 1 zero_lt_one] with i hi
  intro t ht q hq x hx
  exact (covNorm_le_add q (gSeq i t) (G t) R x).trans
    (add_le_add (hb q hq t ht x hx)
      ((derivNorm_le_sup hK hq _ _ _ hx).trans (hi t ht).le))

/-- Uniform convergence through order `j+2` gives a uniform intrinsic curvature
derivative bound of order `j`. Both constants and the index are derived. -/
theorem exists_eventually_uniform_curvDerivNorm_bound
    [BoundarylessManifold I M]
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D G) {a b : ℝ} (hreg : Icc a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (j : ℕ)
    {gSeq : ℕ → ℝ → SmoothRiemannianMetric I M}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K (j+2) (gSeq i t) (G t) R < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm j (gSeq i t) x ≤ C := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨B, hB, hb⟩ := exists_eventually_uniform_metricCovDerivNorm_bound hG hreg R hK (j+2) hc
  have hcont := metricTensor_cont_restrict_of_metricFamilySmoothOn G hG
    (fun _ ht => D.regular_subset (hreg ht))
  have hc0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K 0 (gSeq i t) (G t) R < ε := by
    intro ε hε
    filter_upwards [hc (ε/2) (by positivity)] with i hi
    intro t ht
    apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K 0 _ _ _
      (ε/2) (by positivity) ?_) (by linarith)
    intro q hq x hx
    exact (derivNorm_le_sup hK (hq.trans (Nat.zero_le _)) _ _ _ hx).trans (hi t ht).le
  obtain ⟨L, hL, hl⟩ := exists_eventually_uniform_metric_equivalence isCompact_Icc hK hcont hc0
  obtain ⟨C, hC, hbound⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_on_compact_of_metric_jets R hK j L B hL hB.le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, hl] with i hi hli
  intro t ht x hx
  have h := hbound (gSeq i t) x hx ((hli t ht).2 x hx) (fun q hq => hi t ht q hq x hx)
  simpa only [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq] using h

end DifferentialGeometry.CheegerGromovCompactness
