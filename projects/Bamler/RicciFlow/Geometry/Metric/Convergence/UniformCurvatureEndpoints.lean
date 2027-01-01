/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.UniformCurvatureBounds
import DifferentialGeometry.Geometry.Metric.Convergence.Time.CompactBounds
import DifferentialGeometry.Geometry.Curvature.Bounds.MetricDerivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # Uniform curvature bounds through closed time endpoints

One fixed approximant supplies compact metric-derivative bounds from its smooth
time extension. Uniform convergence transfers these bounds to the positive
continuous limit and to the entire sequence tail.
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

/-- Uniform convergence transfers the compact jet bounds from a single smooth
approximating family to the limit and then to the entire tail. Only ordinary
smooth extensions of individual terms are required at the time endpoints. -/
theorem exists_eventually_uniform_metricCovDerivNorm_bound_of_extensions
    {G : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (R : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (p : ℕ)
    {gSeq : ℕ → ℝ → SmoothRiemannianMetric I M}
    (hext : ∀ i, ∃ (D : RealTimeInterval) (F : ℝ → SmoothRiemannianMetric I M),
      MetricFamilySmoothOn D F ∧ Icc a b ⊆ D.regular ∧ ∀ t ∈ Icc a b, F t = gSeq i t)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K p (gSeq i t) (G t) R < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
      metricCovDerivNorm q (gSeq i t) R x ≤ B := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨i₀, hi₀⟩ := (hc 1 zero_lt_one).exists
  obtain ⟨D, F, hF, hreg, heq⟩ := hext i₀
  obtain ⟨C, hC, hb⟩ := exists_metricCovDerivNorm_bound_on_compact_regular F hF hreg R hK p
  refine ⟨C+2, by positivity, ?_⟩
  filter_upwards [hc 1 zero_lt_one] with i hi
  intro t ht q hq x hx
  have hbase := hb q hq t ht x hx
  rw [heq t ht] at hbase
  have hanchor := (derivNorm_le_sup hK hq (gSeq i₀ t) (G t) R hx).trans (hi₀ t ht).le
  have htail := (derivNorm_le_sup hK hq (gSeq i t) (G t) R hx).trans (hi t ht).le
  have hlimit := covNorm_le_add q (G t) (gSeq i₀ t) R x
  rw [metricDerivNorm_symm q (G t) (gSeq i₀ t)] at hlimit
  have hfinal := covNorm_le_add q (gSeq i t) (G t) R x
  linarith

/-- The endpoint version of the intrinsic curvature bound. Each approximating
family has a genuine smooth extension; the positive limit is continuous on the
closed window. The bound and the uniform tail index are conclusions. -/
theorem exists_eventually_uniform_curvDerivNorm_bound_of_extensions
    [BoundarylessManifold I M]
    {G : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hcont : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Icc a b)
      (fun t x => metricTensorField (G t) x))
    (R : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (j : ℕ)
    {gSeq : ℕ → ℝ → SmoothRiemannianMetric I M}
    (hext : ∀ i, ∃ (D : RealTimeInterval) (F : ℝ → SmoothRiemannianMetric I M),
      MetricFamilySmoothOn D F ∧ Icc a b ⊆ D.regular ∧ ∀ t ∈ Icc a b, F t = gSeq i t)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K (j+2) (gSeq i t) (G t) R < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm j (gSeq i t) x ≤ C := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨B, hB, hb⟩ :=
    exists_eventually_uniform_metricCovDerivNorm_bound_of_extensions R hK (j+2) hext hc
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
