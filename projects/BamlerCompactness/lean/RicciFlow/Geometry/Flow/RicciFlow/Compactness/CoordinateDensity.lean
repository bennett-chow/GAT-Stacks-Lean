/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateEllipticity
import RicciFlow.Geometry.Metric.ChartDensityConvergence

/-! # Actual coordinate volume density bounds on closed Ricci flow time windows

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `tendstoUniformlyOn_chartDensity_closed_window` from
`chartInvGram_locally_uniform_of_metric_convergence` in
`Geometry/Flow/RicciFlow/Compactness/Metric/UniformTimeJetConvergence.lean`. Changes: the chart
density in place of the inverse Gram matrix, and uniform convergence on a compact subset `K` of the
chart target in place of locally uniform convergence; the hypotheses are taken over.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.CheegerGromovCompactness
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Intrinsic metric convergence gives uniform convergence of the actual
coordinate volume densities on each compact chart set and closed time window. -/
theorem tendstoUniformlyOn_chartDensity_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r (g n t) (S.base.metric t) R < ε)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    TendstoUniformlyOn (fun n (q : ℝ × E) => chartDensityOnE (g n q.1) p q.2)
      (fun q => chartDensityOnE (S.base.metric q.1) p q.2) atTop (Icc c b ×ˢ K) := by
  apply RicciFlow.Geometry.Metric.tendstoUniformlyOn_chartDensity_of_gram
    (isCompact_Icc.prod hK) (fun n (q : ℝ × E) => g n q.1)
    (fun q => S.base.metric q.1) p Prod.snd
    (fun i j => (continuousOn_chartGram_closed_window S hS hac hcb hslab hreg p i j).mono
      (prod_mono_right hKt))
  intro i j
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := chartGram_jets_uniform_of_metric_convergence
    g S.base.metric R hconv p i j hK hKt 0 (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro q hq
  have hh := hN n hn q.1 hq.1 q.2 hq.2
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hε)

/-- A single strictly positive lower bound for the actual coordinate volume
density holds throughout a compact closed time window for the limit metric and
all sufficiently late input metrics. This is the density bound used to convert
Riemannian mass bounds into coordinate slice-mass bounds. -/
theorem exists_eventual_chartDensity_lower_bound_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r (g n t) (S.base.metric t) R < ε)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Icc c b, ∀ y ∈ K, δ ≤ chartDensityOnE (S.base.metric t) p y) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc c b, ∀ y ∈ K, δ ≤ chartDensityOnE (g n t) p y := by
  have hc : ContinuousOn (fun q : ℝ × E => chartDensityOnE (S.base.metric q.1) p q.2)
      (Icc c b ×ˢ K) :=
    RicciFlow.Geometry.Metric.continuousOn_chartDensity_of_gram
      (fun q : ℝ × E => S.base.metric q.1) p Prod.snd
      (fun i j => (continuousOn_chartGram_closed_window S hS hac hcb hslab hreg p i j).mono
        (prod_mono_right hKt))
  have hp : ∀ q ∈ Icc c b ×ˢ K, 0 < chartDensityOnE (S.base.metric q.1) p q.2 := by
    intro q hq
    apply chartDensity_pos
    rw [trivializationAt_baseSet_eq_chartAt_source]
    simpa only [extChartAt_source] using (extChartAt I p).map_target (hKt hq.2)
  obtain ⟨δ, hδ, hlim, hseq⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_eventual_positive_lower_bound_of_uniform_limit
      (isCompact_Icc.prod hK) hc hp
      (tendstoUniformlyOn_chartDensity_closed_window S hS hac hcb hslab hreg g R hconv p hK hKt)
  refine ⟨δ, hδ, fun t ht y hy => hlim (t, y) ⟨ht, hy⟩, ?_⟩
  filter_upwards [hseq] with n hn
  exact fun t ht y hy => hn (t, y) ⟨ht, hy⟩

end RicciFlow.Geometry.Flow.Compactness
