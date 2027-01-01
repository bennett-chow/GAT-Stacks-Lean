/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ChartFieldContinuity
import RicciFlow.Geometry.Operator.ChartEllipticity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence

/-! # Coordinate ellipticity from actual metric convergence on closed time windows

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `tendstoUniformlyOn_chartInvGram_closed_window` from
`chartInvGram_locally_uniform_of_metric_convergence` in
`Geometry/Flow/RicciFlow/Compactness/Metric/UniformTimeJetConvergence.lean`. Changes: uniform
convergence on a compact subset `K` of the chart target in place of locally uniform convergence;
DG's compact-exhaustion step is not needed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.CheegerGromovCompactness
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual coordinate Gram components of a Ricci flow are jointly continuous
on a closed time window away from the initial endpoint, including the final time. -/
theorem continuousOn_chartGram_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (p : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × E => chartGramOnE (S.base.metric q.1) p i j q.2)
      (Icc c b ×ˢ (extChartAt I p).target) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  have h := Perelman.CanonicalNeighborhood.FiniteHorn.solution_chartGram_jets_continuousOn_closed
    S hS hac hcb hslab hreg p 0 i j
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using
    (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.comp_continuousOn h

/-- Actual inverse metric components converge uniformly on compact coordinate
sets throughout the closed time window, rather than only at interior times. -/
theorem tendstoUniformlyOn_chartInvGram_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r (g n t) (S.base.metric t) R < ε)
    (p : M) (i j : Fin (Module.finrank ℝ E))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    TendstoUniformlyOn
      (fun n (q : ℝ × E) => chartInvGramOnE (g n q.1) p i j q.2)
      (fun q => chartInvGramOnE (S.base.metric q.1) p i j q.2) atTop (Icc c b ×ˢ K) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_chartInvGram_jets_of_metric_convergence_on_closed_interval
    S hS hac hcb hslab hreg g R isCompact_Icc Subset.rfl hconv p i j hK hKt 0
      (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro q hq
  have hh := hN n hn q.1 hq.1 q.2 hq.2
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hε)

/-- Actual metric convergence supplies both the uniform ellipticity constant and
symmetry needed by the cylinder estimates on every compact closed time window. -/
theorem exists_eventual_chart_ellipticity_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r (g n t) (S.base.metric t) R < ε)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    (∀ n t, t ∈ Icc c b → ∀ y ∈ K,
      (Matrix.of (fun i j => chartInvGramOnE (g n t) p i j y)).IsHermitian) ∧
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc c b, ∀ y ∈ K,
      ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, chartInvGramOnE (g n t) p i j y * z i * z j := by
  have hcont (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun q : ℝ × E => chartInvGramOnE (S.base.metric q.1) p i j q.2)
        (Icc c b ×ˢ K) :=
    RicciFlow.Geometry.Metric.continuousOn_chartInvGram_of_gram
      (fun q : ℝ × E => S.base.metric q.1) p Prod.snd
      (fun _ hq => hKt hq.2)
      (fun k l => (continuousOn_chartGram_closed_window S hS hac hcb hslab hreg p k l).mono
        (prod_mono_right hKt)) i j
  obtain ⟨hsymm, ell, hell, he⟩ :=
    RicciFlow.Geometry.Operator.exists_eventual_chart_inverse_gram_ellipticity
      (isCompact_Icc.prod hK) (fun n (q : ℝ × E) => g n q.1)
      (fun q => S.base.metric q.1) p Prod.snd (fun _ hq => hKt hq.2) hcont
      (fun i j => tendstoUniformlyOn_chartInvGram_closed_window
        S hS hac hcb hslab hreg g R hconv p i j hK hKt)
  refine ⟨fun n t ht y hy => hsymm n (t, y) ⟨ht, hy⟩, ell, hell, ?_⟩
  filter_upwards [he] with n hn
  exact fun t ht y hy => hn (t, y) ⟨ht, hy⟩

end RicciFlow.Geometry.Flow.Compactness
