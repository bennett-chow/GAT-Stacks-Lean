/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedMetric
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateDensity

/-! # Ellipticity and volume density bounds for the original pointed pullbacks -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}

/-- On each fixed compact chart set of an exhaustion domain and each closed
working time window, the original pointed pullbacks have common positive
ellipticity and volume density bounds. The same original index, embedding and
subsequence are used for every field. -/
theorem ClosedPointedFlowLimit.exists_eventual_coordinate_bounds
    (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) (p : L.domain k)
    {c : ℝ} (hc : -T < c) (hc0 : c < 0)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    ∃ ell δ : ℝ, 0 < ell ∧ 0 < δ ∧ ∃ N : ℕ, L.tail k ≤ N ∧
      (∀ t ∈ Icc c 0, ∀ y ∈ K,
        δ ≤ chartDensityOnE ((L.flow t).restrictOpen (L.domain k)) p y) ∧
      ∀ n ≥ N, ∀ hn : L.tail k ≤ n, ∀ t ∈ Icc c 0, ∀ y ∈ K,
        let m := localPullMetric (g (L.subseq n) t)
          (L.localMap k n hn) (L.localDiffeomorph k n hn)
        (Matrix.of (fun i j => chartInvGramOnE m p i j y)).IsHermitian ∧
        (∀ z : Fin (Module.finrank ℝ E) → ℝ,
          ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, chartInvGramOnE m p i j y * z i * z j) ∧
        δ ≤ chartDensityOnE m p y := by
  let : SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
  let S : SolutionOn (I := I) (M := L.domain k)
      (RealTimeInterval.closed (-T) 0 (by linarith)) :=
    { base.metric := fun t => (L.flow t).restrictOpen (L.domain k) }
  have hS : IsSolutionOn S := L.restricted_isSolutionOn k
  have hconv : ∀ Q : Set (L.domain k), IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c 0,
        metricDerivNormSupOn Q r (L.localMetric k n t) (S.base.metric t)
          (L.space.metric.restrictOpen (L.domain k)) < ε := by
    intro Q hQ r ε hε
    obtain ⟨N, hN⟩ := L.localMetric_converges k Q hQ r hε
    exact ⟨N, fun n hn t ht => hN n hn t ⟨hc.le.trans ht.1, ht.2⟩⟩
  obtain ⟨hsymm, ell, hell, he⟩ :=
    RicciFlow.Geometry.Flow.Compactness.exists_eventual_chart_ellipticity_closed_window
      S hS hc hc0 Subset.rfl Subset.rfl (L.localMetric k)
      (L.space.metric.restrictOpen (L.domain k)) hconv p hK hKt
  obtain ⟨δ, hδ, hlim, hρ⟩ :=
    RicciFlow.Geometry.Flow.Compactness.exists_eventual_chartDensity_lower_bound_closed_window
      S hS hc hc0 Subset.rfl Subset.rfl (L.localMetric k)
      (L.space.metric.restrictOpen (L.domain k)) hconv p hK hKt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and hρ)
  refine ⟨ell, δ, hell, hδ, max N (L.tail k), le_max_right _ _, hlim, ?_⟩
  intro n hn htail t ht y hy
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hb := And.intro (hsymm n t ht y hy)
    (And.intro ((hN n hnN).1 t ht y hy) ((hN n hnN).2 t ht y hy))
  simpa only [L.localMetric_eq_pullback k n htail] using hb

end RicciFlow.Pseudolocality.Compactness
