/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ActualFlowLimit

/-! # One complete pointed Ricci flow limit on a closed backward slab -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Common witnesses for an actual complete connected limit through time zero.
The source sequence and its entire metric family are parameters. Every local
map is the restriction of the same pointed map on the same subsequence. -/
structure ClosedPointedFlowLimit (X : PointedRiemannianSeq.{u, uE, uH} I)
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M) (T : ℝ) (hT : 0 < T) where
  /-- The single extracted index map for every convergence statement. -/
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  /-- The complete pointed terminal limit manifold and metric. -/
  space : PointedRiemannianManifold.{u, uE, uH} I
  /-- The common pointed smooth convergence maps on expanding domains. -/
  maps : PointedRiemannianConvergenceMaps X space subseq
  /-- Intrinsic terminal metric convergence through those same maps. -/
  metricConvergence : MetricConvergenceData maps
  canonical : ∀ i, metricConvergence.domain i =
    CanonicalMetricCompactness.canonicalSourceData maps i
  complete : MetricComplete space
  connected : ConnectedSpace space.M
  captures : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    riemannianClosedBallOf (X.obj (subseq i)).metric (X.obj (subseq i)).basepoint R ⊆ maps.target i
  /-- The nested canonical open-ball exhaustion of the limit. -/
  domain : ℕ → Opens space.M
  /-- The common source-domain threshold for each exhaustion domain. -/
  tail : ℕ → ℕ
  domain_eq_ball : ∀ k, (domain k : Set space.M) =
    riemannianBallOf space.metric space.basepoint (((k + 1 : ℕ) : ℝ) / 2)
  monotone : Monotone domain
  covers : ∀ x : space.M, ∃ k, x ∈ domain k
  in_source : ∀ k i, tail k ≤ i → (domain k : Set space.M) ⊆ maps.source i
  /-- Restrictions of the same pointed maps to each exhaustion domain. -/
  localMap : ∀ k i, tail k ≤ i → domain k → (X.obj (subseq i)).M
  localDiffeomorph : ∀ k i (hi : tail k ≤ i), IsLocalDiffeomorph I I ∞ (localMap k i hi)
  localMap_eq : ∀ k i (hi : tail k ≤ i) (z : domain k), localMap k i hi z = maps.map i z
  /-- The actual limiting metric family on the original limit manifold. -/
  flow : ℝ → SmoothRiemannianMetric I space.M
  terminal : flow 0 = space.metric
  solution : IsSolutionOn ({ base.metric := flow } : SolutionOn (I := I) (M := space.M)
    (RealTimeInterval.closed (-T) 0 (by linarith)))
  slice_complete : ∀ t ∈ Icc (-T) 0, RiemannianMetricComplete (flow t)
  converges : ∀ k (K : Set (domain k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : tail k ≤ i, ∀ t ∈ Icc (-T) 0,
      metricDerivNormSupOn K p
        (localPullMetric (g (subseq i) t) (localMap k i hi) (localDiffeomorph k i hi))
        ((flow t).restrictOpen (domain k)) (space.metric.restrictOpen (domain k)) < η

end RicciFlow.Pseudolocality.Compactness
