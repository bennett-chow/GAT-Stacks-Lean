/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback

/-! # The original pointed metric sequence on each fixed exhaustion domain -/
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
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}

namespace ClosedPointedFlowLimit

/-- On a fixed exhaustion domain, use the original pulled-back metric whenever
its pointed map is defined there. Fill the finite initial prefix with the actual
restricted limit metric. The index is unchanged across all exhaustion domains. -/
def localMetric (L : ClosedPointedFlowLimit X g T hT) (k n : ℕ) (t : ℝ) :
    SmoothRiemannianMetric I (L.domain k) :=
  if hn : L.tail k ≤ n then
    localPullMetric (g (L.subseq n) t) (L.localMap k n hn) (L.localDiffeomorph k n hn)
  else (L.flow t).restrictOpen (L.domain k)

omit [I.Boundaryless] in
/-- Every late metric is exactly the pullback through the original pointed map,
with the original subsequence index, on the chosen exhaustion domain. -/
theorem localMetric_eq_pullback (L : ClosedPointedFlowLimit X g T hT)
    (k n : ℕ) (hn : L.tail k ≤ n) (t : ℝ) :
    L.localMetric k n t =
      localPullMetric (g (L.subseq n) t) (L.localMap k n hn) (L.localDiffeomorph k n hn) := by
  simp only [localMetric, dite_eq_left hn]

omit [I.Boundaryless] in
/-- The totalized sequence has the original intrinsic metric convergence,
uniformly on the entire original closed time slab, without reindexing. -/
theorem localMetric_converges (L : ClosedPointedFlowLimit X g T hT)
    (k : ℕ) (K : Set (L.domain k)) (hK : IsCompact K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-T) 0,
      metricDerivNormSupOn K p (L.localMetric k n t)
        ((L.flow t).restrictOpen (L.domain k))
        (L.space.metric.restrictOpen (L.domain k)) < ε := by
  obtain ⟨N, hN⟩ := L.converges k K hK p ε hε
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨htail, ht⟩ := hN n hn
  simpa only [L.localMetric_eq_pullback k n htail] using ht

/-- The actual limit flow restricted to any exhaustion domain remains a Ricci
flow on the same closed time interval. -/
theorem restricted_isSolutionOn (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    IsSolutionOn ({ base.metric := fun t => (L.flow t).restrictOpen (L.domain k) } :
      SolutionOn (I := I) (M := L.domain k)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := by
  let : SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
  exact isSolutionOn_restrictOpen _ L.solution (L.domain k)

/-- If the original metrics solve Ricci flow, every totalized local metric also
solves it. Late inputs use local pullback naturality and the finite prefix uses
the actual restricted limit flow. -/
theorem localMetric_isSolutionOn (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith)))) (k n : ℕ) :
    IsSolutionOn ({ base.metric := L.localMetric k n } :
      SolutionOn (I := I) (M := L.domain k)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := by
  change IsSolutionOn ({ base.metric := fun t => L.localMetric k n t } :
    SolutionOn (I := I) (M := L.domain k)
      (RealTimeInterval.closed (-T) 0 (by linarith)))
  by_cases hn : L.tail k ≤ n
  · simpa only [localMetric, dite_eq_left hn, SolutionOn.localPullback] using
      (hg (L.subseq n)).localPullback (L.localMap k n hn) (L.localDiffeomorph k n hn)
  · simpa only [localMetric, dite_eq_right hn] using L.restricted_isSolutionOn k

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
