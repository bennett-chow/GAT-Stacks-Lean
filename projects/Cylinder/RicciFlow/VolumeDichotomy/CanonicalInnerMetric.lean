/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerMetricRescale

/-! # The canonical witness supplies the genuine inner metric comparisons

All metrics and comparison extensions in this module are constructed from the
one closed source and common maps already in CandidateCanonicalLimitWitness.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

namespace CandidateCanonicalLimitWitness
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

/-- Target domains are genuine open subsets of the original closed source. -/
theorem targetSigmaCompact (n : ℕ) : TargetIsSigmaCompact (W.maps n) :=
  fun j => DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E)
    ((W.maps n).target_open j)

/-- Native geometric cutoff extensions, with no new convergence data. -/
def comparisonBumps (n : ℕ) : BumpFamily (W.maps n) :=
  Classical.choice (nonempty_bumpFamily (W.maps n))

/-- Actual pulled-back source metrics extended from the comparison domains by
the native metric cutoff. Every fixed compact is eventually in the region of
exact agreement, uniformly for all times. -/
def metricExtension (n j : ℕ) (t : ℝ) : SmoothRiemannianMetric 𝓘(ℝ, E) M :=
  gSeqExt (W.maps n) ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
    (W.comparisonBumps n) (W.sigmaSource n) (W.targetSigmaCompact n) j t

/-- The original witness proves all-order spatial metric convergence uniformly
on every old canonical time window. This is a producer, not an additional
geometric convergence premise. -/
theorem metricExtension_converges
    (n : ℕ) {K : Set M} (hK : IsCompact K) (p : ℕ) {a b : ℝ}
    (hwin : Icc a b ⊆ (classicalSlab n).carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, K ⊆ (W.comparisonBumps n).grow j ∧ ∀ t ∈ Icc a b,
      metricDerivNormSupOn K p (W.metricExtension n j t)
        ((pointedCanonicalSlab g f hn o n).S.family.metric t)
        ((pointedCanonicalSlab g f hn o n).S.family.metric 0) < ε := by
  exact source_convergence_controls_metric_extensions (W.maps n)
    ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
    ((pointedCanonicalSlab g f hn o n).S.family.metric)
    (W.comparisonBumps n) (W.sigmaSource n) (W.targetSigmaCompact n)
    (W.convergence n) hK p hwin hε

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
