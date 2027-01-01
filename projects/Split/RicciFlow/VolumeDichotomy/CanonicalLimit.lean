/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClassicalModel

/-! # A reference-tied candidate classical-model contract

The candidate below uses actual canonical metrics, one closed source, common
spatial embeddings across every finite ancient slab, and all spatial derivatives
uniformly on compact time windows. Equivalence with the manuscript's usual smooth
spacetime convergence (including time jets) is PENDING. Consequently the final
proposition is explicitly called `CandidateVolumeDichotomyStatement`; it is a
specification, not a theorem or an accepted exact classical-model interface.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]

/-- The pointed limit is the specified shrinker's actual canonical flow. -/
def pointedCanonicalSlab (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h : normalizedGradientRicciSoliton g f)
    (o : M) (n : ℕ) : PointedFlowData (I := 𝓘(ℝ, E)) (classicalSlab n) where
  M := M
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := o
  S := canonicalSolutionOn g f 1 h.1 h.2.1 (classicalSlab n)
  isSolution := canonicalSolutionOn_isSolutionOn g f 1 h.1 h.2.1 (classicalSlab n) (by
    intro t ht
    change 0 < 1 - 1 * t
    have ht0 : t ≤ 0 := ht.2
    linarith)

/-- Ordinary restricted pullback data with the actual limit family, and the
limit's time-zero metric as one fixed reference. Neither metric is a caller's
free choice. -/
def fixedReferenceMetricData
    {X : PointedFlowSeq (I := 𝓘(ℝ, E))}
    {L : PointedFlowData (I := 𝓘(ℝ, E)) X.D}
    (Φ : PointedCGHMaps X (L.atTime 0) id) (k : ℕ)
    (hσ : letI : TopologicalSpace (L.atTime 0).M := L.topology;
      IsSigmaCompact (Φ.source k)) :
    SourceDomainMetricData Φ k := by
  letI : TopologicalSpace L.M := L.topology
  letI : TopologicalSpace (L.atTime 0).M := L.topology
  letI : ChartedSpace E L.M := L.charted
  letI : IsManifold 𝓘(ℝ, E) ∞ L.M := L.smooth
  letI : T2Space L.M := L.t2
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  exact SourceDomainMetricData.ofRestrictPullback hσ
    (fun _ => by
      let sourceT2 : T2Space (sourceOpen Φ k) := by
        change T2Space (SourceDomain Φ k)
        exact sourceDomT2 Φ k
      exact @SmoothRiemannianMetric.restrictOpen E inferInstance inferInstance E
        inferInstance 𝓘(ℝ, E) L.M L.topology L.charted L.smooth inferInstance
        (L.S.family.metric 0) (sourceOpen Φ k) sourceT2)
    L.S.family.metric

/-- Candidate full geometric input. All slabs use the SAME source and the SAME
maps at the corresponding source indices. The only unfinished assertion is the
external equivalence of this concrete convergence contract to usual smooth
spacetime convergence. No volume conclusion is a field. -/
structure CandidateCanonicalLimitWitness
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h : normalizedGradientRicciSoliton g f) (o : M) where
  source : ClosedBlowupSource (E := E) (N := N)
  tail : ∀ n : ℕ, BlowupSlabTail source n
  commonMaps : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N (∞ : WithTop ℕ∞)
  maps : ∀ n : ℕ, PointedCGHMaps (tail n).pointedSeq
    ((pointedCanonicalSlab g f h o n).atTime 0) id
  common : ∀ n k, (maps n).partialDiffeomorph k = commonMaps ((tail n).offset + k)
  sigmaSource : ∀ n k,
    letI : TopologicalSpace ((pointedCanonicalSlab g f h o n).atTime 0).M :=
      (pointedCanonicalSlab g f h o n).topology
    IsSigmaCompact ((maps n).source k)
  convergence : ∀ n, SourceSpacetimeConvergenceData (maps n)
    (fun k => fixedReferenceMetricData (X := (tail n).pointedSeq)
      (L := pointedCanonicalSlab g f h o n) (maps n) k (sigmaSource n k))

/-- Proposed theorem TYPE only. Exact equivalence of the candidate model input
to the manuscript's classical singularity model remains pending; this definition
proves no volume dichotomy. The source is explicitly existential via its witness. -/
def CandidateVolumeDichotomyStatement [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h : FourDimensionalShrinker g f),
    (∃ o : M, Nonempty (CandidateCanonicalLimitWitness (N := N) g f h.normalized o)) →
      VolumeDichotomyConclusion g

end RicciFlow.VolumeDichotomy
