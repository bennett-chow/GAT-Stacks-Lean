/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PointedComparisonGerms
import RicciFlow.VolumeDichotomy.CanonicalModelChartContinuity
import RicciFlow.VolumeDichotomy.JointMetricCovariantJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Convergence

/-! # Actual comparison-map coordinate jets construct the canonical model witness

The input records ordinary coefficient jets of the source metrics pulled
through the common spatial maps. The intrinsic convergence field is derived,
not supplied by the caller. Open-domain sigma compactness is automatic.
MSM135, tex/chapters/chapter3.tex, Definition `notes_and_commentary:lbl330`,
uses the corresponding fixed-reference covariant seminorms. The converse
recovery of mixed time jets is not asserted here.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle
variable {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{v, uE, uH} (I := I)} {σ : ℕ → ℕ}

/-- Finite ordinary coordinate data covering one compact set on one closed
slab. Coefficients use the actual source metric and comparison differential. -/
structure PointedSpatialJetAtlas (Φ : PointedCGHMaps X P σ)
    (gInf : ℝ → SmoothRiemannianMetric I P.M) (J : Set ℝ) (C : Set P.M) where
  size : ℕ
  center : Fin size → P.M
  coordOpen : Fin size → Set E
  coordCompact : Fin size → Set E
  isOpen : ∀ a, IsOpen (coordOpen a)
  target : ∀ a, coordOpen a ⊆ (extChartAt I (center a)).target
  isCompact : ∀ a, IsCompact (coordCompact a)
  compact_subset : ∀ a, coordCompact a ⊆ coordOpen a
  covers : C ⊆ ⋃ a, (extChartAt I (center a)).symm '' coordCompact a
  gram_convergence : ∀ a i j, ∀ K : Set E, IsCompact K → K ⊆ coordOpen a →
    ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (pointedComparisonGram Φ n t (center a) i j) y -
        iteratedFDeriv ℝ r (chartGramOnE (gInf t) (center a) i j) y‖ ≤ ε

/-- Add model regularity to the raw ordinary comparison atlas. For the
canonical family this additional regularity is proved automatically below. -/
structure PointedSpatialAtlas (Φ : PointedCGHMaps X P σ)
    (gInf : ℝ → SmoothRiemannianMetric I P.M) (J : Set ℝ) (C : Set P.M)
    extends PointedSpatialJetAtlas Φ gInf J C where
  model_continuity : ∀ a i j, ∀ r : ℕ, ContinuousOn
    (fun z : ℝ × E => iteratedFDeriv ℝ r (chartGramOnE (gInf z.1) (center a) i j) z.2)
    (J ×ˢ coordOpen a)

omit [NeZero (Module.finrank ℝ E)] in
/-- Raw ordinary chart jets give the actual global extension seminorms.
The extension agrees locally with the raw pullback on every retained compact. -/
theorem PointedSpatialAtlas.extension_bounds
    {Φ : PointedCGHMaps X P σ} {gInf : ℝ → SmoothRiemannianMetric I P.M}
    {J : Set ℝ} {C : Set P.M} (A : PointedSpatialAtlas Φ gInf J C)
    (hJ : IsCompact J) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (r : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
      metricDerivNormSupOn C r (gSeqExt Φ R bf hsrc htgt n t) (gInf t) R < ε := by
  apply uniform_metricDerivNormSupOn_of_finite_spatial_chart_jets
    (fun n t => gSeqExt Φ R bf hsrc htgt n t) gInf R A.center hJ
    A.coordOpen A.coordCompact A.isOpen A.target A.isCompact A.compact_subset
    ?_ A.model_continuity C A.covers r
  intro a i j K hK hKW d ε hε
  obtain ⟨N₁, hN₁⟩ := A.gram_convergence a i j K hK hKW d ε hε
  have hCK : IsCompact ((extChartAt I (A.center a)).symm '' K) :=
    hK.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) (A.center a)).mono (hKW.trans (A.target a)))
  obtain ⟨N₂, hN₂⟩ := bf.grow_cover _ hCK
  refine ⟨max N₁ N₂, fun n hn t ht y hy => ?_⟩
  have hg := gSeqExt_comparisonGram_germ Φ R bf hsrc htgt n t (A.center a) i j
    (A.target a (hKW hy)) (hN₂ n ((le_max_right N₁ N₂).trans hn) ⟨y, hy, rfl⟩)
  rw [(hg.iteratedFDeriv ℝ d).self_of_nhds]
  exact hN₁ n ((le_max_left N₁ N₂).trans hn) t ht y hy

omit [NeZero (Module.finrank ℝ E)] in
/-- A finite-atlas ordinary comparison on each compact slab constructs the
native source convergence record, including uniformity through endpoints. -/
theorem sourceSpacetimeConvergence_of_spatial_atlases
    (Φ : PointedCGHMaps X P σ) (R : SmoothRiemannianMetric I P.M)
    (gInf : ℝ → SmoothRiemannianMetric I P.M)
    (hatlas : ∀ C : Set P.M, IsCompact C → ∀ a b : ℝ, Icc a b ⊆ X.D.carrier →
      Nonempty (PointedSpatialAtlas Φ gInf (Icc a b) C)) :
    SourceSpacetimeConvergenceData Φ
      (fun k => SourceDomainMetricData.ofRestrictPullback
        (pointedCGHMaps_source_isSigmaCompact Φ k)
        (fun _ => sourceMetricRestriction Φ R k) gInf) := by
  let hsrc : SourceIsSigmaCompact Φ := pointedCGHMaps_source_isSigmaCompact Φ
  let htgt : TargetIsSigmaCompact Φ := pointedCGHMaps_target_isSigmaCompact Φ
  obtain ⟨bf⟩ := nonempty_bumpFamily Φ
  apply SourceSpacetimeConvergenceData.of_derivNormSupOn
  intro C hC r a b hab ε hε
  obtain ⟨A⟩ := hatlas C hC a b hab
  obtain ⟨N₁, hN₁⟩ := A.extension_bounds isCompact_Icc R bf hsrc htgt r ε hε
  obtain ⟨N₂, hN₂⟩ := bf.grow_cover C hC
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  rw [ofRP_supOn_eq Φ R bf hsrc htgt n C r t (gInf t) gInf rfl
    (hN₂ n ((le_max_right N₁ N₂).trans hn))]
  exact hN₁ n ((le_max_left N₁ N₂).trans hn) t ht

section Canonical
variable {M : Type v} {N : Type u}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]

/-- Construct the actual canonical witness from one closed source, aligned
common maps, and ordinary pullback coordinate jets. Neither sigma compactness
of comparison domains nor the intrinsic convergence record is an input. -/
def candidateCanonicalLimitWitnessOfSpatialAtlases
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : DifferentialGeometry.Geometry.normalizedGradientRicciSoliton g f)
    (o : M) (B : ClosedBlowupSource (E := E) (N := N))
    (tails : ∀ n : ℕ, BlowupSlabTail B n)
    (commonMaps : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N (∞ : WithTop ℕ∞))
    (maps : ∀ n : ℕ, PointedCGHMaps (tails n).pointedSeq
      ((pointedCanonicalSlab g f hn o n).atTime 0) id)
    (common : ∀ n k, (maps n).partialDiffeomorph k = commonMaps ((tails n).offset + k))
    (hatlas : ∀ n, ∀ C : Set M, IsCompact C → ∀ a b : ℝ,
      Icc a b ⊆ (classicalSlab n).carrier →
      Nonempty (PointedSpatialJetAtlas (maps n)
        (pointedCanonicalSlab g f hn o n).S.family.metric (Icc a b) C)) :
    CandidateCanonicalLimitWitness (N := N) g f hn o where
  source := B
  tail := tails
  commonMaps := commonMaps
  maps := maps
  common := common
  sigmaSource := fun n k => pointedCGHMaps_source_isSigmaCompact (maps n) k
  convergence n := by
    apply sourceSpacetimeConvergence_of_spatial_atlases (maps n)
      ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
      (pointedCanonicalSlab g f hn o n).S.family.metric
    intro C hC a b hab
    obtain ⟨A⟩ := hatlas n C hC a b hab
    refine ⟨{ toPointedSpatialJetAtlas := A, model_continuity := ?_ }⟩
    intro c i j r
    refine canonicalMetricFamily_spatial_chart_jets_continuous g f hn ?_
      (A.center c) (A.isOpen c) (A.target c) i j r
    intro t ht
    have ht₀ : t ≤ 0 := (hab ht).2
    change t < 1
    linarith

end Canonical
end RicciFlow.VolumeDichotomy
