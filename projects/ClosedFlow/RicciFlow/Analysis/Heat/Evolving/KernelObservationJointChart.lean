/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBoxGeometry
import RicciFlow.Geometry.Manifold.SpacetimeCharts

/-! # Genuine joint charts for the original observation kernel -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a b : ℝ}

/-- The genuine product chart with the earlier time reversed. Its inverse is
exactly the observation point map on the original manifold. -/
def jointChart (B : KernelObservationBox I M a b) :
    OpenPartialHomeomorph ((ℝ × M) × (ℝ × M))
      ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
       (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
  (openDomainSpacetimeChart I B.source B.laterChart).prod
    (((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toHomeomorph.toOpenPartialHomeomorph).prod
      (openDomainEuclideanChart I B.source B.earlierChart))

/-- No unrelated chart inverse is introduced by the joint chart. -/
theorem jointChart_symm_eq_pointMap (B : KernelObservationBox I M a b) :
    (B.jointChart).symm = B.pointMap := rfl

/-- The full original derivative domain lies in the genuine joint chart target. -/
theorem derivativeDomain_subset_jointChart_target (B : KernelObservationBox I M a b) :
    B.derivativeDomain ⊆ B.jointChart.target := by
  intro w hw
  change (w.1.1 ∈ univ ∧ w.1.2 ∈ (openDomainEuclideanChart I B.source B.laterChart).target) ∧
    (w.2.1 ∈ univ ∧ w.2.2 ∈ (openDomainEuclideanChart I B.source B.earlierChart).target)
  simpa only [openDomainEuclideanChart_target] using
    (show (w.1.1 ∈ univ ∧ _) ∧ (w.2.1 ∈ univ ∧ _) from ⟨⟨trivial, hw.1.2⟩, ⟨trivial, hw.2.2⟩⟩)

/-- The forward joint coordinates are smooth for the original product manifold
model; reversing the earlier time is an actual smooth linear transformation. -/
theorem contMDiffOn_jointChart (B : KernelObservationBox I M a b) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
       (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ∞ B.jointChart B.jointChart.source := by
  have hl : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun w : (ℝ × M) × (ℝ × M) =>
        openDomainSpacetimeChart I B.source B.laterChart w.1) B.jointChart.source :=
    (openDomainSpacetimeChart_contMDiffOn (I := I) B.source B.laterChart).comp
    contMDiffOn_fst (show MapsTo Prod.fst B.jointChart.source
      (openDomainSpacetimeChart I B.source B.laterChart).source from fun _ hw => hw.1)
  have he : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun w : (ℝ × M) × (ℝ × M) =>
        (-w.2.1, openDomainEuclideanChart I B.source B.earlierChart w.2.2)) B.jointChart.source :=
    by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact
        (show ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
          (fun w : (ℝ × M) × (ℝ × M) => -w.2.1) B.jointChart.source from
          fun _ _ => (contMDiffWithinAt_snd (I := 𝓘(ℝ, ℝ).prod I)
            (J := 𝓘(ℝ, ℝ).prod I)).fst.neg).prodMk
          ((openDomainEuclideanChart_contMDiffOn (I := I) B.source B.earlierChart).comp
            (fun _ _ => (contMDiffWithinAt_snd (I := 𝓘(ℝ, ℝ).prod I)
              (J := 𝓘(ℝ, ℝ).prod I)).snd) (fun _ hw => hw.2.2))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hl.prodMk he

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
