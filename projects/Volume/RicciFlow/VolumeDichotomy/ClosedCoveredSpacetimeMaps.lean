/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeManifold

/-! # Smooth actual product maps on the chosen covered spacetime -/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Geometry
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}
namespace SpacetimeChart

/-- Each actual product parametrization is smooth for the covered atlas. -/
theorem contMDiff_toCoveredSpacetime
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n) :
    ContMDiff ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) ∞
      (φ.toCoveredSpacetime hφ hn) := by
  have := CoveredSpacetime.isManifold_of_compatible (n := n) hc
  intro p
  set z := φ.toCoveredSpacetime hφ hn p
  rw [contMDiffAt_iff_target_of_mem_source
    (mem_chart_source (ℝ × EuclideanSpace ℝ (Fin n)) z)]
  refine ⟨(φ.continuous_toCoveredSpacetime hφ hn).continuousAt, ?_⟩
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  obtain ⟨ψ, hψ, hnψ, q, he⟩ := chart_mem_atlas (ℝ × EuclideanSpace ℝ (Fin n)) z
  rw [he]
  exact contMDiffAt_coveredChart_comp_toCovered φ ψ hφ hψ hn hnψ
    (hc φ hφ ψ hψ) q (he ▸ mem_chart_source _ z)

/-- The inverse product parametrization is smooth on its actual open image. -/
theorem contMDiffOn_coveredPartialHomeomorph_symm
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    [Nonempty (φ.interiorTimeDomain × φ.Carrier)] :
    ContMDiffOn (coveredSpacetimeModel n) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞
      (φ.coveredPartialHomeomorph hφ hn).symm (range (φ.toCoveredSpacetime hφ hn)) := by
  have := CoveredSpacetime.isManifold_of_compatible (n := n) hc
  rintro _ ⟨p, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  let e := φ.coveredSpacetimeChart hφ hn p
  let d := chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin φ.dim))) p
  let z := φ.toCoveredSpacetime hφ hn p
  have hz : z ∈ e.source := φ.mem_coveredSpacetimeChart_source hφ hn p
  have he : ContMDiffAt (coveredSpacetimeModel n) (coveredSpacetimeModel n) ∞ e z :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (CoveredSpacetime.coveredChart_mem_atlas φ hφ hn p))).contMDiffAt
        (e.open_source.mem_nhds hz)
  have hd : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞
      d.symm ((coveredSpacetimeCast hn).symm (e z)) := by
    apply contMDiffOn_chart_symm.contMDiffAt
    apply d.open_target.mem_nhds
    change (coveredSpacetimeCast hn).symm
      (φ.coveredSpacetimeChart hφ hn p (φ.toCoveredSpacetime hφ hn p)) ∈ d.target
    rw [coveredSpacetimeChart_apply_toCovered]
    change (coveredSpacetimeCast hn).symm (coveredSpacetimeCast hn (d p)) ∈ d.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact d.map_source (mem_chart_source _ p)
  have hs : ContMDiffAt (M' := ModelProd ℝ (EuclideanSpace ℝ (Fin φ.dim)))
      (coveredSpacetimeModel n) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞
      (fun y => (coveredSpacetimeCast hn).symm y) (e z) := by
    rw [← modelWithCornersSelf_prod]
    exact contMDiff_coveredSpacetimeCast_symm hn (e z)
  refine ((hd.comp z (hs.comp z he))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  apply (φ.isOpenEmbedding_toCoveredSpacetime hφ hn).injective
  have hr : w ∈ range (φ.toCoveredSpacetime hφ hn) := by
    simpa only [OpenPartialHomeomorph.symm_symm, coveredPartialHomeomorph_target]
      using hw.1
  exact (φ.toCovered_coveredPartialHomeomorph_symm_apply hφ hn hr).trans (e.left_inv hw).symm

/-- The literal time-first product map is a partial diffeomorphism onto its
open image in the covered regular locus. -/
def coveredPartialDiffeomorph
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    [Nonempty (φ.interiorTimeDomain × φ.Carrier)] :
    PartialDiffeomorph ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
      (φ.interiorTimeDomain × φ.Carrier) (CoveredSpacetime A n) ∞ where
  toPartialEquiv := (φ.coveredPartialHomeomorph hφ hn).toPartialEquiv
  open_source := (φ.coveredPartialHomeomorph hφ hn).open_source
  open_target := (φ.coveredPartialHomeomorph hφ hn).open_target
  contMDiffOn_toFun := (φ.contMDiff_toCoveredSpacetime hc hφ hn).contMDiffOn
  contMDiffOn_invFun := by
    have h := φ.contMDiffOn_coveredPartialHomeomorph_symm hc hφ hn
    rwa [← coveredPartialHomeomorph_target] at h
end SpacetimeChart
end RicciFlow.Geometry
