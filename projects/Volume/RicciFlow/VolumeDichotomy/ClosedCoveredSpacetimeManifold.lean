/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeTransition

/-! # A genuine fixed-dimensional smooth manifold on the chosen covered locus -/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Geometry
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

private theorem cast_from_product_at {m k : ℕ} (h : m = k)
    (x : ModelProd ℝ (EuclideanSpace ℝ (Fin m))) :
    ContMDiffAt ((𝓘(ℝ)).prod (𝓡 m)) (coveredSpacetimeModel k) ∞
      (fun z : ModelProd ℝ (EuclideanSpace ℝ (Fin m)) => coveredSpacetimeCast h z) x := by
  rw [← modelWithCornersSelf_prod]
  exact contMDiff_coveredSpacetimeCast h x

private theorem cast_to_product_at {m k : ℕ} (h : m = k)
    (x : ℝ × EuclideanSpace ℝ (Fin k)) :
    ContMDiffAt (M' := ModelProd ℝ (EuclideanSpace ℝ (Fin m)))
      (coveredSpacetimeModel k) ((𝓘(ℝ)).prod (𝓡 m)) ∞
      (fun z => ((coveredSpacetimeCast h).symm z :
        ModelProd ℝ (EuclideanSpace ℝ (Fin m)))) x := by
  rw [← modelWithCornersSelf_prod]
  exact contMDiff_coveredSpacetimeCast_symm h x

namespace SpacetimeChart

/-- In fixed-model coordinates, every actual product map is smooth on an
overlap with a compatible chosen chart. -/
theorem contMDiffAt_coveredChart_comp_toCovered
    (φ ψ : SpacetimeChart I X time) (hφ : φ ∈ A) (hψ : ψ ∈ A)
    (hnφ : φ.dim = n) (hnψ : ψ.dim = n) (hc : φ.Compatible ψ)
    (q : ψ.interiorTimeDomain × ψ.Carrier) {p : φ.interiorTimeDomain × φ.Carrier}
    (hp : φ.toCoveredSpacetime hφ hnφ p ∈ (ψ.coveredSpacetimeChart hψ hnψ q).source) :
    ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) ∞
      (ψ.coveredSpacetimeChart hψ hnψ q ∘ φ.toCoveredSpacetime hφ hnφ) p := by
  have : Nonempty (ψ.interiorTimeDomain × ψ.Carrier) := ⟨q⟩
  rw [coveredSpacetimeChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_source,
    coveredPartialHomeomorph_target] at hp
  obtain ⟨hrange, hsrc, _⟩ := hp
  have h1 := contMDiffAt_symm_comp_toCovered φ ψ hφ hψ hnφ hnψ hc hrange
  have h2 : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 ψ.dim)) ((𝓘(ℝ)).prod (𝓡 ψ.dim)) ∞
      (chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin ψ.dim))) q)
      (((ψ.coveredPartialHomeomorph hψ hnψ).symm ∘
        φ.toCoveredSpacetime hφ hnφ) p) :=
    contMDiffOn_chart.contMDiffAt ((chartAt _ q).open_source.mem_nhds hsrc)
  exact (cast_from_product_at hnψ _).comp p (h2.comp p h1)

/-- The actual fixed-model coordinate changes are jointly smooth. -/
theorem contMDiffAt_coveredChart_symm_trans
    (φ ψ : SpacetimeChart I X time) (hφ : φ ∈ A) (hψ : ψ ∈ A)
    (hnφ : φ.dim = n) (hnψ : ψ.dim = n) (hc : φ.Compatible ψ)
    (p : φ.interiorTimeDomain × φ.Carrier) (q : ψ.interiorTimeDomain × ψ.Carrier)
    {x : ℝ × EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ((φ.coveredSpacetimeChart hφ hnφ p).symm ≫ₕ
      ψ.coveredSpacetimeChart hψ hnψ q).source) :
    ContMDiffAt (coveredSpacetimeModel n) (coveredSpacetimeModel n) ∞
      ((φ.coveredSpacetimeChart hφ hnφ p).symm ≫ₕ
        ψ.coveredSpacetimeChart hψ hnψ q) x := by
  have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  obtain ⟨⟨⟨_, hct⟩, _⟩, hxs⟩ := hx
  have h1 := cast_to_product_at hnφ x
  have h2 : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞
      (chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin φ.dim))) p).symm
      ((coveredSpacetimeCast hnφ).symm x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt _ p).open_target.mem_nhds hct)
  have h3 := contMDiffAt_coveredChart_comp_toCovered φ ψ hφ hψ hnφ hnψ hc q hxs
  exact h3.comp x (h2.comp x h1)

end SpacetimeChart

namespace CoveredSpacetime
private structure Center (A : Set (SpacetimeChart I X time)) (n : ℕ) where
  chart : SpacetimeChart I X time
  mem : chart ∈ A
  dim_eq : chart.dim = n
  point : chart.interiorTimeDomain × chart.Carrier

private def centerMap (c : Center A n) : CoveredSpacetime A n :=
  c.chart.toCoveredSpacetime c.mem c.dim_eq c.point

private theorem exists_center (z : CoveredSpacetime A n) :
    ∃ c : Center A n, centerMap c = z := by
  obtain ⟨φ, hφ, hn, p, hp⟩ := z.exists_eq_toCoveredSpacetime
  exact ⟨⟨φ, hφ, hn, p⟩, hp⟩

private def centerAt (z : CoveredSpacetime A n) : Center A n :=
  Classical.choose (exists_center z)

private theorem centerAt_eq (z : CoveredSpacetime A n) : centerMap (centerAt z) = z :=
  Classical.choose_spec (exists_center z)

/-- Only actual charts in the chosen family occur in this fixed model atlas. -/
instance instChartedSpace :
    ChartedSpace (ℝ × EuclideanSpace ℝ (Fin n)) (CoveredSpacetime A n) where
  atlas := {e | ∃ (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.interiorTimeDomain × φ.Carrier), e = φ.coveredSpacetimeChart hφ hn p}
  chartAt z := (centerAt z).chart.coveredSpacetimeChart (centerAt z).mem
    (centerAt z).dim_eq (centerAt z).point
  mem_chart_source z := by
    have h := (centerAt z).chart.mem_coveredSpacetimeChart_source
      (centerAt z).mem (centerAt z).dim_eq (centerAt z).point
    change centerMap (centerAt z) ∈ _ at h
    rwa [centerAt_eq] at h
  chart_mem_atlas z := ⟨(centerAt z).chart, (centerAt z).mem,
    (centerAt z).dim_eq, (centerAt z).point, rfl⟩

theorem coveredChart_mem_atlas (φ : SpacetimeChart I X time) (hφ : φ ∈ A)
    (hn : φ.dim = n) (p : φ.interiorTimeDomain × φ.Carrier) :
    φ.coveredSpacetimeChart hφ hn p ∈
      atlas (ℝ × EuclideanSpace ℝ (Fin n)) (CoveredSpacetime A n) :=
  ⟨φ, hφ, hn, p, rfl⟩

/-- The chosen covered locus has its genuine smooth product-atlas structure,
derived from actual spacetime transition compatibility. -/
theorem isManifold_of_compatible
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ) :
    IsManifold (coveredSpacetimeModel n) ∞ (CoveredSpacetime A n) := by
  refine isManifold_of_contDiffOn (coveredSpacetimeModel n) ∞ (CoveredSpacetime A n) ?_
  rintro _ _ ⟨φ, hφ, hnφ, p, rfl⟩ ⟨ψ, hψ, hnψ, q, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id]
  exact fun x hx =>
    (SpacetimeChart.contMDiffAt_coveredChart_symm_trans φ ψ hφ hψ hnφ hnψ
      (hc φ hφ ψ hψ) p q hx).contDiffAt.contDiffWithinAt

instance instLocallyCompactSpace : LocallyCompactSpace (CoveredSpacetime A n) :=
  Manifold.locallyCompact_of_finiteDimensional (coveredSpacetimeModel n)

instance instSigmaCompactSpace [SecondCountableTopology X] :
    SigmaCompactSpace (CoveredSpacetime A n) := by infer_instance

end CoveredSpacetime
end RicciFlow.Geometry
