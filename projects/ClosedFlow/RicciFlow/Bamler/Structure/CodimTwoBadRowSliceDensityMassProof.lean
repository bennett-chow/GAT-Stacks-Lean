/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowGlueMassProof
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # The mass of `v^∞` on `ℛ_{-a}` is at most one (Lane C)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31(a), (f); journal Theorem 9.12(d).

`codimTwoBadRowSliceDensityMass : CodimTwoBadRowSliceDensityMassStatement E n`
(`CodimTwoBadRowGlueMassProof.lean`), unconditionally.

*Proof.* For a regular chart `c` with `-a` relatively interior to its times and dimension `n`,
the slice map `T_c : c.Carrier → ℛ_{-a}` is an injective local isometry
(`riemannianVolumeMeasure_image_eq_of_injective_local_isometry`), so the volume of `ℛ_{-a}`
restricted to the open image of `T_c` is the push forward of the chart volume; with
`(c_{-a})^* ν^∞_{-a} = v^∞ dg_{-a}` (`limitRowStarDensity_density_eq`,
`measure_image_slice_of_sigmaCompact`), `∫_{T_c(B)} v^∞ = ν^∞_{-a}(c_{-a}(B))`. The σ-compact
`ℛ_{-a}` is Lindelöf, so countably many images `W_k` cover it; on the disjointed pieces the
slice images are disjoint and measurable, so the integral is `≤ ν^∞_{-a}(𝒳_{-a}) = 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`∫_{ℛ_{-a}} v^∞ dg^∞_{-a} ≤ 1`** (`CodimTwoBadRowSliceDensityMassStatement`). -/
theorem codimTwoBadRowSliceDensityMass {n : ℕ} :
    CodimTwoBadRowSliceDensityMassStatement.{u} E n := by
  intro _ _ Y X _ φ R C hRC a ha
  have hR : R.times = Iic 0 := hRC.2.1
  have hσ := sliceManifold_sigmaCompactSpace hR (-a) n
  have : BorelSpace (SliceManifold R.flow (-a) n) := borelSpace_borelOf _
  have ha0 : 0 < a := by linarith [ha.1]
  have hmemR : -a ∈ R.times := by rw [hR]; exact show -a ≤ 0 by linarith
  set ν : Measure (R.flow.Slice ⟨-a, hmemR⟩) :=
    (R.conjugate.probability ⟨-a, hmemR⟩ : Measure (R.flow.Slice ⟨-a, hmemR⟩)) with hνdef
  set vol := riemannianVolumeMeasure (𝓡 n) (SliceManifold R.flow (-a) n)
    (SliceManifold.metric R.flow (-a) n) with hvol
  set v : SliceManifold R.flow (-a) n → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (limitRowStarDensity R hR (sliceManifoldInclusion R.flow (-a) n z)) with hv
  change ∫⁻ z, v z ∂vol ≤ 1
  -- the chart identity
  have key : ∀ (c : R.flow.RegularChart) (ht : -a ∈ c.openTimes) (hn : c.dim = n)
      (B : Set c.Carrier), MeasurableSet B →
      ∫⁻ z in c.toSliceManifold ht hn '' B, v z ∂vol = ν (c.slice ⟨-a, ht.1⟩ '' B) := by
    intro c ht hn B hB
    have : BorelSpace c.Carrier := borelSpace_borelOf _
    have hden := limitRowStarDensity_density_eq R hR (-a - 1) c (-a) ht
      ⟨by linarith, by linarith⟩
    rw [RegularChart.measure_image_slice_of_sigmaCompact ht.1 (ν := ν) hden hB]
    set T := c.toSliceManifold ht hn with hTdef
    have hT : MeasurableEmbedding T :=
      (c.isOpenEmbedding_toSliceManifold ht hn).measurableEmbedding
    have hmap : Measure.map T (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric (-a))) =
        vol.restrict (range T) := by
      ext A hA
      rw [hT.map_apply, Measure.restrict_apply hA,
        Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry _ _ _
          (c.isLocalDiffeomorph_toSliceManifold ht hn) (c.injective_toSliceManifold ht hn)
          (fun a v w => (c.inner_sliceMetric_toSliceManifold ht hn a v w).symm)
          (hT.measurable hA),
        image_preimage_eq_inter_range]
    have hsub : T '' B ⊆ range T := image_subset_range _ _
    rw [← Measure.restrict_restrict_of_subset hsub, ← hmap,
      hT.restrict_map, hT.lintegral_map, preimage_image_eq _ (c.injective_toSliceManifold ht hn)]
    rfl
  -- the countable cover by chart images
  set W : SliceManifold R.flow (-a) n → Set (SliceManifold R.flow (-a) n) := fun z =>
    range (z.regularChartAt.toSliceManifold z.mem_openTimes_regularChartAt z.dim_regularChartAt)
    with hW
  have hWo : ∀ z, IsOpen (W z) := fun z =>
    (z.regularChartAt.isOpenEmbedding_toSliceManifold z.mem_openTimes_regularChartAt
      z.dim_regularChartAt).isOpen_range
  have hWz : ∀ z, z ∈ W z := fun z => ⟨z.pointAt, z.toSliceManifold_pointAt⟩
  obtain ⟨t, htc, htU⟩ := LindelofSpace.elim_nhds_subcover W fun z => (hWo z).mem_nhds (hWz z)
  rcases t.eq_empty_or_nonempty with rfl | htne
  · have hempty : IsEmpty (SliceManifold R.flow (-a) n) := ⟨fun z => by
      have hz : z ∈ (univ : Set (SliceManifold R.flow (-a) n)) := mem_univ z
      rw [← htU] at hz
      simp at hz⟩
    simp [lintegral_of_isEmpty]
  obtain ⟨f, rfl⟩ := htc.exists_eq_range htne
  have hcover : (⋃ k, W (f k)) = univ := by
    rw [← htU]
    ext z
    simp
  set D := disjointed fun k => W (f k) with hD
  have hDm : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun k => (hWo (f k)).measurableSet
  have hDsub : ∀ k, D k ⊆ W (f k) := disjointed_subset _
  -- the chart pieces
  set c : ℕ → R.flow.RegularChart := fun k => (f k).regularChartAt with hc
  have hct : ∀ k, -a ∈ (c k).openTimes := fun k => (f k).mem_openTimes_regularChartAt
  have hcn : ∀ k, (c k).dim = n := fun k => (f k).dim_regularChartAt
  set B : ∀ k, Set (c k).Carrier := fun k => (c k).toSliceManifold (hct k) (hcn k) ⁻¹' D k
    with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => by
    have : BorelSpace (c k).Carrier := borelSpace_borelOf _
    exact ((c k).isOpenEmbedding_toSliceManifold (hct k) (hcn k)).continuous.measurable (hDm k)
  have hBD : ∀ k, (c k).toSliceManifold (hct k) (hcn k) '' B k = D k := fun k =>
    image_preimage_eq_of_subset (hDsub k)
  -- disjointness of the slice images
  have hslice : ∀ k (y : (c k).Carrier), ((((c k).toSliceManifold (hct k) (hcn k) y :
      SliceManifold R.flow (-a) n) : R.flow.regularPart) : R.flow.SpaceTime) =
      ⟨⟨-a, hmemR⟩, (c k).slice ⟨-a, (hct k).1⟩ y⟩ := fun k y => rfl
  set G : ℕ → Set (R.flow.Slice ⟨-a, hmemR⟩) := fun k => (c k).slice ⟨-a, (hct k).1⟩ '' B k
    with hG
  have hdisj : Pairwise (Function.onFun Disjoint G) := by
    intro j k hjk
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
    have hpt : (c k).toSliceManifold (hct k) (hcn k) y' =
        (c j).toSliceManifold (hct j) (hcn j) y := by
      apply SliceManifold.ext
      apply Subtype.ext
      rw [hslice, hslice, he]
    have h1 : (c j).toSliceManifold (hct j) (hcn j) y ∈ D j := hy
    have h2 : (c j).toSliceManifold (hct j) (hcn j) y ∈ D k := hpt ▸ hy'
    exact Set.disjoint_left.1 (disjoint_disjointed _ hjk) h1 h2
  have hmeas : ∀ k, MeasurableSet (G k) := fun k =>
    ((c k).measurableEmbedding_slice_of_sigmaCompact (hct k).1).measurableSet_image.2 (hBm k)
  calc ∫⁻ z, v z ∂vol = ∫⁻ z in ⋃ k, D k, v z ∂vol := by
        rw [hD, iUnion_disjointed, hcover, Measure.restrict_univ]
    _ = ∑' k, ∫⁻ z in D k, v z ∂vol :=
        lintegral_iUnion hDm (disjoint_disjointed _) _
    _ = ∑' k, ν (G k) := tsum_congr fun k => by
        rw [← hBD k]
        exact key (c k) (hct k) (hcn k) (B k) (hBm k)
    _ = ν (⋃ k, G k) := (measure_iUnion hdisj hmeas).symm
    _ ≤ ν univ := measure_mono (subset_univ _)
    _ = 1 := by rw [hνdef]; exact measure_univ

/-- **The finite mass of the explicit limit density** (`CodimTwoBadRowSliceMassAlongStatement`),
unconditionally. -/
theorem codimTwoBadRowSliceMassAlong {n : ℕ} : CodimTwoBadRowSliceMassAlongStatement.{u} E n :=
  codimTwoBadRowSliceMassAlong_of_child codimTwoBadRowSliceDensityMass

/-- **The mass and density bound** (`CodimTwoBadRowGlueMassStatement`) over the single child
`CodimTwoBadRowGlueMassBoundStatement` (clause (3)). -/
theorem codimTwoBadRowGlueMass_of_bound {n : ℕ}
    (hbound : CodimTwoBadRowGlueMassBoundStatement.{u} E n) :
    CodimTwoBadRowGlueMassStatement.{u} E n :=
  codimTwoBadRowGlueMass_of_children codimTwoBadRowSliceDensityMass hbound

end RicciFlow.Bamler.Structure
