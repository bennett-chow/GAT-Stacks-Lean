/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatLawOnRestrictedEmbeddedDomains

/-! # Disjoint pieces of overlapping physical characteristic maps -/
noncomputable section
open Set Function MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- Number overlapping charts in the same order at both endpoints. If physical
points agree in the source precisely when their endpoints agree in the target,
the first chart containing each point selects the very same parameter subset. -/
theorem closedChart_disjointed_images_of_matching_endpoints {X Y : Type*} {U : ℕ → Type*}
    (e : (i : ℕ) → U i → X) (k : (i : ℕ) → U i → Y)
    (matchPoints : ∀ i j x y, e i x = e j y ↔ k i x = k j y) (i : ℕ) :
    ∃ C : Set (U i), e i '' C = disjointed (fun j => range (e j)) i ∧
      k i '' C = disjointed (fun j => range (k j)) i := by
  let S j := range (e j)
  let T j := range (k j)
  have same (x : U i) (j : ℕ) : e i x ∈ S j ↔ k i x ∈ T j := by
    constructor
    · rintro ⟨y,eq⟩
      exact ⟨y,(matchPoints j i y x).mp eq⟩
    · rintro ⟨y,eq⟩
      exact ⟨y,(matchPoints j i y x).mpr eq⟩
  have cut : (e i) ⁻¹' disjointed S i = (k i) ⁻¹' disjointed T i := by
    ext x
    simp only [mem_preimage,disjointed_eq_inter_compl,mem_inter_iff,mem_iInter,mem_compl_iff]
    simp only [same]
  refine ⟨(e i) ⁻¹' disjointed S i,image_preimage_eq_of_subset (disjointed_subset S i),?_⟩
  rw [cut]
  exact image_preimage_eq_of_subset (disjointed_subset T i)

/-- All the partial local laws glue on the unions of their actual images. The
hypothesis on endpoints supplies agreement and injectivity on overlaps. -/
theorem closedHeatLaw_on_overlapping_chart_images {X Y T : Type*} {U : ℕ → Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]
    (μ : Measure X) (ν : Measure Y) (f : X → T) (g : Y → T)
    (hf : Measurable f) (hg : Measurable g) (e : (i : ℕ) → U i → X) (k : (i : ℕ) → U i → Y)
    (me : ∀ i, MeasurableSet (range (e i))) (mk : ∀ i, MeasurableSet (range (k i)))
    (matchPoints : ∀ i j x y, e i x = e j y ↔ k i x = k j y)
    (law : ∀ i (C : Set (U i)), (μ.restrict (e i '' C)).map f = (ν.restrict (k i '' C)).map g) :
    (μ.restrict (⋃ i, range (e i))).map f = (ν.restrict (⋃ i, range (k i))).map g := by
  let S i := range (e i)
  let T i := range (k i)
  have each (i : ℕ) : (μ.restrict (disjointed S i)).map f =
      (ν.restrict (disjointed T i)).map g := by
    obtain ⟨C,src,dst⟩ := closedChart_disjointed_images_of_matching_endpoints e k matchPoints i
    exact src ▸ dst ▸ law i C
  have total := closedHeatLaw_disjoint_chart_union μ ν f g hf hg (disjointed S) (disjointed T)
    (disjoint_disjointed _) (disjoint_disjointed _) (MeasurableSet.disjointed me)
    (MeasurableSet.disjointed mk) each
  simpa only [iUnion_disjointed] using total

end RicciFlow.VolumeDichotomy
