/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularSliceDistanceRestriction
/-! # Regular spacetimes under open interval time restriction
The actual regular part is homeomorphic to the original regular time slab.
Worldlines and survival between admitted points agree in both directions, and
survival times are exactly intersected with the restricted time domain.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}
/-- The actual regular part of an open time restriction is the original regular part
in that slab. -/
def restrictRegularPartHomeomorph (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) :
    (F.restrict hJI).regularPart ≃ₜ {x : F.regularPart | (x.1.time : ℝ) ∈ J} := by
  let e := F.restrictSpaceTimeHomeomorph hJI hleft
  refine {
    toFun := fun x => ⟨⟨(e x.1).1,
      (isRegularPoint_restrict_iff hJI hJ hopen hleft x.1).mp x.2⟩, (e x.1).2⟩
    invFun := fun x => ⟨e.symm ⟨x.1.1, x.2⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · apply (isRegularPoint_restrict_iff hJI hJ hopen hleft _).mpr
    have he := congrArg Subtype.val (e.apply_symm_apply ⟨x.1.1, x.2⟩)
    exact he.symm ▸ x.1.2
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change (e (e.symm ⟨x.1.1, x.2⟩)).val = x.1.1
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x.1.1, x.2⟩)
  · exact ((continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk
      fun x => (isRegularPoint_restrict_iff hJI hJ hopen hleft x.1).mp x.2).subtype_mk _
  · have hc : Continuous (fun x : {x : F.regularPart | (x.1.time : ℝ) ∈ J} =>
        (⟨x.1.1, x.2⟩ : {z : F.SpaceTime | (z.time : ℝ) ∈ J})) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (e.symm.continuous.comp hc).subtype_mk _
/-- The regular-part homeomorphism uses exactly the canonical spacetime inclusion. -/
theorem restrictRegularPartHomeomorph_apply (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (x : (F.restrict hJI).regularPart) :
    ((restrictRegularPartHomeomorph hJI hJ hopen hleft x).1 : F.SpaceTime) =
      (F.restrictSpaceTimeEquiv hJI x.1).val := rfl
/-- Worldlines in the actual restricted regular spacetime are exactly original
worldlines in the slab. -/
theorem isWorldlineOn_restrictRegularPart_iff (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (γ : ℝ → (F.restrict hJI).regularPart) (A : Set ℝ) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).IsWorldlineOn γ A ↔
      (F.regularPartSpacetime hI hIn hc).IsWorldlineOn (fun r => (e (γ r)).val) A := by
  intro e
  have hinj : Function.Injective (fun z => (e z).val) := Subtype.val_injective.comp e.injective
  constructor
  · intro hγ s hs
    obtain ⟨_, ⟨c, rfl⟩, y, hy⟩ := hγ s hs
    let c' := c.liftTimeRestrictionOfLeftAccumulation hopen hleft
    refine ⟨c'.toRegularPartChart, ⟨c', rfl⟩, y, ?_⟩
    filter_upwards [hy] with r hr
    obtain ⟨hr, he⟩ := hr
    have hr' : r ∈ c'.openTimes := by
      rw [RegularChart.liftTimeRestrictionOfLeftAccumulation_openTimes]
      exact hr
    refine ⟨hr', ?_⟩
    change (e (γ r)).val = c'.toRegularPartChart (y, ⟨r, hr'⟩)
    rw [he]
    rfl
  · intro hγ
    have htime (r : ℝ) (hr : r ∈ A) : r ∈ J := by
      have ht := hγ.time_eq hr
      change ((γ r).1.time : ℝ) = r at ht
      exact ht ▸ (γ r).1.time.2
    intro s hs
    obtain ⟨_, ⟨c, rfl⟩, y, hy⟩ := hγ s hs
    let c' := c.restrictFlowTime hJI hJ hopen hleft
    refine ⟨c'.toRegularPartChart, ⟨c', rfl⟩, y, ?_⟩
    filter_upwards [hy, self_mem_nhdsWithin] with r hr hrA
    obtain ⟨hr, he⟩ := hr
    have hr' : r ∈ c'.openTimes := by
      rw [RegularChart.restrictFlowTime_openTimes]
      exact ⟨hr, htime r hrA⟩
    refine ⟨hr', hinj ?_⟩
    exact he

/-- Survival between admitted regular points is preserved and reflected
by an open interval cut. -/
theorem survivesTo_restrictRegularPart_iff (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x y : (F.restrict hJI).regularPart) (t : ℝ) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).SurvivesTo x t y ↔
      (F.regularPartSpacetime hI hIn hc).SurvivesTo (e x).val t (e y).val := by
  classical
  intro e
  let S := F.regularPartSpacetime hI hIn hc
  let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
  have hinj : Function.Injective (fun z => (e z).val) := Subtype.val_injective.comp e.injective
  constructor
  · rintro ⟨γ, hγ, hx, hy⟩
    exact ⟨fun r => (e (γ r)).val,
      (isWorldlineOn_restrictRegularPart_iff hJI hJ hopen hleft hI hIn hJn hc hcJ γ _).mp hγ,
      congrArg (fun z => (e z).val) hx, congrArg (fun z => (e z).val) hy⟩
  · intro h
    have ht : S.time (e y).val = t := h.time_eq
    obtain ⟨γ, hγ, hx, hy⟩ := h
    let A := uIcc (SJ.time x) t
    have hA : A ⊆ J := hJ.uIcc_subset (e x).2 (ht ▸ (e y).2)
    have hdom (r : ℝ) (hr : r ∈ A) : ((γ r).1.time : ℝ) ∈ J := by
      have he : ((γ r).1.time : ℝ) = r := hγ.time_eq hr
      exact he.symm ▸ hA hr
    let γJ : ℝ → (F.restrict hJI).regularPart :=
      fun r => if hr : r ∈ A then e.symm ⟨γ r, hdom r hr⟩ else x
    have hmap (r : ℝ) (hr : r ∈ A) : (e (γJ r)).val = γ r := by
      simp only [γJ, dite_eq_left hr]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨γ r, hdom r hr⟩)
    have hw : S.IsWorldlineOn (fun r => (e (γJ r)).val) A := by
      intro s hs
      obtain ⟨φ, hφ, z, hz⟩ := hγ s hs
      refine ⟨φ, hφ, z, ?_⟩
      filter_upwards [hz, self_mem_nhdsWithin] with r hr hrA
      obtain ⟨hr, he⟩ := hr
      exact ⟨hr, (hmap r hrA).trans he⟩
    refine ⟨γJ,
      (isWorldlineOn_restrictRegularPart_iff hJI hJ hopen hleft hI hIn hJn hc hcJ γJ A).mpr hw,
      hinj ?_, hinj ?_⟩
    · exact (hmap _ left_mem_uIcc).trans hx
    · exact (hmap _ right_mem_uIcc).trans hy

/-- The actual survival-time set is the original survival-time set
intersected with the cut. -/
theorem survivalTimes_restrictRegularPart (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : (F.restrict hJI).regularPart) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).survivalTimes x =
      (F.regularPartSpacetime hI hIn hc).survivalTimes (e x).val ∩ J := by
  intro e
  ext t
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨(e y).val,
      (survivesTo_restrictRegularPart_iff hJI hJ hopen hleft hI hIn hJn hc hcJ x y t).mp hy⟩,
      hy.mem_interval⟩
  · rintro ⟨⟨y, hy⟩, ht⟩
    have hytime : (y.1.time : ℝ) = t := hy.time_eq
    have hyJ : (y.1.time : ℝ) ∈ J := hytime.symm ▸ ht
    let yJ := e.symm ⟨y, hyJ⟩
    have he : (e yJ).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyJ⟩)
    exact ⟨yJ,
      (survivesTo_restrictRegularPart_iff hJI hJ hopen hleft hI hIn hJn hc hcJ x yJ t).mpr
        (he.symm ▸ hy)⟩

end Bamler.MetricFlow
