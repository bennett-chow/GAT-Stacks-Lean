/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularSpacetimeTimeRestriction
import RicciFlow.Bamler.Spacetime.ExtendedOpenParabolic
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
/-! # Full regular parabolic geometry under open time restriction
Canonical inclusion preserves actual slice balls, worldline neighborhoods and
all-atlas curvature bounds. Slice homeomorphisms preserve compact ball closures.
When the actual admitted open window is retained, full extended neighborhoods and
unscathedness agree, including infinite radius, without changing any radius.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}
variable (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)

/-- Actual same-slice points have exactly the same extended distance. -/
theorem sliceEDist_restrictRegularPart (x y : (F.restrict hJI).regularPart)
    (ht : (y.1.time : ℝ) = x.1.time) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).sliceEDist x.1.time x y =
      (F.regularPartSpacetime hI hIn hc).sliceEDist x.1.time (e x).val (e y).val := by
  intro e
  rcases x with ⟨⟨tx, xp⟩, hx⟩
  rcases y with ⟨⟨ty, yp⟩, hy⟩
  have he : ty = tx := Subtype.ext ht
  subst ty
  exact regularPartSpacetime_sliceEDist_restrict hJI hJ hopen hleft hI hIn hJn hc hcJ
    tx xp yp hx hy

/-- Membership in an extended ordinary neighborhood agrees at admitted points. -/
theorem extendedOpenParabolicNbhd_restrictRegularPart_iff
    (x z : (F.restrict hJI).regularPart) (L : ℝ≥0∞) (Tp : ℝ) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    z ∈ SJ.extendedOpenParabolicNbhd x L Tp ↔
      (e z).val ∈ S.extendedOpenParabolicNbhd (e x).val L Tp := by
  intro e SJ S
  constructor
  · rintro ⟨y, ht, hd, hsurv, hm, hp⟩
    refine ⟨(e y).val, ht, ?_, ?_, hm, hp⟩
    · exact (sliceEDist_restrictRegularPart hJI hJ hopen hleft
        hI hIn hJn hc hcJ x y ht).symm.trans_lt hd
    · exact (survivesTo_restrictRegularPart_iff hJI hJ hopen hleft
        hI hIn hJn hc hcJ y z _).mp hsurv
  · rintro ⟨y, ht, hd, hsurv, hm, hp⟩
    have hyt : (y.1.time : ℝ) = ((e x).val.1.time : ℝ) := ht
    have hyJ : (y.1.time : ℝ) ∈ J := hyt.symm ▸ (e x).2
    let yJ := e.symm ⟨y, hyJ⟩
    have he : (e yJ).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyJ⟩)
    have htJ : SJ.time yJ = SJ.time x := by
      change S.time (e yJ).val = S.time (e x).val
      exact (congrArg S.time he).trans ht
    refine ⟨yJ, htJ, ?_, ?_, hm, hp⟩
    · have hd' : S.sliceEDist (SJ.time x) (e x).val (e yJ).val < L := he.symm ▸ hd
      exact (sliceEDist_restrictRegularPart hJI hJ hopen hleft
        hI hIn hJn hc hcJ x yJ htJ).trans_lt hd'
    · exact (survivesTo_restrictRegularPart_iff hJI hJ hopen hleft
        hI hIn hJn hc hcJ yJ z _).mpr
        (he.symm ▸ hsurv)

/-- The full neighborhood image is the original neighborhood intersected with the slab. -/
theorem extendedOpenParabolicNbhd_restrictRegularPart_image
    (x : (F.restrict hJI).regularPart) (L : ℝ≥0∞) (Tp : ℝ) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    (fun z => (e z).val) '' SJ.extendedOpenParabolicNbhd x L Tp =
      S.extendedOpenParabolicNbhd (e x).val L Tp ∩ {z | (z.1.time : ℝ) ∈ J} := by
  intro e SJ S
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(extendedOpenParabolicNbhd_restrictRegularPart_iff hJI hJ hopen hleft
      hI hIn hJn hc hcJ x z L Tp).mp hz, (e z).2⟩
  · rintro ⟨hz, hzt⟩
    let zJ := e.symm ⟨z, hzt⟩
    have he : (e zJ).val = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzt⟩)
    exact ⟨zJ, (extendedOpenParabolicNbhd_restrictRegularPart_iff hJI hJ hopen hleft
      hI hIn hJn hc hcJ x zJ L Tp).mpr (he.symm ▸ hz), he⟩

/-- Retaining every actual admitted window time gives the full original neighborhood. -/
theorem extendedOpenParabolicNbhd_restrictRegularPart_image_of_window
    (x : (F.restrict hJI).regularPart) (L : ℝ≥0∞) (Tp : ℝ)
    (hwindow : ∀ t ∈ I, ENNReal.ofReal ((x.1.time : ℝ) - t) < L ^ (2 : ℕ) →
      t < (x.1.time : ℝ) + Tp → t ∈ J) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    (fun z => (e z).val) '' SJ.extendedOpenParabolicNbhd x L Tp =
      S.extendedOpenParabolicNbhd (e x).val L Tp := by
  intro e SJ S
  rw [extendedOpenParabolicNbhd_restrictRegularPart_image hJI hJ hopen hleft
    hI hIn hJn hc hcJ]
  apply inter_eq_left.mpr
  rintro z ⟨y, _, _, _, hm, hp⟩
  exact hwindow z.1.time z.1.time.2 hm hp

/-- All-atlas curvature bounds agree on a set and its canonical image. -/
theorem rmBoundedOn_restrictRegularPart_iff
    (U : Set (F.restrict hJI).regularPart) (K : ℝ) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    SJ.RmBoundedOn U K ↔ S.RmBoundedOn ((fun z => (e z).val) '' U) K := by
  intro e SJ S
  have hinj : Function.Injective (fun z => (e z).val) := Subtype.val_injective.comp e.injective
  constructor
  · intro h _ hφ p hp
    obtain ⟨c, rfl⟩ := hφ
    obtain ⟨x, hx, hxe⟩ := hp
    have ht : ((e x).val.1.time : ℝ) = (p.2 : ℝ) :=
      congrArg (fun z : F.regularPart => (z.1.time : ℝ)) hxe
    have htJ : (p.2 : ℝ) ∈ J := ht ▸ (e x).2
    let c' := c.restrictFlowTime hJI hJ hopen hleft
    have hp' : (p.2 : ℝ) ∈ c'.openTimes := by
      rw [RegularChart.restrictFlowTime_openTimes]
      exact ⟨p.2.2, htJ⟩
    have he : c'.toRegularPartChart (p.1, ⟨p.2, hp'⟩) = x := hinj hxe.symm
    exact h c'.toRegularPartChart ⟨c', rfl⟩ (p.1, ⟨p.2, hp'⟩) (he.symm ▸ hx)
  · intro h _ hφ p hp
    obtain ⟨c, rfl⟩ := hφ
    let c' := c.liftTimeRestrictionOfLeftAccumulation hopen hleft
    have hp' : (p.2 : ℝ) ∈ c'.openTimes := by
      rw [RegularChart.liftTimeRestrictionOfLeftAccumulation_openTimes]
      exact p.2.2
    exact h c'.toRegularPartChart ⟨c', rfl⟩ (p.1, ⟨p.2, hp'⟩)
      ⟨c.toRegularPartChart p, hp, rfl⟩

/-- The actual regular slice at an admitted time is canonically homeomorphic to the original
slice. -/
def restrictRegularSliceHomeomorph (t : J) :
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    SJ.slice (t : ℝ) ≃ₜ S.slice (t : ℝ) := by
  intro SJ S
  let e := restrictRegularPartHomeomorph (F := F) hJI hJ hopen hleft
  have hzJ (z : S.slice (t : ℝ)) : (z.1.1.time : ℝ) ∈ J := by
    have ht : (z.1.1.time : ℝ) = (t : ℝ) := z.2
    exact ht.symm ▸ t.2
  refine {
    toFun := fun z => ⟨(e z.1).val, z.2⟩
    invFun := fun z => ⟨e.symm ⟨z.1, ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · exact hzJ z
  · exact z.2
  · intro z
    apply Subtype.ext
    exact e.symm_apply_apply z.1
  · intro z
    apply Subtype.ext
    change (e (e.symm ⟨z.1, hzJ z⟩)).val = z.1
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · exact (continuous_subtype_val.comp
      (e.continuous.comp continuous_subtype_val)).subtype_mk _
  · have hc' : Continuous (fun z : S.slice (t : ℝ) =>
        (⟨z.1, hzJ z⟩ : {x : F.regularPart | (x.1.time : ℝ) ∈ J})) :=
      continuous_subtype_val.subtype_mk _
    exact (e.symm.continuous.comp hc').subtype_mk _

/-- Every full slice ball has exactly the original image at its unchanged radius. -/
theorem sliceBall_restrictRegularPart_image
    (x : (F.restrict hJI).regularPart) (r : ℝ) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    (fun z => (e z).val) '' SJ.sliceBall x r = S.sliceBall (e x).val r := by
  intro e SJ S
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, (sliceEDist_restrictRegularPart hJI hJ hopen hleft
      hI hIn hJn hc hcJ x z hz.1).symm.trans_lt hz.2⟩
  · intro hz
    have ht : (z.1.time : ℝ) = ((e x).val.1.time : ℝ) := hz.1
    have hztJ : (z.1.time : ℝ) ∈ J := ht.symm ▸ (e x).2
    let zJ := e.symm ⟨z, hztJ⟩
    have he : (e zJ).val = z := congrArg Subtype.val (e.apply_symm_apply _)
    have htJ : SJ.time zJ = SJ.time x := (congrArg S.time he).trans hz.1
    have hd : S.sliceEDist (SJ.time x) (e x).val (e zJ).val < ENNReal.ofReal r :=
      he.symm ▸ hz.2
    exact ⟨zJ, ⟨htJ, (sliceEDist_restrictRegularPart hJI hJ hopen hleft
      hI hIn hJn hc hcJ x zJ htJ).trans_lt hd⟩, he⟩

/-- Compactness of the actual slice-ball closure is preserved and reflected. -/
theorem isCompact_closure_sliceBall_restrictRegularPart_iff
    (x : (F.restrict hJI).regularPart) (r : ℝ) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    IsCompact (closure (((↑) : SJ.slice (SJ.time x) → (F.restrict hJI).regularPart) ⁻¹'
      SJ.sliceBall x r)) ↔
    IsCompact (closure (((↑) : S.slice (S.time (e x).val) → F.regularPart) ⁻¹'
      S.sliceBall (e x).val r)) := by
  intro e SJ S
  let es : SJ.slice (SJ.time x) ≃ₜ S.slice (S.time (e x).val) :=
    restrictRegularSliceHomeomorph hJI hJ hopen hleft hI hIn hJn hc hcJ x.1.time
  let B := (((↑) : S.slice (S.time (e x).val) → F.regularPart) ⁻¹' S.sliceBall (e x).val r)
  have hB : es ⁻¹' B =
      (((↑) : SJ.slice (SJ.time x) → (F.restrict hJI).regularPart) ⁻¹' SJ.sliceBall x r) := by
    ext z
    change (S.time (e z.1).val = S.time (e x).val ∧
        S.sliceEDist (S.time (e x).val) (e x).val (e z.1).val < ENNReal.ofReal r) ↔
      (SJ.time z.1 = SJ.time x ∧ SJ.sliceEDist (SJ.time x) x z.1 < ENNReal.ofReal r)
    have ht : SJ.time z.1 = SJ.time x := z.2
    have hd := sliceEDist_restrictRegularPart hJI hJ hopen hleft hI hIn hJn hc hcJ x z.1 ht
    exact ⟨fun h => ⟨ht, hd.trans_lt h.2⟩, fun h => ⟨ht, hd.symm.trans_lt h.2⟩⟩
  rw [← hB]
  exact (congrArg IsCompact (es.preimage_closure B).symm).to_iff.trans es.isCompact_preimage

/-- Unscathedness agrees when the actual admitted open window is retained. -/
theorem isExtendedOpenUnscathed_restrictRegularPart_iff
    (x : (F.restrict hJI).regularPart) (L : ℝ≥0∞) (Tp : ℝ)
    (hwindow : ∀ t ∈ I, ENNReal.ofReal ((x.1.time : ℝ) - t) < L ^ (2 : ℕ) →
      t < (x.1.time : ℝ) + Tp → t ∈ J) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    SJ.IsExtendedOpenUnscathed x L Tp ↔ S.IsExtendedOpenUnscathed (e x).val L Tp := by
  intro e SJ S
  constructor
  · intro hu
    refine ⟨fun r hr hrL =>
      (isCompact_closure_sliceBall_restrictRegularPart_iff hJI hJ hopen hleft
        hI hIn hJn hc hcJ x r).mp (hu.1 r hr hrL), ?_⟩
    intro y hyt hd t ht hm hp
    have htime : (y.1.time : ℝ) = ((e x).val.1.time : ℝ) := hyt
    have hytJ : (y.1.time : ℝ) ∈ J := htime.symm ▸ (e x).2
    let yJ := e.symm ⟨y, hytJ⟩
    have he : (e yJ).val = y := congrArg Subtype.val (e.apply_symm_apply _)
    have htJ : SJ.time yJ = SJ.time x := (congrArg S.time he).trans hyt
    have hd' : S.sliceEDist (SJ.time x) (e x).val (e yJ).val < L := he.symm ▸ hd
    have hcut := hu.2 yJ htJ
      ((sliceEDist_restrictRegularPart hJI hJ hopen hleft
        hI hIn hJn hc hcJ x yJ htJ).trans_lt hd')
      t (hwindow t ht hm hp) hm hp
    have horig : t ∈ S.survivalTimes (e yJ).val ∩ J :=
      (survivalTimes_restrictRegularPart hJI hJ hopen hleft hI hIn hJn hc hcJ yJ) ▸ hcut
    exact he ▸ horig.1
  · intro hu
    refine ⟨fun r hr hrL =>
      (isCompact_closure_sliceBall_restrictRegularPart_iff hJI hJ hopen hleft
        hI hIn hJn hc hcJ x r).mpr (hu.1 r hr hrL), ?_⟩
    intro y hyt hd t ht hm hp
    have hd' := (sliceEDist_restrictRegularPart hJI hJ hopen hleft
      hI hIn hJn hc hcJ x y hyt).symm.trans_lt hd
    have horig := hu.2 (e y).val hyt hd' t (hJI ht) hm hp
    exact (survivalTimes_restrictRegularPart hJI hJ hopen hleft
      hI hIn hJn hc hcJ y).symm ▸ ⟨horig, ht⟩

end Bamler.MetricFlow
