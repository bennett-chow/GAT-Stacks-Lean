/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RectangleLebesgueTesting
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RectangleLineEstimate
import Mathlib.MeasureTheory.Measure.Regular

/-! # Almost-everywhere height crossings of regular parts of longitudinal lines -/
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd

/-- A cap on the true regular potential, extended with the same upper value
where the smooth chart union is absent. -/
def regularCappedHeight {X : Type*} (U : Set X) (F : X → ℝ) (b : ℝ) (y : X) : ℝ := by
  classical
  exact if y ∈ U then min (F y) b else b

theorem measurable_regularCappedHeight {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {U : Set X} (hU : IsOpen U) {F : X → ℝ}
    (hF : ContinuousOn F U) (b : ℝ) : Measurable (regularCappedHeight U F b) := by
  apply measurable_of_restrict_of_restrict_compl hU.measurableSet
  · have he : U.domRestrict (regularCappedHeight U F b) = fun y : U => min (F y) b := by
      funext x
      simp only [domRestrict_apply, regularCappedHeight, ite_eq_left x.2]
    rw [he]
    exact (hF.domRestrict.min continuous_const).measurable
  · have he : Uᶜ.domRestrict (regularCappedHeight U F b) = fun _ => b := by
      funext x
      simp only [domRestrict_apply, regularCappedHeight, ite_eq_right x.2]
    rw [he]
    exact measurable_const

private theorem measurable_regular_slab_graph {Z : Type*} [MetricSpace Z] [ProperSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] {U : Set (Z × ℝ)}
    (hU : IsOpen U) {F : Z × ℝ → ℝ} (hF : ContinuousOn F U) (c d : ℝ) :
    MeasurableSet ((fun p : Z × ℝ => (p.1, F p)) '' (U ∩ Prod.snd ⁻¹' Icc c d)) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let G (u : U) := (u.val.1, F u)
  have hG : Continuous G := (continuous_fst.comp continuous_subtype_val).prodMk hF.domRestrict
  let V : Set U := (fun u : U => u.val.2) ⁻¹' Icc c d
  have hV : IsClosed V := isClosed_Icc.preimage (continuous_snd.comp continuous_subtype_val)
  have he : (fun p : Z × ℝ => (p.1, F p)) '' (U ∩ Prod.snd ⁻¹' Icc c d) =
      ⋃ n, G '' (compactCovering U n ∩ V) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
      exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, ⟨hn, hd⟩, rfl⟩
    · intro hy
      obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x.val, ⟨x.2, hx.2⟩, rfl⟩
  rw [he]
  exact MeasurableSet.iUnion (fun n =>
    (((isCompact_compactCovering U n).inter_right hV).image hG).measurableSet)

/-- Compact rectangle tests imply a.e. true regular crossings at every intermediate
height between increasing capped endpoints, including endpoints outside the regular
part. The pair of endpoint parameters is retained in the product null statement. -/
theorem ae_regular_capped_line_crossings
    {U : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hF : ContinuousOn F U) (b : ℝ)
    (hnull : ∀ V : Set (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ × ℝ), IsCompact V →
      (∀ v ∈ V, v.2.1 < v.2.2.1 ∧ v.2.2.2 ≤ b ∧ (v.1, v.2.1) ∈ U) →
      (∀ v ∈ V, ∀ y ∈ U, y.1 = v.1 →
        (y.2 = v.2.1 → F y < v.2.2.2) ∧ (y.2 = v.2.2.1 → v.2.2.2 < F y) ∧
        (y.2 ∈ Icc v.2.1 v.2.2.1 → F y ≠ v.2.2.2)) → volume V = 0) :
    ∀ᵐ p : (EuclideanSpace ℝ (Fin 3) × ℝ) × ℝ,
      ∀ c d : ℚ, (c:ℝ) < p.1.2 → p.1.2 < p.2 → p.2 < (d:ℝ) →
      ∀ᵐ a : ℝ, a ∈ Ioo (regularCappedHeight U F b p.1)
            (regularCappedHeight U F b (p.1.1, p.2)) →
        a ∈ (fun v => F (p.1.1, v)) '' ({v | (p.1.1, v) ∈ U ∧ F (p.1.1, v) < b} ∩ Icc (c:ℝ) d) := by
  classical
  let Z := EuclideanSpace ℝ (Fin 3)
  let : (volume : Measure (Z × ℝ × ℝ × ℝ)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let H := regularCappedHeight U F b
  have hH := measurable_regularCappedHeight hU hF b
  have hle (y) : H y ≤ b := by
    by_cases h : y ∈ U <;> simp [H, regularCappedHeight, h]
  have hcd (c d : ℚ) : ∀ᵐ p : (Z × ℝ) × ℝ, (c : ℝ) < p.1.2 → p.1.2 < p.2 → p.2 < (d:ℝ) →
      ∀ᵐ a : ℝ, a ∈ Ioo (H p.1) (H (p.1.1, p.2)) →
      a ∈ (fun v => F (p.1.1, v)) '' ({v | (p.1.1, v) ∈ U ∧ F (p.1.1, v)<b} ∩ Icc (c:ℝ) d) := by
    let L (v : Z × ℝ × ℝ × ℝ) := (v.1, v.2.1)
    let R (v : Z × ℝ × ℝ × ℝ) := (v.1, v.2.2.1)
    let A (v : Z × ℝ × ℝ × ℝ) := v.2.2.2
    let graph := (fun y : Z × ℝ => (y.1, F y)) '' (U ∩ Prod.snd ⁻¹' Icc (c:ℝ) d)
    let bad := {v | (c:ℝ)<(L v).2 ∧ (L v).2<(R v).2 ∧ (R v).2<(d:ℝ) ∧
      H (L v)<A v ∧ A v<H (R v) ∧ (v.1, A v) ∉ graph}
    have gm : MeasurableSet graph := measurable_regular_slab_graph hU hF c d
    have hL : Measurable L := measurable_fst.prodMk measurable_snd.fst
    have hR : Measurable R := measurable_fst.prodMk measurable_snd.snd.fst
    have hA : Measurable A := measurable_snd.snd.snd
    have hb : MeasurableSet bad := (measurableSet_lt measurable_const hL.snd).inter
      ((measurableSet_lt hL.snd hR.snd).inter ((measurableSet_lt hR.snd measurable_const).inter
      ((measurableSet_lt (hH.comp hL) hA).inter ((measurableSet_lt hA (hH.comp hR)).inter
      ((measurable_fst.prodMk hA) gm.compl)))))
    have hzero : volume bad = 0 := by
      rw [hb.measure_eq_iSup_isCompact]
      apply le_antisymm _ (show (0:ℝ≥0∞) ≤ _ from zero_le)
      apply iSup_le
      intro K
      apply iSup_le
      intro hK
      apply iSup_le
      intro hcomp
      exact (hnull K hcomp (fun q hq => by
        obtain ⟨_, hlr, _, hl, hr, _⟩ := hK hq
        refine ⟨hlr, (hr.trans_le (hle _)).le, ?_⟩
        by_contra hn
        have he : H (L q) = b := ite_eq_right hn
        exact ((hl.trans hr).not_ge (he ▸ hle _)))
        (fun q hq y hy hzy => by
          obtain ⟨hcl, _, hrd, hl, hr, hg⟩ := hK hq
          refine ⟨fun hyl => ?_, fun hyr => ?_, fun hvr he => ?_⟩
          · have he : y = L q := Prod.ext hzy hyl
            have hmin : min (F y) b < A q := by
              simpa [← he, H, regularCappedHeight, hy] using hl
            exact (min_lt_iff.mp hmin).resolve_right ((hr.trans_le (hle _)).not_gt)
          · have he : y = R q := Prod.ext hzy hyr
            have hmin : A q < min (F y) b := by
              simpa [← he, H, regularCappedHeight, hy] using hr
            exact hmin.trans_le (min_le_left _ _)
          · exact hg ⟨y, ⟨hy, ⟨hcl.le.trans hvr.1, hvr.2.trans hrd.le⟩⟩, Prod.ext hzy he⟩)).le
    let e₁ : (((Z × ℝ) × ℝ) × ℝ) ≃ᵐ ((Z × ℝ) × ℝ × ℝ) := MeasurableEquiv.prodAssoc
    let e₂ : ((Z × ℝ) × ℝ × ℝ) ≃ᵐ (Z × ℝ × ℝ × ℝ) := MeasurableEquiv.prodAssoc
    have hmp : MeasurePreserving (e₂ ∘ e₁) volume volume :=
      (show MeasurePreserving e₂ from volume_preserving_prodAssoc).comp
        (show MeasurePreserving e₁ from volume_preserving_prodAssoc)
    have hp := (hmp.measure_preimage hb.nullMeasurableSet).trans hzero
    have hgood := measure_eq_zero_iff_ae_notMem.mp hp
    filter_upwards [Measure.ae_ae_of_ae_prod hgood] with p ht
    obtain ⟨⟨z, l⟩, r⟩ := p
    intro hc hlr hd
    filter_upwards [ht] with a ha hh
    have hg : (z, a) ∈ graph := by
      by_contra hn
      exact ha ⟨hc, hlr, hd, hh.1, hh.2, hn⟩
    obtain ⟨y, ⟨hy, hv⟩, he⟩ := hg
    have hzy : y.1 = z := congrArg Prod.fst he
    have hfy : F y = a := congrArg Prod.snd he
    have hxy : (z, y.2) = y := by rw [← hzy]
    refine ⟨y.2, ⟨⟨hxy.symm ▸ hy, ?_⟩, hv⟩, hxy.symm ▸ hfy⟩
    rw [hxy, hfy]
    exact hh.2.trans_le (hle _)
  exact ae_all_iff.mpr fun c => ae_all_iff.mpr (hcd c)

end BryantBlueprint.SphericalEnd
