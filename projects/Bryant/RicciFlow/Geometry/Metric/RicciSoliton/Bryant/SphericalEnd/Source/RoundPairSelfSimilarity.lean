/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundFlowDilation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledPairComposition

/-! # Measured self-similarity of the round metric flow pair -/
noncomputable section
open Set Function MeasureTheory Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
universe u
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Any two measured round presentations agree on the full strict past after an
arbitrary positive parabolic dilation. This includes all conditional heat rows. -/
theorem roundPair_rescaled_aeIsometry (hQ : IsRoundShrinkingCylinder Q)
    (hV : IsRoundShrinkingCylinder V) (c : ℝ≥0) [NeZero c] :
    Nonempty ((Q.parabolicRescale c 0).AEIsometry V) := by
  obtain ⟨hq,e,he,hμ⟩ := hQ
  obtain ⟨hv,k,hk,hν⟩ := hV
  have hc : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne c))
  let R := Q.parabolicRescale c 0
  have hU : Iio (0 : ℝ) ⊆ R.times := by
    intro s hs
    change (s-0)/(c:ℝ)^2 ∈ Q.times
    rw [sub_zero]
    exact hq (div_neg_of_neg_of_pos hs (sq_pos_of_pos hc))
  let s (t : Iio (0 : ℝ)) : Iio (0 : ℝ) :=
    ⟨((t : ℝ) - 0) / (c : ℝ)^2, by
      rw [sub_zero]
      exact div_neg_of_neg_of_pos t.2 (sq_pos_of_pos hc)⟩
  have hst (t : Iio (0 : ℝ)) : dilatedRoundTime c hc (s t) = t := by
    apply Subtype.ext
    change (c:ℝ)^2*(((t:ℝ)-0)/(c:ℝ)^2) = _
    rw [sub_zero,mul_div_cancel₀ _ (sq_pos_of_pos hc).ne']
  let tR (t : Iio (0 : ℝ)) : R.times := ⟨t,hU t.2⟩
  let (t : Iio (0 : ℝ)) : MetricSpace (R.flow.Slice (tR t)) := R.flow.metric (tR t)
  let (t : Iio (0 : ℝ)) : MeasurableSpace (R.flow.Slice (tR t)) := R.flow.measurableSpace (tR t)
  let (t : Iio (0 : ℝ)) : BorelSpace (R.flow.Slice (tR t)) := R.flow.borelSpace (tR t)
  let A (t : Iio (0 : ℝ)) : (Q.flow.restrict hq).Slice (s t) ≃ᵐ R.flow.Slice (tR t) :=
    Q.flow.parabolicRescaleEquiv c 0 (tR t)
  let J (t : Iio (0 : ℝ)) := roundFlowDilation e k hc (s t)
  let B (t : Iio (0 : ℝ)) := (V.flow.restrict hv).sliceCongr (hst t)
  let idx (t : Iio (0 : ℝ)) : R.flow.Slice (tR t) ≃ᵢ (V.flow.restrict hv).Slice t := {
    toEquiv := ((A t).symm.toEquiv.trans (J t).toEquiv).trans (B t).toEquiv
    isometry_toFun := fun x y => by
      obtain ⟨w,rfl⟩ := (A t).surjective x
      obtain ⟨z,rfl⟩ := (A t).surjective y
      change edist (B t (J t ((A t).symm (A t w)))) (B t (J t ((A t).symm (A t z)))) =
        edist (A t w) (A t z)
      rw [MeasurableEquiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply,(B t).edist_eq,
        roundFlowDilation_edist hc he hk,ENNReal.ofReal_coe_nnreal]
      exact (Q.flow.edist_parabolicRescaleEquiv c 0 (tR t) w z).symm }
  refine ⟨{ times := Iio 0, subset_left := hU, subset_right := hv,
            null_left := ?_, null_right := ?_, iso := {slice := idx,map_kernel := ?_},
            map_probability := ?_ }⟩
  · apply measure_mono_null (t := {(0:ℝ)}) _ (measure_singleton _)
    intro r hr
    have hh := (Q.parabolicRescale c 0).subset hr.1
    change (r-0)/(c:ℝ)^2 ≤ 0 at hh
    have hle := (div_le_iff₀ (sq_pos_of_pos hc)).mp hh
    exact le_antisymm (by linarith) (le_of_not_gt hr.2)
  · apply measure_mono_null (t := {(0:ℝ)}) _ (measure_singleton _)
    exact fun r hr => le_antisymm (V.subset hr.1) (le_of_not_gt hr.2)
  · intro a b hab x
    rcases lt_or_eq_of_le hab with hab | rfl
    · have hlt : s a < s b := div_lt_div_of_pos_right
        (sub_lt_sub_right (show (a:ℝ) < b from hab) 0) (sq_pos_of_pos hc)
      let y := (A b).symm x
      have hcomp : ⇑(idx a) = B a ∘ J a ∘ (A a).symm := rfl
      change (R.flow.kernel (tR a) (tR b) hab.le x).map (idx a) =
        (V.flow.restrict hv).kernel a b hab.le (B b (J b y))
      rw [hcomp,← Measure.map_map (B a).continuous.measurable
        ((J a).continuous.measurable.comp (A a).symm.measurable),
        ← Measure.map_map (J a).continuous.measurable (A a).symm.measurable]
      have ha : (R.flow.kernel (tR a) (tR b) hab.le x).map (A a).symm =
          (Q.flow.restrict hq).kernel (s a) (s b) hlt.le y :=
        Q.flow.map_symm_parabolicRescale_kernel c 0 (s' := tR a) (t' := tR b) hab.le x
      rw [ha]
      have hj := roundFlowDilation_kernel hc he hk hlt y
      rw [hj]
      exact (V.flow.restrict hv).map_sliceCongr_kernel (hst a) (hst b) _ _ (J b y)
    · change (R.flow.kernel (tR a) (tR a) le_rfl x).map (idx a) =
        (V.flow.restrict hv).kernel a a le_rfl (idx a x)
      erw [R.flow.kernel_refl (tR a),(V.flow.restrict hv).kernel_refl a]
      exact Measure.map_dirac' (idx a).continuous.measurable x
  · intro a
    let μ := Q.conjugate.restrict Q.flow hq
    let ν := V.conjugate.restrict V.flow hv
    have hj := roundFlowDilation_probability (e := e) (e' := k) hc μ ν hμ hν (s a)
    have hcomp : ⇑(idx a) = B a ∘ J a ∘ (A a).symm := rfl
    change (R.conjugate.probability (tR a)).toMeasure.map (idx a) = (ν.probability a).toMeasure
    rw [hcomp,← Measure.map_map (B a).continuous.measurable
      ((J a).continuous.measurable.comp (A a).symm.measurable),
      ← Measure.map_map (J a).continuous.measurable (A a).symm.measurable]
    change ((((μ.probability (s a)).toMeasure.map (A a)).map (A a).symm).map (J a)).map (B a) = _
    rw [MeasurableEquiv.map_symm_map,hj]
    exact ν.map_sliceCongr_probability (V.flow.restrict hv) _

end BryantBlueprint.SphericalEnd
