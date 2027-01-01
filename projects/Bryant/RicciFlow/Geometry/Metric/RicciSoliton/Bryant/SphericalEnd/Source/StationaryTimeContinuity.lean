/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryVariance
import RicciFlow.Bamler.MetricFlow.TimeContinuityCountable
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! # Every time is continuous in a stationary measured presentation

Bamler's countable-exception theorem supplies a single earlier good time. Translating
the heat kernel based at a later actual point supplies the local full-support witness
in Theorem 4.9 at the desired time. -/

noncomputable section
open Set Filter MeasureTheory Bamler TopologicalSpace
open scoped Topology NNReal ENNReal
universe u
namespace BryantBlueprint.SphericalEnd
variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SigmaCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {F : MetricFlow.{u} (Iio (0 : ℝ))} {e : SliceCoordinates X F}
  {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
  (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
  (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
    ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
      EqOn φ 1 K ∧ Function.support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)

include he hcut in
private theorem meanDistance_row_equal_of_sub_eq (a b c t : Iio (0 : ℝ)) (hab : a < b)
    (hct : c < t) (h : (b : ℝ) - a = (t : ℝ) - c) (x : X) :
    metricMeanDistance (F.kernel a b hab.le (e b x)) (F.kernel a b hab.le (e b x)) =
      metricMeanDistance (F.kernel c t hct.le (e t x)) (F.kernel c t hct.le (e t x)) := by
  let j := (e a).symm.trans (e c)
  have hj : Isometry j := fun p q => by
    change edist (e c ((e a).symm p)) (e c ((e a).symm q)) = _
    rw [he.distance, ← he.distance a, (e a).apply_symm_apply, (e a).apply_symm_apply]
  have hm := congrArg (fun μ : ProbabilityMeasure X => (μ : Measure X).map (e c))
    (backwardProbabilityIn_eq_of_sub_eq he hcut a b c t hab hct h x)
  change ((F.kernel a b hab.le (e b x)).map (e a).symm).map (e c) =
    ((F.kernel c t hct.le (e t x)).map (e c).symm).map (e c) at hm
  rw [Measure.map_map (e c).measurable (e a).symm.measurable,
    Measure.map_map (e c).measurable (e c).symm.measurable,
    (e c).self_comp_symm,Measure.map_id] at hm
  rw [← hm]
  exact (metricMeanDistance_map_isometry _ _ hj).symm

include he hcut in
/-- Time continuity on all negative times follows from concentration, full support and
the stationary metric and generator; no global curvature estimate enters. -/
theorem isTimeContinuous_of_stationary_rows {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hsupp : ∀ t, F.sliceSupport t = univ) (x : X) : F.IsTimeContinuous := by
  intro t
  have hc := (F.countable_not_isTimeContinuousAt_of_fullSupport hH hsupp).image Subtype.val
  have hex : ∃ r ∈ Ioo ((t : ℝ)-1) t, r ∉ (Subtype.val '' {s | ¬ F.IsTimeContinuousAt s}) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) (by simp [Real.volume_Ioo])
      (ae_restrict_of_ae (ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq]
                                         using hc.measure_zero (μ := volume))))
  obtain ⟨r,hr,hgood⟩ := hex
  let a : Iio (0 : ℝ) := ⟨r,hr.2.trans t.2⟩
  have ha : F.IsTimeContinuousAt a := by
    by_contra hn
    exact hgood ⟨a,hn,rfl⟩
  obtain ⟨b,htb,hb⟩ := exists_between (show (t : ℝ) < 0 from t.2)
  let B : Iio (0 : ℝ) := ⟨b,hb⟩
  let g := r-(t : ℝ)
  have hg : g < 0 := sub_neg.mpr hr.2
  let D : Iio (0 : ℝ) := ⟨b+g,add_neg hb hg⟩
  let hW : Iio b ⊆ Iio (0 : ℝ) := fun _ h => h.trans hb
  let hV : Iio (D : ℝ) ⊆ Iio (0 : ℝ) := fun _ h => lt_trans h (show (D : ℝ) < 0 from D.2)
  let μ := F.kernelFlowFrom B (e B x) hW (fun _ ht => ht.le)
  let ν := F.kernelFlowFrom D (e D x) hV (fun _ ht => ht.le)
  have hfin (s T : Iio (0 : ℝ)) (h : s ≤ T) : metricVariance
      (F.kernel s T h (e T x)) (F.kernel s T h (e T x)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp only [edist_self,ne_eq,zero_pow,OfNat.ofNat_ne_zero,
      not_false_eq_true,
      zero_add,ENNReal.ofReal_ne_top])
      (hH s T h (e T x) (e T x))
  have haD : (a : ℝ) < D := by dsimp [a,D,g]; linarith
  have hcont := ha _ hV haD ν (fun u => hfin ⟨u,hV u.2⟩ D u.2.le)
  let tr (s : Iio b) : Iio (D : ℝ) :=
    ⟨(s : ℝ)+g,add_lt_add_of_lt_of_le (show (s : ℝ) < b from s.2) le_rfl⟩
  have htr : Continuous tr := (continuous_subtype_val.add continuous_const).subtype_mk _
  have href : tr ⟨t,htb⟩ = ⟨a,haD⟩ := Subtype.ext (by dsimp [tr,a,g]; ring)
  have hh := hcont.tendsto.comp (href ▸ htr.tendsto ⟨t,htb⟩)
  apply F.isTimeContinuousAt_of_local_fullSupport_conjugateHeatFlow hH t hW htb
    (sub_pos.mpr htb) (fun u h => by
      change u < b
      simpa only [add_sub_cancel] using h.2.2) μ
    (fun u => hfin ⟨u,hW u.2⟩ B u.2.le)
  · exact (F.sliceSupport_eq_kernel_support t B htb (e B x)).symm.trans (hsupp t)
  · let m (s : Iio b) := (metricMeanDistance (μ.probability s).toMeasure (μ.probability s)).toReal
    let n (s : Iio (D : ℝ)) :=
      (metricMeanDistance (ν.probability s).toMeasure (ν.probability s)).toReal
    have heq : n ∘ tr = m := by
      funext s
      exact congrArg ENNReal.toReal (meanDistance_row_equal_of_sub_eq he hcut
        ⟨tr s,hV (tr s).2⟩ D ⟨s,hW s.2⟩ B (tr s).2 s.2 (by dsimp [D,tr,B]; ring) x)
    change Tendsto (n ∘ tr) _ (𝓝 (n ⟨a,haD⟩)) at hh
    rw [← href,show n (tr ⟨t,htb⟩) = m ⟨t,htb⟩ from congrFun heq _,heq] at hh
    exact hh

end BryantBlueprint.SphericalEnd
