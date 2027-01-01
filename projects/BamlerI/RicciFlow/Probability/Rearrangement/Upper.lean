/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The signed decreasing rearrangement on the probability interval

The interior value is the supremum of the actual closed-tail thresholds.
The measurable extension is zero outside `(0,1)`; endpoint values play no role
in its signed law or integrals. All atoms and plateau values are retained.
This is the original rearrangement used in the Claim in the proof of Bamler
arXiv:2008.07093v3 Proposition 4.2, not a Gaussian-smoothed replacement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace ProbabilityTheory

/-- The literal closed-upper-tail supremum; its source meaning is on `(0,1)`. -/
def upperRearrangement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : Ω → ℝ) (a : ℝ) : ℝ :=
  sSup {c : ℝ | a ≤ μ.real {x | c ≤ q x}}

/-- A finite extension of the source rearrangement, fixed to zero off `(0,1)`. -/
def upperRearrangementUnit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : Ω → ℝ) (a : ℝ) : ℝ :=
  if a ∈ Ioo 0 1 then upperRearrangement μ q a else 0

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {q : Ω → ℝ}

private theorem threshold_nonempty {L : ℝ} (hL : ∀ x, L ≤ q x)
    {a : ℝ} (ha : a < 1) : {c : ℝ | a ≤ μ.real {x | c ≤ q x}}.Nonempty := by
  refine ⟨L, ?_⟩
  have he : {x | L ≤ q x} = univ := Set.eq_univ_of_forall hL
  change a ≤ μ.real {x | L ≤ q x}
  simpa [he] using ha.le

omit [IsProbabilityMeasure μ] in
private theorem threshold_le {U : ℝ} (hU : ∀ x, q x ≤ U)
    {a c : ℝ} (ha : 0 < a) (hc : a ≤ μ.real {x | c ≤ q x}) : c ≤ U := by
  by_contra hn
  have he : {x | c ≤ q x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_le.mpr (lt_of_le_of_lt (hU x) (lt_of_not_ge hn))
  have : a ≤ 0 := by simpa only [he, measureReal_empty] using hc
  exact (not_le_of_gt ha) this

omit [IsProbabilityMeasure μ] in
private theorem threshold_bddAbove {U : ℝ} (hU : ∀ x, q x ≤ U)
    {a : ℝ} (ha : 0 < a) : BddAbove {c : ℝ | a ≤ μ.real {x | c ≤ q x}} :=
  ⟨U, fun _ hc => threshold_le μ hU ha hc⟩

/-- Exact closed tails, including atoms: this supplies the source's interior
superlevel identity without a continuity or atomlessness premise on the law. -/
theorem le_upperRearrangement_iff (hq : Measurable q)
    (hbounded : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U)
    {a b : ℝ} (ha : a ∈ Ioo 0 1) :
    b ≤ upperRearrangement μ q a ↔ a ≤ μ.real {x | b ≤ q x} := by
  obtain ⟨L, U, hb⟩ := hbounded
  have hn := threshold_nonempty μ (fun x => (hb x).1) ha.2
  have hB := threshold_bddAbove μ (fun x => (hb x).2) ha.1
  constructor
  · intro h
    let c : ℕ → ℝ := fun n => b - 1 / ((n : ℝ) + 1)
    have hc : Tendsto c atTop (𝓝 b) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hm : Monotone c := by
      intro n m hnm
      dsimp [c]
      have hp : (0 : ℝ) < n + 1 := by positivity
      have hnm' : (n : ℝ) + 1 ≤ m + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
      exact sub_le_sub_left (one_div_le_one_div_of_le hp hnm') b
    have hh (n : ℕ) : a ≤ μ.real {x | c n ≤ q x} := by
      have hlt : c n < upperRearrangement μ q a := by
        have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [c]
        linarith
      obtain ⟨d, hd, hcd⟩ := exists_lt_of_lt_csSup hn hlt
      exact hd.trans (measureReal_mono (fun x hx => hcd.le.trans hx))
    have hi : (⋂ n, {x | c n ≤ q x}) = {x | b ≤ q x} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      constructor
      · intro hx
        exact le_of_tendsto hc (Eventually.of_forall hx)
      · intro hx n
        have hp : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        exact (show c n ≤ b by dsimp [c]; linarith).trans hx
    have ht := tendsto_measure_iInter_atTop
      (μ := μ) (s := fun n => {x | c n ≤ q x})
      (fun n => (hq measurableSet_Ici).nullMeasurableSet)
      (fun n m hnm x hx => (hm hnm).trans hx)
      ⟨0, measure_ne_top μ _⟩
    rw [hi] at ht
    have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ {x | b ≤ q x})).comp ht
    exact ge_of_tendsto ht' (Eventually.of_forall hh)
  · intro h
    exact le_csSup hB h

/-- The original interior rearrangement is antitone. -/
theorem antitoneOn_upperRearrangement
    (hbounded : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) :
    AntitoneOn (upperRearrangement μ q) (Ioo 0 1) := by
  obtain ⟨L, U, hb⟩ := hbounded
  intro a ha b hb' hab
  exact csSup_le_csSup (threshold_bddAbove μ (fun x => (hb x).2) ha.1)
    (threshold_nonempty μ (fun x => (hb x).1) hb'.2) (fun c hc => hab.trans hc)

/-- Bounds for the original data are preserved at every interior quantile. -/
theorem upperRearrangement_mem_Icc {L U : ℝ} (hb : ∀ x, q x ∈ Icc L U)
    {a : ℝ} (ha : a ∈ Ioo 0 1) : upperRearrangement μ q a ∈ Icc L U := by
  have hB := threshold_bddAbove μ (fun x => (hb x).2) ha.1
  have hn := threshold_nonempty μ (fun x => (hb x).1) ha.2
  refine ⟨le_csSup hB ?_, csSup_le hn (fun _ hc => threshold_le μ
    (fun x => (hb x).2) ha.1 hc)⟩
  have he : {x | L ≤ q x} = univ := Set.eq_univ_of_forall (fun x => (hb x).1)
  change a ≤ μ.real {x | L ≤ q x}
  simpa [he] using ha.2.le

/-- Constant signed inputs retain that value at every interior point. -/
theorem upperRearrangement_const (c : ℝ) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    upperRearrangement μ (fun _ => c) a = c := by
  have h := upperRearrangement_mem_Icc μ (fun _ => (show c ∈ Icc c c from ⟨le_rfl, le_rfl⟩)) ha
  exact le_antisymm h.2 h.1

omit [IsProbabilityMeasure μ] in
/-- On the source domain, the finite extension is the exact source supremum. -/
theorem upperRearrangementUnit_eq {a : ℝ} (ha : a ∈ Ioo 0 1) :
    upperRearrangementUnit μ q a = upperRearrangement μ q a := by
  simp only [upperRearrangementUnit, ite_eq_left ha]

/-- The finite extension is measurable even for laws with plateau atoms. -/
theorem measurable_upperRearrangementUnit (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) :
    Measurable (upperRearrangementUnit μ q) := by
  apply measurable_of_Ici
  intro b
  have he : upperRearrangementUnit μ q ⁻¹' Ici b =
      (Ioo 0 1 ∩ Iic (μ.real {x | b ≤ q x})) ∪
        (if b ≤ 0 then (Ioo 0 1)ᶜ else ∅) := by
    ext a
    by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · by_cases hb0 : b ≤ 0 <;>
        simp [upperRearrangementUnit, ha, hb0, le_upperRearrangement_iff μ hq hb ha]
    · by_cases hb0 : b ≤ 0 <;> simp [upperRearrangementUnit, ha, hb0]
  rw [he]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (by split_ifs <;> measurability)

private theorem volume_unit_closed_tail {t : ℝ} (ht : t ∈ Icc 0 1) :
    volume (Ioo (0 : ℝ) 1 ∩ Iic t) = ENNReal.ofReal t := by
  by_cases hlt : t < 1
  · have he : Ioo (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
      ext a
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨ha, _⟩, hat⟩; exact ⟨ha, hat⟩
      · rintro ⟨ha, hat⟩; exact ⟨⟨ha, hat.trans_lt hlt⟩, hat⟩
    rw [he, Real.volume_Ioc, sub_zero]
  · have he : t = 1 := le_antisymm ht.2 (le_of_not_gt hlt)
    subst t
    have he' : Ioo (0 : ℝ) 1 ∩ Iic 1 = Ioo 0 1 :=
      inter_eq_left.mpr (fun _ hx => hx.2.le)
    rw [he', Real.volume_Ioo]
    norm_num

/-- The actual full signed law, with respect to length on the unit interval.
There is no loss of mass at zero and no atomlessness assumption. -/
theorem map_upperRearrangementUnit (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) :
    Measure.map (upperRearrangementUnit μ q) (volume.restrict (Ioo 0 1)) =
      Measure.map q μ := by
  have hm := measurable_upperRearrangementUnit μ hq hb
  let : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; finiteness)
  apply Measure.ext_of_Ici
  intro b
  rw [Measure.map_apply hm measurableSet_Ici, Measure.map_apply hq measurableSet_Ici,
    Measure.restrict_apply (hm measurableSet_Ici)]
  have he : upperRearrangementUnit μ q ⁻¹' Ici b ∩ Ioo 0 1 =
      Ioo 0 1 ∩ Iic (μ.real {x | b ≤ q x}) := by
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iic]
    by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · simp only [ha, and_true, true_and, upperRearrangementUnit_eq μ ha,
        le_upperRearrangement_iff μ hq hb ha]
    · simp only [ha, and_false, false_and]
  rw [he, volume_unit_closed_tail ⟨measureReal_nonneg, measureReal_le_one⟩,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rfl

/-- The literal source supremum is measurable for length restricted to its
domain; no value at an endpoint is asserted. -/
theorem aemeasurable_upperRearrangement
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) :
    AEMeasurable (upperRearrangement μ q) (volume.restrict (Ioo 0 1)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioo
    (antitoneOn_upperRearrangement μ hb)

/-- The original supremum itself has the full signed law of the input under
length on `(0,1)`, independently of its totalized values elsewhere. -/
theorem map_upperRearrangement (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) :
    Measure.map (upperRearrangement μ q) (volume.restrict (Ioo 0 1)) =
      Measure.map q μ := by
  rw [← map_upperRearrangementUnit μ hq hb]
  apply Measure.map_congr
  exact (ae_restrict_mem measurableSet_Ioo).mono fun a ha =>
    (upperRearrangementUnit_eq μ ha).symm

private theorem integrable_bounded_observable (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => φ (q x)) μ := by
  obtain ⟨L, U, hb⟩ := hb
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun y => ‖φ y‖) (Icc L U) from hφ.norm.continuousOn)
  exact Integrable.of_bound (hφ.measurable.comp hq).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC ⟨q x, hb x, rfl⟩)

/-- Every continuous observable of the source rearrangement is integrable on
its unit domain. Thus subsequent moment identities use finite integrals. -/
theorem integrable_comp_upperRearrangement (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun a => φ (upperRearrangement μ q a)) (Ioo 0 1) volume := by
  have hi : Integrable φ (Measure.map q μ) :=
    (integrable_map_measure hφ.aestronglyMeasurable hq.aemeasurable).mpr
      (integrable_bounded_observable μ hq hb hφ)
  rw [← map_upperRearrangement μ hq hb] at hi
  exact hi.comp_aemeasurable (aemeasurable_upperRearrangement μ hb)

/-- The source integral of every continuous observable is preserved, with the
same original signed input and no change of distribution. -/
theorem integral_comp_upperRearrangement (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ a in (0 : ℝ)..1, φ (upperRearrangement μ q a)) = ∫ x, φ (q x) ∂μ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [← integral_map (aemeasurable_upperRearrangement μ hb) hφ.aestronglyMeasurable,
    map_upperRearrangement μ hq hb, integral_map hq.aemeasurable hφ.aestronglyMeasurable]

/-- The signed mean of the literal source rearrangement equals the input mean. -/
theorem integral_upperRearrangement (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) :
    (∫ a in (0 : ℝ)..1, upperRearrangement μ q a) = ∫ x, q x ∂μ :=
  integral_comp_upperRearrangement μ hq hb continuous_id

/-- Bamler's internal `eq_int_haa_0` once the actual input is centered. -/
theorem integral_upperRearrangement_eq_zero (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) (hmean : (∫ x, q x ∂μ) = 0) :
    (∫ a in (0 : ℝ)..1, upperRearrangement μ q a) = 0 :=
  (integral_upperRearrangement μ hq hb).trans hmean

/-- The source absolute moments are finite on both probability spaces. -/
theorem integrable_abs_rpow_upperRearrangement (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x => |q x| ^ p) μ ∧
      IntervalIntegrable (fun a => |upperRearrangement μ q a| ^ p) volume 0 1 := by
  have hc : Continuous (fun x : ℝ => |x| ^ p) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  exact ⟨integrable_bounded_observable μ hq hb hc,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrable_comp_upperRearrangement μ hq hb hc)⟩

/-- Bamler's internal `eq_int_q_p_h_p`, with the original supremum and every
finite real exponent at least one. Both sides are integrable by boundedness. -/
theorem integral_abs_rpow_upperRearrangement (hq : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, |q x| ^ p ∂μ) = ∫ a in (0 : ℝ)..1, |upperRearrangement μ q a| ^ p := by
  exact (integral_comp_upperRearrangement μ hq hb
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith)))).symm

end ProbabilityTheory
