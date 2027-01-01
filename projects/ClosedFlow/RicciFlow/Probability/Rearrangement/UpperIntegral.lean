/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Rearrangement.Upper
import RicciFlow.Probability.Gaussian.Hinge
import RicciFlow.MeasureTheory.Integral.Threshold
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Initial and terminal integrals of the original signed rearrangement

The same literal closed-tail supremum supplies all intervals and moments.
Hinge identities preserve atoms and avoid choosing subsets of a plateau.
The Gaussian comparison used here is independent of this rearrangement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {q : Ω → ℝ}

/-- The original closed-tail convention gives upper semicontinuity on the
open source interval, including at plateau mass boundaries. -/
theorem upperSemicontinuousOn_upperRearrangement (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) :
    UpperSemicontinuousOn (upperRearrangement μ q) (Ioo 0 1) := by
  rw [upperSemicontinuousOn_iff_preimage_Ici]
  intro b
  refine ⟨Iic (μ.real {x | b ≤ q x}), isClosed_Iic, ?_⟩
  ext a
  simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iic]
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  · simp only [ha, true_and, le_upperRearrangement_iff μ hm hb ha]
  · simp only [ha, false_and]

/-- Both strict-tail inclusions from the original source proof, in pointwise
form on its open domain. Equality at a plateau mass is intentionally not
claimed for the strict tail. -/
theorem upperRearrangement_strict_tail_bounds (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {a b : ℝ} (ha : a ∈ Ioo 0 1) :
    (a < μ.real {x | b < q x} → b < upperRearrangement μ q a) ∧
      (b < upperRearrangement μ q a → a ≤ μ.real {x | b < q x}) := by
  constructor
  · intro hat
    by_contra hn
    have hha : upperRearrangement μ q a ≤ b := le_of_not_gt hn
    have hmap := congrArg (fun ν : Measure ℝ => ν (Ioi b))
      (map_upperRearrangementUnit μ hm hb)
    rw [Measure.map_apply (measurable_upperRearrangementUnit μ hm hb) measurableSet_Ioi,
      Measure.map_apply hm measurableSet_Ioi,
      Measure.restrict_apply
        ((measurable_upperRearrangementUnit μ hm hb) measurableSet_Ioi)] at hmap
    have hsub : upperRearrangementUnit μ q ⁻¹' Ioi b ∩ Ioo 0 1 ⊆ Ioo 0 a := by
      intro u hu
      refine ⟨hu.2.1, ?_⟩
      by_contra hua
      have hle := antitoneOn_upperRearrangement μ hb ha hu.2 (le_of_not_gt hua)
      have hgt : b < upperRearrangement μ q u := by
        simpa only [mem_preimage, mem_Ioi, upperRearrangementUnit_eq μ hu.2] using hu.1
      exact (not_lt_of_ge (hle.trans hha)) hgt
    have ht : μ {x | b < q x} ≤ ENNReal.ofReal a := by
      change μ (q ⁻¹' Ioi b) ≤ ENNReal.ofReal a
      rw [← hmap]
      simpa only [Real.volume_Ioo, sub_zero] using
        (show volume (upperRearrangementUnit μ q ⁻¹' Ioi b ∩ Ioo 0 1) ≤
          volume (Ioo 0 a) from measure_mono hsub)
    have hr : μ.real {x | b < q x} ≤ a := by
      simpa only [Measure.real, ENNReal.toReal_ofReal ha.1.le] using
        ENNReal.toReal_mono (by finiteness) ht
    exact (not_le_of_gt hat) hr
  · intro h
    obtain ⟨L, U, hbounds⟩ := hb
    have hn : {c : ℝ | a ≤ μ.real {x | c ≤ q x}}.Nonempty := by
      refine ⟨L, ?_⟩
      have he : {x | L ≤ q x} = univ := Set.eq_univ_of_forall (fun x => (hbounds x).1)
      change a ≤ μ.real {x | L ≤ q x}
      simpa [he] using ha.2.le
    obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup hn h
    exact hc.trans (measureReal_mono (fun x hx => hbc.trans_le hx))

private theorem integrable_observable (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => φ (q x)) μ := by
  have hi : Integrable φ
      (Measure.map (upperRearrangement μ q) (volume.restrict (Ioo 0 1))) :=
    (integrable_map_measure hφ.aestronglyMeasurable
      (aemeasurable_upperRearrangement μ hb)).mpr
        (integrable_comp_upperRearrangement μ hm hb hφ)
  rw [map_upperRearrangement μ hm hb] at hi
  exact hi.comp_aemeasurable hm.aemeasurable

private theorem intervalIntegrable_observable (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun u => φ (upperRearrangement μ q u)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    ((integrable_comp_upperRearrangement μ hm hb hφ).mono_set
      (Ioo_subset_Ioo ha hb1))

/-- Every continuous increasing observable has an exact initial hinge identity
at the SAME original quantile. No atomlessness or positivity of the observable
is required. -/
theorem integral_comp_upperRearrangement_initial_eq_hinge (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hmono : Monotone φ) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∫ u in (0 : ℝ)..a, φ (upperRearrangement μ q u)) =
      a * φ (upperRearrangement μ q a) +
        ∫ x, max (φ (q x) - φ (upperRearrangement μ q a)) 0 ∂μ := by
  let h := upperRearrangement μ q
  let c := φ (h a)
  let ψ : ℝ → ℝ := fun z => max (φ z - c) 0
  have hψ : Continuous ψ := (hφ.sub continuous_const).max continuous_const
  have hlo := intervalIntegrable_observable μ hm hb hψ le_rfl ha.1.le ha.2.le
  have hhi := intervalIntegrable_observable μ hm hb hψ ha.1.le ha.2.le le_rfl
  have hfi := intervalIntegrable_observable μ hm hb hφ le_rfl ha.1.le ha.2.le
  have hleft : (∫ u in (0 : ℝ)..a, ψ (h u)) = ∫ u in (0 : ℝ)..a, φ (h u) - c := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.1.le
    intro u hu
    exact max_eq_left (sub_nonneg.mpr (hmono
      (antitoneOn_upperRearrangement μ hb ⟨hu.1, hu.2.trans ha.2⟩ ha hu.2.le)))
  have hright : (∫ u in a..1, ψ (h u)) = 0 := by
    calc
      _ = ∫ _u in a..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ha.2.le
        intro u hu
        exact max_eq_right (sub_nonpos.mpr (hmono
          (antitoneOn_upperRearrangement μ hb ha ⟨ha.1.trans hu.1, hu.2⟩ hu.1.le)))
      _ = 0 := by simp
  have he := intervalIntegral.integral_add_adjacent_intervals hlo hhi
  rw [hleft, hright, add_zero, intervalIntegral.integral_sub hfi intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at he
  have hlaw := integral_comp_upperRearrangement μ hm hb hψ
  change (∫ u in (0 : ℝ)..1, ψ (h u)) = ∫ x, ψ (q x) ∂μ at hlaw
  rw [hlaw] at he
  change (∫ u in (0 : ℝ)..a, φ (h u)) = a * c + ∫ x, ψ (q x) ∂μ
  linarith

/-- Localization for any continuous increasing signed observable. The null
and full-mass cases use their integral identities before any interior quantile. -/
theorem setIntegral_comp_le_upperRearrangement (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hmono : Monotone φ) {A : Set Ω} (hA : MeasurableSet A) :
    (∫ x in A, φ (q x) ∂μ) ≤
      ∫ u in (0 : ℝ)..μ.real A, φ (upperRearrangement μ q u) := by
  by_cases h0 : μ.real A = 0
  · have hA0 : μ A = 0 := (measureReal_eq_zero_iff (measure_ne_top μ A)).mp h0
    simp [h0, Measure.restrict_eq_zero.mpr hA0]
  by_cases h1 : μ.real A = 1
  · have hc : μ Aᶜ = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).mp
      simp [measureReal_compl hA, h1]
    rw [h1, integral_comp_upperRearrangement μ hm hb hφ,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hc)]
  · have ha : μ.real A ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm h0), lt_of_le_of_ne measureReal_le_one h1⟩
    rw [integral_comp_upperRearrangement_initial_eq_hinge μ hm hb hφ hmono ha]
    simpa only [mul_comm] using setIntegral_le_threshold_add_hinge
      (integrable_observable μ hm hb hφ) A (φ (upperRearrangement μ q (μ.real A)))

/-- The source localized positive moment, for all masses in `[0,1]` and all
finite real exponents at least one, with the original rearrangement. -/
theorem setIntegral_pos_rpow_le_upperRearrangement (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {p : ℝ} (hp : 1 ≤ p)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∫ x in A, max (q x) 0 ^ p ∂μ) ≤
      ∫ u in (0 : ℝ)..μ.real A, max (upperRearrangement μ q u) 0 ^ p := by
  have hp0 : 0 ≤ p := by linarith
  exact setIntegral_comp_le_upperRearrangement μ hm hb
    ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp0))
    (fun _ _ hxy => Real.rpow_le_rpow (le_max_right _ _) (max_le_max hxy le_rfl) hp0) hA

/-- An arbitrary threshold bounds the initial integral. Unlike the exact
hinge identity, this estimate does not require evaluation at an endpoint. -/
theorem integral_upperRearrangement_initial_le_threshold (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {a : ℝ} (ha : a ∈ Icc 0 1) (c : ℝ) :
    (∫ u in (0 : ℝ)..a, upperRearrangement μ q u) ≤
      a * c + ∫ x, max (q x - c) 0 ∂μ := by
  let ψ : ℝ → ℝ := fun z => max (z - c) 0
  have hψ : Continuous ψ := (continuous_id.sub continuous_const).max continuous_const
  have hfi := intervalIntegrable_observable μ hm hb continuous_id le_rfl ha.1 ha.2
  have hψa := intervalIntegrable_observable μ hm hb hψ le_rfl ha.1 ha.2
  have hψ1 := intervalIntegrable_observable μ hm hb hψ le_rfl zero_le_one le_rfl
  calc
    _ ≤ ∫ u in (0 : ℝ)..a, c + ψ (upperRearrangement μ q u) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ha.1 hfi
        (intervalIntegrable_const.add hψa)
      intro u _
      dsimp [ψ]
      linarith [le_max_left (upperRearrangement μ q u - c) 0]
    _ = a * c + ∫ u in (0 : ℝ)..a, ψ (upperRearrangement μ q u) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hψa,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ a * c + ∫ u in (0 : ℝ)..1, ψ (upperRearrangement μ q u) := by
      apply add_le_add le_rfl
      exact intervalIntegral.integral_mono_interval le_rfl ha.1 ha.2
        (Eventually.of_forall fun _ => le_max_right _ _) hψ1
    _ = _ := by rw [integral_comp_upperRearrangement μ hm hb hψ]

/-- Gaussian set comparison bounds the original initial rearrangement
integral, with exactly the same scale coefficient. -/
theorem integral_upperRearrangement_initial_le_gaussianProfile (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A))
    {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∫ u in (0 : ℝ)..a, upperRearrangement μ q u) ≤ σ * standardGaussianProfile a := by
  let z := gaussianQuantile 0 1 (1 - a)
  have h1a : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have he : (σ * z) / σ = z := by field_simp
  have hc : cdf (gaussianReal 0 1) z = 1 - a := cdf_gaussianQuantile 0 one_ne_zero h1a
  have hp : gaussianPDFReal 0 1 z = standardGaussianProfile a := by
    rw [← standardGaussianProfile_cdf z, hc, standardGaussianProfile_one_sub]
  have hh := integral_hinge_le_gaussian_of_set_bound hm
    (integrable_observable μ hm hb continuous_id) hσ hset (σ * z)
  rw [integral_hinge_gaussian_scale hσ, he, hc, hp] at hh
  have hi := integral_upperRearrangement_initial_le_threshold μ hm hb
    ⟨ha.1.le, ha.2.le⟩ (σ * z)
  nlinarith

/-- Both pairs of original source profile inequalities, with all signs and
interior quantile values explicit. Centering controls the terminal integral. -/
theorem upperRearrangement_integral_bounds_of_gaussian_set_bound (hm : Measurable q)
    (hb : ∃ L U : ℝ, ∀ x, q x ∈ Icc L U) (hmean : (∫ x, q x ∂μ) = 0)
    {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A))
    {a : ℝ} (ha : a ∈ Ioo 0 1) :
    a * upperRearrangement μ q a ≤ (∫ u in (0 : ℝ)..a, upperRearrangement μ q u) ∧
      (∫ u in (0 : ℝ)..a, upperRearrangement μ q u) ≤ σ * standardGaussianProfile a ∧
      (∫ u in a..1, upperRearrangement μ q u) ≤ (1 - a) * upperRearrangement μ q a ∧
      -(σ * standardGaussianProfile a) ≤ ∫ u in a..1, upperRearrangement μ q u := by
  have hlo := intervalIntegrable_observable μ hm hb continuous_id le_rfl ha.1.le ha.2.le
  have hhi := intervalIntegrable_observable μ hm hb continuous_id ha.1.le ha.2.le le_rfl
  have hp := integral_upperRearrangement_initial_le_gaussianProfile μ hm hb hσ hset ha
  have hsum := intervalIntegral.integral_add_adjacent_intervals hlo hhi
  change (∫ u in (0 : ℝ)..a, upperRearrangement μ q u) +
    (∫ u in a..1, upperRearrangement μ q u) =
    (∫ u in (0 : ℝ)..1, upperRearrangement μ q u) at hsum
  rw [integral_upperRearrangement_eq_zero μ hm hb hmean] at hsum
  refine ⟨?_, hp, ?_, by linarith⟩
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo ha.1.le intervalIntegrable_const hlo
      (fun u hu => antitoneOn_upperRearrangement μ hb ⟨hu.1, hu.2.trans ha.2⟩ ha hu.2.le)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, id_eq] using h
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo ha.2.le hhi intervalIntegrable_const
      (fun u hu => antitoneOn_upperRearrangement μ hb ha ⟨ha.1.trans hu.1, hu.2⟩ hu.1.le)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, id_eq] using h

end ProbabilityTheory
