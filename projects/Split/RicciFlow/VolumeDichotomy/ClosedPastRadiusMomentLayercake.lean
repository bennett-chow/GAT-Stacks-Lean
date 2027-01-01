import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Capped inverse-radius moments for the closed past adapter

Adapted without a changed mathematical contract from
Bamler3 commit c45537a289bd817ca17663dadc0472f79d510cb5,
`RicciFlow/Analysis/Integration/Measure/InverseRadiusMoment.lean`, source SHA-256
`1c3ee4c13e67b149db7498118bbdddfddc91b1ea26390fae8c446a745ef8adde`.
The standalone name avoids claiming this unpinned source is already an imported dependency.

This file derives a fixed-measure capped inverse moment estimate from positive-radius
sublevel decay. It keeps zero-radius points outside the integration domain and permits
infinite radius values before capping.
-/

open Set
open scoped ENNReal

namespace MeasureTheory

private lemma lintegral_ofReal_rpow_Ioc_zero {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ q)) =
      ENNReal.ofReal (b ^ (q + 1) / (q + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl hq)]
    simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]
  · change IntegrableOn (fun t : ℝ => t ^ q) (Ioc 0 b)
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hb).2 hq
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le q

private lemma lintegral_ofReal_rpow_Ioi {q b : ℝ} (hq : q < -1) (hb : 0 < b) :
    (∫⁻ t in Ioi b, ENNReal.ofReal (t ^ q)) =
      ENNReal.ofReal (-b ^ (q + 1) / (q + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt hq hb)]
  · rw [integral_Ioi_rpow_of_lt hq hb]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hb.trans ht).le q

private lemma lintegral_inverse_power_low {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) =
      ENNReal.ofReal (b ^ p / p) := by
  convert lintegral_ofReal_rpow_Ioc_zero (q := p - 1) (b := b) (by linarith) hb using 1
  ring_nf

private lemma lintegral_inverse_power_high {a p b : ℝ} (hpa : p < a) (hb : 0 < b) :
    (∫⁻ t in Ioi b, ENNReal.ofReal (t ^ (p - a - 1))) =
      ENNReal.ofReal (b ^ (p - a) / (a - p)) := by
  rw [lintegral_ofReal_rpow_Ioi (q := p - a - 1) (b := b) (by linarith) hb]
  congr 1
  rw [show p - a - 1 + 1 = -(a - p) by ring,
    show p - a = -(a - p) by ring]
  simp only [div_neg, neg_div, neg_neg]

/-- A capped inverse moment bound obtained from a positive-radius sublevel estimate.

The restriction to `0 < R` is essential: the hypotheses do not control a positive-measure
zero-radius set. The value `R = ∞` is allowed and contributes the capped value. -/
theorem closedPast_lintegral_capped_inverse_rpow_le_of_sublevel_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U : Set X) (R : X → ℝ≥0∞)
    {a p C M r₀ : ℝ}
    (hr₀ : 0 < r₀) (hp : 0 < p) (hpa : p < a)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hU : MeasurableSet U)
    (hR : AEMeasurable R (μ.restrict U))
    (hmass : μ (U ∩ {x | 0 < R x}) ≤ ENNReal.ofReal M)
    (hsublevel : ∀ s : ℝ, s ∈ Ioc (0 : ℝ) r₀ →
      μ (U ∩ {x | 0 < R x ∧ R x ≤ ENNReal.ofReal s}) ≤
        ENNReal.ofReal (C * s ^ a)) :
    (∫⁻ x in U ∩ {x | 0 < R x},
      (min (R x) (ENNReal.ofReal r₀)) ^ (-p) ∂μ) ≤
      ENNReal.ofReal
        (M * r₀ ^ (-p) + (p * C / (a - p)) * r₀ ^ (a - p)) := by
  let P : Set X := {x | 0 < R x}
  let A : Set X := U ∩ P
  let ν : Measure X := μ.restrict A
  let ρ : X → ℝ≥0∞ := fun x => min (R x) (ENNReal.ofReal r₀)
  let f : X → ℝ := fun x => (ρ x).toReal⁻¹
  let b : ℝ := r₀⁻¹
  have hb : 0 < b := inv_pos.mpr hr₀
  have hP : NullMeasurableSet P (μ.restrict U) := by
    exact nullMeasurableSet_lt aemeasurable_const hR
  have hA_restrict : NullMeasurableSet A (μ.restrict U) := by
    exact hU.nullMeasurableSet.inter hP
  have hA : NullMeasurableSet A μ := by
    exact (nullMeasurableSet_restrict_of_subset (μ := μ) (s := U)
      (t := A) inter_subset_left).1 hA_restrict
  have hν : ν = (μ.restrict U).restrict P := by
    simp only [ν, A, Measure.restrict_restrict₀ hP]
    rw [inter_comm]
  have hRν : AEMeasurable R ν := by
    rw [hν]
    exact hR.restrict
  have hρ : AEMeasurable ρ ν := hRν.min aemeasurable_const
  have hf : AEMeasurable f ν := hρ.ennreal_toReal.inv
  have hf_nonneg : 0 ≤ f := fun _ => inv_nonneg.mpr ENNReal.toReal_nonneg
  have hmem : ∀ᵐ x ∂ν, x ∈ A := ae_restrict_mem₀ hA
  have hρ_pos : ∀ᵐ x ∂ν, 0 < ρ x := by
    filter_upwards [hmem] with x hx
    exact lt_min hx.2 (ENNReal.ofReal_pos.2 hr₀)
  have hρ_ne_top (x : X) : ρ x ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.ofReal_lt_top)
  have hρ_real_pos : ∀ᵐ x ∂ν, 0 < (ρ x).toReal := by
    filter_upwards [hρ_pos] with x hx
    exact ENNReal.toReal_pos hx.ne' (hρ_ne_top x)
  have htail_null (t : ℝ) : NullMeasurableSet {x | t ≤ f x} ν :=
    nullMeasurableSet_le aemeasurable_const hf
  have htail_low (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) b) :
      ν {x | t ≤ f x} ≤ ENNReal.ofReal M := by
    rw [Measure.restrict_apply₀ (htail_null t)]
    have hset : {x | t ≤ f x} ∩ A = A := by
      apply Set.Subset.antisymm inter_subset_right
      intro x hx
      refine ⟨?_, hx⟩
      have hρ_le : (ρ x).toReal ≤ r₀ := by
        calc
          (ρ x).toReal ≤ (ENNReal.ofReal r₀).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
          _ = r₀ := ENNReal.toReal_ofReal hr₀.le
      exact ht.2.trans ((inv_le_inv₀ hr₀
        (ENNReal.toReal_pos (lt_min hx.2 (ENNReal.ofReal_pos.2 hr₀)).ne'
          (hρ_ne_top x))).2 hρ_le)
    rw [hset]
    simpa only [A, P] using hmass
  have htail_high (t : ℝ) (ht : t ∈ Ioi b) :
      ν {x | t ≤ f x} ≤ ENNReal.ofReal (C * t ^ (-a)) := by
    have ht_pos : 0 < t := hb.trans ht
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have ht_inv_lt : t⁻¹ < r₀ := by
      have := (inv_lt_inv₀ ht_pos hb).2 ht
      simpa only [b, inv_inv] using this
    rw [Measure.restrict_apply₀ (htail_null t)]
    have hset : {x | t ≤ f x} ∩ A =
        U ∩ {x | 0 < R x ∧ R x ≤ ENNReal.ofReal t⁻¹} := by
      ext x
      constructor
      · rintro ⟨hxf, hxU, hxR⟩
        refine ⟨hxU, hxR, ?_⟩
        have hρx_pos : 0 < (ρ x).toReal :=
          ENNReal.toReal_pos (lt_min hxR (ENNReal.ofReal_pos.2 hr₀)).ne' (hρ_ne_top x)
        have hρx_real_le : (ρ x).toReal ≤ t⁻¹ :=
          (le_inv_comm₀ ht_pos hρx_pos).1 hxf
        have hρx_le : ρ x ≤ ENNReal.ofReal t⁻¹ :=
          (ENNReal.le_ofReal_iff_toReal_le (hρ_ne_top x) ht_inv_pos.le).2 hρx_real_le
        rcases min_le_iff.mp hρx_le with h | h
        · exact h
        · exact False.elim (not_le_of_gt
            ((ENNReal.ofReal_lt_ofReal_iff hr₀).2 ht_inv_lt) h)
      · rintro ⟨hxU, hxR, hRle⟩
        refine ⟨?_, hxU, hxR⟩
        have hρx_pos : 0 < (ρ x).toReal :=
          ENNReal.toReal_pos (lt_min hxR (ENNReal.ofReal_pos.2 hr₀)).ne' (hρ_ne_top x)
        apply (le_inv_comm₀ ht_pos hρx_pos).2
        apply (ENNReal.le_ofReal_iff_toReal_le (hρ_ne_top x) ht_inv_pos.le).1
        exact (min_le_left _ _).trans hRle
    rw [hset]
    convert hsublevel t⁻¹ ⟨ht_inv_pos, ht_inv_lt.le⟩ using 1
    rw [Real.rpow_neg_eq_inv_rpow]
  have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul ν
    (ae_of_all ν hf_nonneg) hf hp
  have hsplit :
      (∫⁻ t in Ioi (0 : ℝ), ν {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1))) ≤
        ENNReal.ofReal M * (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal C * (∫⁻ t in Ioi b, ENNReal.ofReal (t ^ (p - a - 1))) := by
    rw [show Ioi (0 : ℝ) = Ioc (0 : ℝ) b ∪ Ioi b from
      (Ioc_union_Ioi_eq_Ioi hb.le).symm,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    apply add_le_add
    · calc
        (∫⁻ t in Ioc (0 : ℝ) b,
            ν {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1))) ≤
            ∫⁻ t in Ioc (0 : ℝ) b,
              ENNReal.ofReal M * ENNReal.ofReal (t ^ (p - 1)) := by
                apply setLIntegral_mono' measurableSet_Ioc
                intro t ht
                simpa only [mul_comm] using
                  mul_le_mul_right (htail_low t ht) (ENNReal.ofReal (t ^ (p - 1)))
        _ = ENNReal.ofReal M *
            (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) := by
              rw [lintegral_const_mul]
              fun_prop
    · calc
        (∫⁻ t in Ioi b,
            ν {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1))) ≤
            ∫⁻ t in Ioi b,
              ENNReal.ofReal (C * t ^ (-a)) * ENNReal.ofReal (t ^ (p - 1)) := by
                apply setLIntegral_mono' measurableSet_Ioi
                intro t ht
                simpa only [mul_comm] using
                  mul_le_mul_right (htail_high t ht) (ENNReal.ofReal (t ^ (p - 1)))
        _ = ∫⁻ t in Ioi b,
              ENNReal.ofReal C * ENNReal.ofReal (t ^ (p - a - 1)) := by
                apply setLIntegral_congr_fun measurableSet_Ioi
                intro t ht
                have ht0 : 0 < t := hb.trans ht
                change ENNReal.ofReal (C * t ^ (-a)) * ENNReal.ofReal (t ^ (p - 1)) =
                  ENNReal.ofReal C * ENNReal.ofReal (t ^ (p - a - 1))
                rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg ht0.le (-a))),
                  ← ENNReal.ofReal_mul hC]
                congr 1
                rw [mul_assoc, ← Real.rpow_add ht0]
                ring_nf
        _ = ENNReal.ofReal C *
            (∫⁻ t in Ioi b, ENNReal.ofReal (t ^ (p - a - 1))) := by
              rw [lintegral_const_mul]
              fun_prop
  have hclosed :
      ENNReal.ofReal p *
          (ENNReal.ofReal M * ENNReal.ofReal (b ^ p / p) +
            ENNReal.ofReal C * ENNReal.ofReal (b ^ (p - a) / (a - p))) =
        ENNReal.ofReal
          (M * r₀ ^ (-p) + (p * C / (a - p)) * r₀ ^ (a - p)) := by
    have hden : 0 < a - p := sub_pos.mpr hpa
    have hlow_nonneg : 0 ≤ b ^ p / p := div_nonneg (Real.rpow_nonneg hb.le p) hp.le
    have hhigh_nonneg : 0 ≤ b ^ (p - a) / (a - p) :=
      div_nonneg (Real.rpow_nonneg hb.le (p - a)) hden.le
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_add (mul_nonneg hM hlow_nonneg) (mul_nonneg hC hhigh_nonneg),
      ← ENNReal.ofReal_mul hp.le]
    congr 1
    have hbp : b ^ p = r₀ ^ (-p) := by
      rw [Real.rpow_neg_eq_inv_rpow]
    have hbpa : b ^ (p - a) = r₀ ^ (a - p) := by
      rw [show p - a = -(a - p) by ring, Real.rpow_neg_eq_inv_rpow]
      simp only [b, inv_inv]
    rw [hbp, hbpa]
    field_simp
  change (∫⁻ x, ρ x ^ (-p) ∂ν) ≤ _
  calc
    (∫⁻ x, ρ x ^ (-p) ∂ν) = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hρ_real_pos] with x hx
      rw [show f x ^ p = (ρ x).toReal ^ (-p) by
        exact (Real.rpow_neg_eq_inv_rpow _ _).symm,
        ← ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_toReal (hρ_ne_top x)]
    _ = ENNReal.ofReal p *
        (∫⁻ t in Ioi (0 : ℝ),
          ν {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1))) := hlayer
    _ ≤ ENNReal.ofReal p *
        (ENNReal.ofReal M * (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) +
          ENNReal.ofReal C * (∫⁻ t in Ioi b,
            ENNReal.ofReal (t ^ (p - a - 1)))) := by
              exact mul_le_mul_right hsplit (ENNReal.ofReal p)
    _ = ENNReal.ofReal p *
        (ENNReal.ofReal M * ENNReal.ofReal (b ^ p / p) +
          ENNReal.ofReal C * ENNReal.ofReal (b ^ (p - a) / (a - p))) := by
            rw [lintegral_inverse_power_low hp hb,
              lintegral_inverse_power_high hpa hb]
    _ = _ := hclosed

end MeasureTheory
