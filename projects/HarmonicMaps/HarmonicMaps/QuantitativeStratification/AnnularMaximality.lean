/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularStopping
import HarmonicMaps.QuantitativeStratification.SymmetryTransfer
import HarmonicMaps.QuantitativeStratification.SymmetryScale
import HarmonicMaps.Analysis.Sobolev.ClassicalEnergy
import HarmonicMaps.Topology.MetricSpace.WitnessRadiusEnvelope

/-!
# A genuine smaller good radius contradicts persistent maximality

Uniform tolerances are chosen before the map, center and stopping scale.
Persistent symmetry, higher nonsymmetry and energy would produce a good
radius t/50 at the center itself, contradicting its actual truncated infimum.
No infimum attainment or subsequent covering conclusion is asserted.

Source: Chow--Jiang--Naber, working v48, Chapter9.tex, Step3 of
`p:annular_decomp:existence_annular`, the conditions (f1)--(f3).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem symmetry_tolerance_mono
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {k : ℕ} {a b r : ℝ} {x : E} (h : IsQuantitativelySymmetric hu k a x r)
    (hab : a ≤ b) : IsQuantitativelySymmetric hu k b x r := by
  obtain ⟨hr, hb, P, hP, hs⟩ := h
  exact ⟨hr, hb, P, hP, hs.trans_le hab⟩

private theorem symmetry_restriction
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {k : ℕ} {a s R : ℝ} {x : E} (h : IsQuantitativelySymmetric hu k a x R)
    (hs : 0 < s) (hsR : s ≤ R) :
    IsQuantitativelySymmetric hu k ((R / s) ^ d * a) x s := by
  obtain ⟨hR, hb, P, hP, hscore⟩ := h
  refine ⟨hs, (ball_subset_ball hsR).trans hb, P, hP, ?_⟩
  exact (weakSymmetryEnergy_le_scale_ratio hu P x hs hsR hb).trans_lt
    (mul_lt_mul_of_pos_left hscore (pow_pos (div_pos hR hs) d))

private def maximalityA (d : ℕ) : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d
private def maximalityB (d : ℕ) : ℝ :=
  (d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
    ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
    ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))
private def maximalityDrop (d : ℕ) : ℝ :=
  (8 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (d : ℝ)) *
    ((50 : ℝ) ^ d - 1) * (4 : ℝ) ^ d

private theorem maximalityB_nonneg (hd : 0 < d) : 0 ≤ maximalityB d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  unfold maximalityB
  positivity

private theorem maximalityDrop_nonneg : 0 ≤ maximalityDrop d := by
  have hp : 1 ≤ (50 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  unfold maximalityDrop
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp)) (by positivity)

/-- The transfer theorem's normalized total energy is one sixteenth of the
classical scaled average at8t. Classical monotonicity bounds it uniformly. -/
private theorem normalized_energy_at_eight_mul_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (x : E) (hball : ball x 1 ⊆ Ω)
    {t Λ : ℝ} (ht : 0 < t) (htsmall : t ≤ 1 / 8)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    (2 * t) ^ 2 * (⨍ y in ball x (8 * t), weakEnergyDensity hu y) ≤
      Λ / (16 * volume.real (ball (0 : E) 1)) := by
  have h8 : 0 < 8 * t := by positivity
  have h8one : 8 * t ≤ 1 := by linarith only [htsmall]
  have hh := (h.scaledDirichletEnergy_le_total_energy hΩ x hball h8 h8one).trans henergy
  have hvol : volume.real (ball x (8 * t)) =
      (8 * t) ^ d * volume.real (ball (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume x h8,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg h8.le d)]
  have heq : (2 * t) ^ 2 * (⨍ y in ball x (8 * t), weakEnergyDensity hu y) =
      (16 * volume.real (ball (0 : E) 1))⁻¹ * scaledDirichletEnergy hu x (8 * t) := by
    rw [setAverage_eq, hvol, scaledDirichletEnergy, Real.rpow_sub h8,
      Real.rpow_two, Real.rpow_natCast]
    simp only [smul_eq_mul, mul_inv_rev]
    ring
  rw [heq]
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ (16 * volume.real (ball (0 : E) 1))⁻¹)

private theorem good_at_fiftieth_of_maximality_budgets
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {x : E} (hxD : x ∈ D) (hball : ball x 1 ⊆ Ω)
    {t Λ Λbar δ ε₀ ε₁ η : ℝ} {k : ℕ}
    (ht : 0 < t) (htsmall : t ≤ 1 / 8) (hη : 0 ≤ η)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    (hε : 0 < ε₀) (hε₁ : (maximalityA d + 1) * ε₀ ≤ ε₁)
    (hpositive : (400 : ℝ) ^ d * η ≤ δ)
    (htransfer : maximalityB d * (200 : ℝ) ^ d *
      Real.sqrt (Λ / (16 * volume.real (ball (0 : E) 1))) * Real.sqrt (2 * η) ≤ ε₀)
    (hdrop : maximalityDrop d * η ≤ δ / 2)
    (hf1 : ∀ s, t ≤ s → ball x (4 * s) ⊆ Ω →
      IsQuantitativelySymmetric hu k η x (4 * s))
    (hf2 : ∀ s, t ≤ s → ball x (2 * s) ⊆ Ω →
      ¬ IsQuantitativelySymmetric hu (k + 1) ε₁ x (2 * s))
    (hf3 : Λbar - δ / 2 ≤ regularizedDirichletEnergy hu x t) :
    annularGoodRadius hu D k δ ε₀ Λbar x (t / 50) := by
  have h8one : 8 * t ≤ 1 := by linarith only [htsmall]
  have h8 : ball x (8 * t) ⊆ Ω := (ball_subset_ball h8one).trans hball
  have h4 : ball x (4 * t) ⊆ Ω :=
    (ball_subset_ball (by linarith only [ht] : 4 * t ≤ 8 * t)).trans h8
  have htball : ball x t ⊆ Ω :=
    (ball_subset_ball (by linarith only [ht] : t ≤ 4 * t)).trans h4
  have hs4 := hf1 t le_rfl h4
  have hs8 : IsQuantitativelySymmetric hu k η x (8 * t) := by
    have hh := hf1 (2 * t) (by linarith only [ht])
      (by simpa only [show 4 * (2 * t) = 8 * t by ring] using h8)
    simpa only [show 4 * (2 * t) = 8 * t by ring] using hh
  have hrad : IsQuantitativelySymmetric hu 0 (2 * η) x (8 * t) := by
    obtain ⟨_, _, P, _hP, hs⟩ := hs8
    apply (isQuantitativelySymmetric_zero_iff hu (2 * η) x (8 * t)).mpr
    exact ⟨by positivity, h8,
      (radial_average_le_two_mul_weakSymmetryEnergy hu P x h8).trans_lt
        (mul_lt_mul_of_pos_left hs (by norm_num))⟩
  have hnormalized := normalized_energy_at_eight_mul_le h hΩ x hball ht htsmall henergy
  have hηδ : η ≤ δ := by
    have hp : 1 ≤ (400 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hp hη
    linarith only [hm, hpositive]
  have hA : 0 < maximalityA d := by unfold maximalityA; positivity
  have hεdirect : ε₀ ≤ ε₁ := by
    have hm : 0 ≤ maximalityA d * ε₀ := mul_nonneg hA.le hε.le
    nlinarith only [hm, hε₁]
  refine ⟨hxD, ?_, ?_⟩
  · intro σ hσlower hσball
    have hσ : 0 < σ := by linarith only [ht, hσlower]
    constructor
    · by_cases hσ4 : σ ≤ 4 * t
      · have hres := symmetry_restriction hs4 hσ hσ4
        have hratio : (4 * t) / σ ≤ 400 := by
          apply (div_le_iff₀ hσ).mpr
          linarith only [hσlower]
        have hp := pow_le_pow_left₀ (div_nonneg (by positivity) hσ.le) hratio d
        exact symmetry_tolerance_mono hres
          ((mul_le_mul_of_nonneg_right hp hη).trans hpositive)
      · have hlarge := hf1 (σ / 4) (by linarith only [hσ4])
          (by simpa only [show 4 * (σ / 4) = σ by ring] using hσball)
        apply symmetry_tolerance_mono (a := η) ?_ hηδ
        simpa only [show 4 * (σ / 4) = σ by ring] using hlarge
    · intro hsmall
      by_cases hσlarge : 2 * t ≤ σ
      · have hn := hf2 (σ / 2) (by linarith only [hσlarge])
          (by simpa only [show 2 * (σ / 2) = σ by ring] using hσball)
        apply hn
        have htol := symmetry_tolerance_mono hsmall hεdirect
        simpa only [show 2 * (σ / 2) = σ by ring] using htol
      · let ρ : ℝ := σ / (2 * t)
        have hρ : 0 < ρ := div_pos hσ (by positivity)
        have hρ1 : ρ ≤ 1 := (div_le_one (by positivity : 0 < 2 * t)).mpr
          (le_of_not_ge hσlarge)
        have hρlo : (1 / 200 : ℝ) ≤ ρ := by
          apply (le_div_iff₀ (by positivity : 0 < 2 * t)).mpr
          linarith only [hσlower]
        have hρpow : ρ ^ (-(d : ℝ)) ≤ (200 : ℝ) ^ d := by
          rw [Real.rpow_neg hρ.le, Real.rpow_natCast, ← inv_pow]
          apply pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) ?_ d
          have hrecip := (one_div_le hρ (by positivity : (0 : ℝ) < 200)).mpr hρlo
          simpa only [one_div] using hrecip
        have hbudget : maximalityB d * ρ ^ (-(d : ℝ)) *
            Real.sqrt (Λ / (16 * volume.real (ball (0 : E) 1))) *
              Real.sqrt (2 * η) ≤ ε₀ := by
          apply le_trans ?_ htransfer
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hρpow (maximalityB_nonneg hd))
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        have hnew := h.isQuantitativelySymmetric_of_smaller_scale hd hΩ x
          (R := 2 * t) (r := ρ) (Λ := Λ / (16 * volume.real (ball (0 : E) 1)))
          (δ := 2 * η) (ε := ε₀) (by positivity) hρ hρ1
          (by simpa only [show 4 * (2 * t) = 8 * t by ring] using hnormalized)
          (by simpa only [show 4 * (2 * t) = 8 * t by ring] using hrad)
          (by convert hsmall using 1; dsimp only [ρ]; field_simp)
          hbudget
        have hn := hf2 t le_rfl
          ((ball_subset_ball (by linarith only [ht] : 2 * t ≤ 8 * t)).trans h8)
        exact hn (symmetry_tolerance_mono hnew hε₁)
  · obtain ⟨_, _, P, _hP, hscore4⟩ := hs4
    have hscoret : weakSymmetryEnergy hu P x t ≤ (4 : ℝ) ^ d * η := by
      have hh := weakSymmetryEnergy_le_scale_ratio hu P x ht
        (by linarith only [ht] : t ≤ 4 * t) h4
      have hid : (4 * t) / t = (4 : ℝ) := by field_simp
      rw [hid] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hscore4.le (by positivity))
    have hdropactual := h.regularizedDirichletEnergy_sub_le_symmetry hd hΩ hΩb P x
      (r := t / 50) (q := t) (δ := (4 : ℝ) ^ d * η)
      (by positivity) (by linarith only [ht]) htball hscoret
    have hratio : t / (t / 50) = (50 : ℝ) := by field_simp
    rw [hratio] at hdropactual
    have hdropactual' : regularizedDirichletEnergy hu x t -
        regularizedDirichletEnergy hu x (t / 50) ≤ maximalityDrop d * η := by
      dsimp only [maximalityDrop]
      nlinarith only [hdropactual]
    linarith only [hf3, hdropactual', hdrop]

/-- Positive thresholds for the three independent scalar budgets; denominators
are buffered by1 so the zero-total-energy case is included. -/
private theorem exists_maximality_scalar_tolerance {P D J δ ε : ℝ}
    (hP : 0 < P) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 ≤ η → η ≤ η₀ →
      P * η ≤ δ ∧ J * Real.sqrt (2 * η) ≤ ε ∧ D * η ≤ δ / 2 := by
  let q : ℝ := ε / (2 * (J + 1))
  let η₀ : ℝ := min (δ / (2 * P)) (min (δ / (4 * (D + 1))) (q ^ 2 / 2))
  have hq : 0 < q := by dsimp only [q]; positivity
  refine ⟨η₀, by dsimp only [η₀]; positivity, ?_⟩
  intro η hη hη₀
  have hfirst : η ≤ δ / (2 * P) := hη₀.trans (min_le_left _ _)
  have hsecond : η ≤ δ / (4 * (D + 1)) :=
    hη₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hthird : η ≤ q ^ 2 / 2 :=
    hη₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hPη : P * η ≤ δ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * P)).mp hfirst
    nlinarith only [hh, hδ]
  have hDη : D * η ≤ δ / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (D + 1))).mp hsecond
    nlinarith only [hh, hη, hδ]
  have hsqrt : Real.sqrt (2 * η) ≤ q := by
    have hh : 2 * η ≤ q ^ 2 := by linarith only [hthird]
    simpa only [Real.sqrt_sq hq.le] using Real.sqrt_le_sqrt hh
  have hqbound : J * q ≤ ε := by
    have hidentity : (2 * (J + 1)) * q = ε := by
      dsimp only [q]
      field_simp
    have hq0 : 0 ≤ q := hq.le
    nlinarith only [hidentity, mul_nonneg hJ hq0, hq0]
  exact ⟨hPη, (mul_le_mul_of_nonneg_left hsqrt hJ).trans hqbound, hDη⟩

/-- One tolerance, fixed before the map and stopping center, produces a genuine
smaller good radius from the three persistent maximality hypotheses. -/
private theorem exists_good_radius_tolerance
    (d : ℕ) (hd : 0 < d) {Λ δ ε₀ : ℝ} (hδ : 0 < δ) (hε : 0 < ε₀) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (n : ℕ)
      (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
      IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
      (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ →
      ∀ (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
        x ∈ D → ball x 1 ⊆ Ω → ∀ (t η ε₁ Λbar : ℝ) (k : ℕ),
        0 < t → t ≤ 1 / 8 → 0 ≤ η → η ≤ η₀ →
        (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε₀ ≤ ε₁) →
        (∀ s, t ≤ s → ball x (4 * s) ⊆ Ω →
          IsQuantitativelySymmetric hu k η x (4 * s)) →
        (∀ s, t ≤ s → ball x (2 * s) ⊆ Ω →
          ¬ IsQuantitativelySymmetric hu (k + 1) ε₁ x (2 * s)) →
        Λbar - δ / 2 ≤ regularizedDirichletEnergy hu x t →
        annularGoodRadius hu D k δ ε₀ Λbar x (t / 50) := by
  let J : ℝ := maximalityB d * (200 : ℝ) ^ d *
    Real.sqrt (Λ / (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
  have hJ : 0 ≤ J := mul_nonneg
    (mul_nonneg (maximalityB_nonneg hd) (by positivity)) (Real.sqrt_nonneg _)
  obtain ⟨η₀, hη₀, hbudget⟩ := exists_maximality_scalar_tolerance
    (P := (400 : ℝ) ^ d) (D := maximalityDrop d) (J := J)
    (by positivity) maximalityDrop_nonneg hJ hδ hε
  refine ⟨η₀, hη₀, ?_⟩
  intro n Ω u hu h hΩ hΩb henergy D x hxD hball t η ε₁ Λbar k ht htsmall hη hηmax hε₁
    hf1 hf2 hf3
  obtain ⟨hpositive, htransfer, hdrop⟩ := hbudget η hη hηmax
  exact good_at_fiftieth_of_maximality_budgets h hd hΩ hΩb hxD hball ht htsmall hη
    henergy hε hε₁ hpositive htransfer hdrop hf1 hf2 hf3

/-- A genuine smaller radius at the center contradicts the actual stopping
infimum, without any attainment argument. -/
private theorem stopping_cutoff_le_of_good_at_center
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (D : Set E) (k : ℕ) (δ ε Λbar : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : E)
    {q : ℝ} (hq : 0 < q) (hqτ : q ≤ τ)
    (hgood : annularGoodRadius hu D k δ ε Λbar x q) :
    annularStoppingRadius hu D k δ ε Λbar τ x ≤ q := by
  unfold annularStoppingRadius truncatedWitnessRadius
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro r hr
    rcases hr with rfl | hr
    · exact hτ
    · exact hr.1.le
  · apply mem_insert_of_mem
    refine ⟨hq, hqτ, x, ?_, hgood⟩
    simpa using (by positivity : (0 : ℝ) < (1 / 2) * q)

/-- A uniform positive tolerance makes the three persistent maximality
conditions incompatible at every positive actual stopping center. All source-
admissible scales are retained, including scales beyond the stopping cap. -/
theorem exists_annular_maximality_tolerance
    (d : ℕ) (hd : 0 < d) {Λ δ ε₀ : ℝ} (hδ : 0 < δ) (hε : 0 < ε₀) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (n : ℕ)
      (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
      IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
      (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ →
      ∀ (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
        x ∈ D → ball x 1 ⊆ Ω → ∀ (τ η ε₁ Λbar : ℝ) (k : ℕ),
        0 ≤ τ → τ ≤ 1 / 8 → 0 ≤ η → η ≤ η₀ →
        (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε₀ ≤ ε₁) →
        let t := annularStoppingRadius hu D k δ ε₀ Λbar τ x
        0 < t → ¬ (
          (∀ s, t ≤ s → ball x (4 * s) ⊆ Ω →
            IsQuantitativelySymmetric hu k η x (4 * s)) ∧
          (∀ s, t ≤ s → ball x (2 * s) ⊆ Ω →
            ¬ IsQuantitativelySymmetric hu (k + 1) ε₁ x (2 * s)) ∧
          Λbar - δ / 2 ≤ regularizedDirichletEnergy hu x t) := by
  obtain ⟨η₀, hη₀, hgood⟩ := exists_good_radius_tolerance d hd (Λ := Λ) hδ hε
  refine ⟨η₀, hη₀, ?_⟩
  intro n Ω u hu h hΩ hΩb henergy D x hxD hball τ η ε₁ Λbar k hτ hτ8 hη hηmax hε₁
  dsimp only
  intro ht hf
  let t := annularStoppingRadius hu D k δ ε₀ Λbar τ x
  have htτ : t ≤ τ :=
    (truncatedWitnessRadius_mem_Icc (1 / 2) hτ
      (annularGoodRadius hu D k δ ε₀ Λbar) x).2
  have hg := hgood n Ω u hu h hΩ hΩb henergy D x hxD hball t η ε₁ Λbar k
    ht (htτ.trans hτ8) hη hηmax hε₁ hf.1 hf.2.1 hf.2.2
  have hc := stopping_cutoff_le_of_good_at_center hu D k δ ε₀ Λbar hτ x
    (q := t / 50) (by positivity) (by linarith only [htτ, ht]) hg
  change t ≤ t / 50 at hc
  linarith only [hc, ht]

end DeGiorgi
