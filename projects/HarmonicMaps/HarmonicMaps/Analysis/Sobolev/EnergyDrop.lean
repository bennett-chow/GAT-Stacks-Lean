/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import HarmonicMaps.MeasureTheory.BallIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Regularized energy drops control weak radial energy

Continuity of ball integrals and the exact regularized derivative give an integrated
identity. Monotonicity of the inner nonnegative ball integral then gives a quantitative
bound on the radial energy throughout the inner ball. The dyadic constant `3/d` is
stated with its necessary dimension range `2 ≤ d`; the exact general bound needs `0 < d`.
Bounding the same integral by the outer radial energy also compares adjacent
energy drops, including fixed-factor reductions of stopping radii.

Source: Chow--Jiang--Naber, `Chapter4.tex`,
`e:regularized_energy:monotonicity:integrated`, snapshot `received-2026-10-23`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem continuousOn_integral_radial_weakEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩb : Bornology.IsBounded Ω) (a : E) {R : ℝ}
    (hball : Metric.ball a R ⊆ Ω) :
    ContinuousOn (fun r : ℝ => ∫ x in Metric.ball a r,
      ‖weakDifferential hu x (x - a)‖ ^ 2) (Ioc 0 R) := by
  have hf := (memLp_weakDifferential_apply_sub hu hΩb a).norm.integrable_sq
  have hc : ContinuousOn (fun r : ℝ => ∫ x in Metric.ball a r,
      ‖weakDifferential hu x (x - a)‖ ^ 2 ∂volume.restrict Ω) (Ioc 0 R) := by
    intro r hr
    apply (hf.continuousAt_integral_ball a ?_).continuousWithinAt
    rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet]
    exact measure_mono_null inter_subset_left
      (Measure.addHaar_sphere_of_ne_zero volume a hr.1.ne')
  apply hc.congr
  intro r hr
  dsimp only
  rw [Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr ((Metric.ball_subset_ball hr.2).trans hball)]

private theorem continuousOn_regularizedDerivative
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩb : Bornology.IsBounded Ω) (a : E) {R : ℝ}
    (hball : Metric.ball a R ⊆ Ω) :
    ContinuousOn (fun r : ℝ => 4 * r ^ (2 - (d : ℝ)) / r ^ 3 *
      ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) (Ioc 0 R) := by
  apply ContinuousOn.mul _ (continuousOn_integral_radial_weakEnergy hu hΩb a hball)
  apply ContinuousOn.div _ (continuousOn_id.pow 3) (fun r hr => pow_ne_zero _ hr.1.ne')
  exact continuousOn_const.mul (continuousOn_id.rpow_const (fun r hr => Or.inl hr.1.ne'))

/-- The exact energy drop is the integral of the nonnegative radial-energy density. -/
theorem IsDomainStationary.regularizedDirichletEnergy_sub_eq_integral
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hball : Metric.ball a r ⊆ Ω) :
    regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s =
      ∫ t in s..r, 4 * t ^ (2 - (d : ℝ)) / t ^ 3 *
        ∫ x in Metric.ball a t, ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  have hsub : Icc s r ⊆ Ioc 0 r := fun t ht => ⟨hs.trans_le ht.1, ht.2⟩
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have ht' := hsub (by simpa only [uIcc_of_le hsr] using ht)
    exact h.hasDerivAt_regularizedDirichletEnergy hΩ hΩb a ht'.1
      ((Metric.ball_subset_ball ht'.2).trans hball)
  · exact ContinuousOn.intervalIntegrable_of_Icc hsr
      ((continuousOn_regularizedDerivative hu hΩb a hball).mono hsub)



private theorem regularizedCoefficient_eq_rpow {t : ℝ} (ht : 0 < t) :
    4 * t ^ (2 - (d : ℝ)) / t ^ 3 = 4 * t ^ (-(d : ℝ) - 1) := by
  rw [mul_div_assoc, ← Real.rpow_natCast t 3, ← Real.rpow_sub ht]
  congr 1
  congr 1
  ring

private theorem integral_regularizedCoefficient {s r : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hsr : s ≤ r) :
    (∫ t in s..r, 4 * t ^ (2 - (d : ℝ)) / t ^ 3) =
      4 / (d : ℝ) * (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ))) := by
  have he : (∫ t in s..r, 4 * t ^ (2 - (d : ℝ)) / t ^ 3) =
      ∫ t in s..r, 4 * t ^ (-(d : ℝ) - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact regularizedCoefficient_eq_rpow (hs.trans_le
      ((show t ∈ Icc s r by simpa only [uIcc_of_le hsr] using ht).1))
  rw [he, intervalIntegral.integral_const_mul, integral_rpow]
  · rw [show -(d : ℝ) - 1 + 1 = -(d : ℝ) by ring]
    ring
  · right
    constructor
    · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      linarith
    · rw [uIcc_of_le hsr]
      exact fun ht => (not_le_of_gt hs) ht.1

/-- A quantitative radial-energy bound on the whole inner ball from the energy drop. -/
theorem IsDomainStationary.radial_energy_le_regularizedDirichletEnergy_sub
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hball : Metric.ball a r ⊆ Ω) :
    (4 / (d : ℝ) * (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ)))) *
        (∫ x in Metric.ball a s, ‖weakDifferential hu x (x - a)‖ ^ 2) ≤
      regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s := by
  rw [h.regularizedDirichletEnergy_sub_eq_integral hΩ hΩb a hs hsr hball]
  rw [← integral_regularizedCoefficient hd hs hsr, ← intervalIntegral.integral_mul_const]
  have hsub : Icc s r ⊆ Ioc 0 r := fun t ht => ⟨hs.trans_le ht.1, ht.2⟩
  have hc : ContinuousOn (fun t : ℝ => 4 * t ^ (2 - (d : ℝ)) / t ^ 3) (Icc s r) := by
    apply ContinuousOn.div _ (continuousOn_id.pow 3)
      (fun t ht => pow_ne_zero _ (hs.trans_le ht.1).ne')
    exact continuousOn_const.mul (continuousOn_id.rpow_const
      (fun t ht => Or.inl (hs.trans_le ht.1).ne'))
  apply intervalIntegral.integral_mono_on hsr
    (ContinuousOn.intervalIntegrable_of_Icc hsr (hc.mul continuousOn_const))
    (ContinuousOn.intervalIntegrable_of_Icc hsr
      ((continuousOn_regularizedDerivative hu hΩb a hball).mono hsub))
  intro t ht
  have htpos : 0 < t := hs.trans_le ht.1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : IntegrableOn (fun x => ‖weakDifferential hu x (x - a)‖ ^ 2) Ω :=
    (memLp_weakDifferential_apply_sub hu hΩb a).norm.integrable_sq
  apply setIntegral_mono_set
    (hi.mono_set ((Metric.ball_subset_ball ht.2).trans hball))
    (Eventually.of_forall fun x => sq_nonneg _)
  exact Eventually.of_forall fun x hx => Metric.ball_subset_ball ht.1 hx



/-- The book's dyadic energy-drop estimate, with the dimension required by the constant `3/d`. -/
theorem IsDomainStationary.radial_energy_le_regularizedDirichletEnergy_doubling_sub
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a (2 * r) ⊆ Ω) :
    (3 / (d : ℝ) * r ^ (-(d : ℝ))) *
        (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) ≤
      regularizedDirichletEnergy hu a (2 * r) - regularizedDirichletEnergy hu a r := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : (2 : ℝ) ^ (-(d : ℝ)) ≤ 1 / 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(d : ℝ) ≤ -(2 : ℝ) by linarith)
    norm_num at hh ⊢
    exact hh
  have hc : 3 / (d : ℝ) * r ^ (-(d : ℝ)) ≤
      4 / (d : ℝ) * (r ^ (-(d : ℝ)) - (2 * r) ^ (-(d : ℝ))) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    have hnum : (3 : ℝ) ≤ 4 * (1 - (2 : ℝ) ^ (-(d : ℝ))) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hdpos.le
    have hm := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hr.le (-(d : ℝ)))
    convert hm using 1
    ring
  exact (mul_le_mul_of_nonneg_right hc (integral_nonneg fun x => sq_nonneg _)).trans
    (h.radial_energy_le_regularizedDirichletEnergy_sub (by omega) hΩ hΩb a hr
      (by linarith) hball)

/-- The regularized drop is bounded by the whole radial energy on its outer ball. -/
theorem IsDomainStationary.regularizedDirichletEnergy_sub_le_radial_energy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hball : Metric.ball a r ⊆ Ω) :
    regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s ≤
      (4 / (d : ℝ) * (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ)))) *
        (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
  rw [h.regularizedDirichletEnergy_sub_eq_integral hΩ hΩb a hs hsr hball]
  rw [← integral_regularizedCoefficient hd hs hsr, ← intervalIntegral.integral_mul_const]
  have hsub : Icc s r ⊆ Ioc 0 r := fun t ht => ⟨hs.trans_le ht.1, ht.2⟩
  have hc : ContinuousOn (fun t : ℝ => 4 * t ^ (2 - (d : ℝ)) / t ^ 3) (Icc s r) := by
    apply ContinuousOn.div _ (continuousOn_id.pow 3)
      (fun t ht => pow_ne_zero _ (hs.trans_le ht.1).ne')
    exact continuousOn_const.mul (continuousOn_id.rpow_const
      (fun t ht => Or.inl (hs.trans_le ht.1).ne'))
  apply intervalIntegral.integral_mono_on hsr
    (ContinuousOn.intervalIntegrable_of_Icc hsr
      ((continuousOn_regularizedDerivative hu hΩb a hball).mono hsub))
    (ContinuousOn.intervalIntegrable_of_Icc hsr (hc.mul continuousOn_const))
  intro t ht
  have htpos : 0 < t := hs.trans_le ht.1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : IntegrableOn (fun x => ‖weakDifferential hu x (x - a)‖ ^ 2) Ω :=
    (memLp_weakDifferential_apply_sub hu hΩb a).norm.integrable_sq
  apply setIntegral_mono_set (hi.mono_set hball)
    (Eventually.of_forall fun x => sq_nonneg _)
  exact Eventually.of_forall fun x hx => Metric.ball_subset_ball ht.2 hx

/-- Adjacent concentric regularized drops satisfy a comparison with exact scale powers.
The cross-product form includes either degenerate interval. -/
theorem IsDomainStationary.regularizedDirichletEnergy_inner_drop_mul_le_outer_drop
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r R : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hrR : r ≤ R)
    (hball : Metric.ball a R ⊆ Ω) :
    (r ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) *
        (regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s) ≤
      (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ))) *
        (regularizedDirichletEnergy hu a R - regularizedDirichletEnergy hu a r) := by
  have hr : 0 < r := hs.trans_le hsr
  have hA : 0 ≤ s ^ (-(d : ℝ)) - r ^ (-(d : ℝ)) := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hs hsr (neg_nonpos.mpr (Nat.cast_nonneg d)))
  have hB : 0 ≤ r ^ (-(d : ℝ)) - R ^ (-(d : ℝ)) := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hr hrR (neg_nonpos.mpr (Nat.cast_nonneg d)))
  have hupp := h.regularizedDirichletEnergy_sub_le_radial_energy hd hΩ hΩb a hs hsr
    ((Metric.ball_subset_ball hrR).trans hball)
  have hlow := h.radial_energy_le_regularizedDirichletEnergy_sub hd hΩ hΩb a hr hrR hball
  calc
    _ ≤ (r ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) *
        ((4 / (d : ℝ) * (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ)))) *
          (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hupp hB
    _ = (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ))) *
        ((4 / (d : ℝ) * (r ^ (-(d : ℝ)) - R ^ (-(d : ℝ)))) *
          (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hA

/-- An outer regularized drop controls an inner drop with an explicit positive-denominator
scale ratio. This applies, in particular, to fixed-factor reductions of stopping radii. -/
theorem IsDomainStationary.regularizedDirichletEnergy_inner_drop_le_outer_drop
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r R : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hrR : r < R)
    (hball : Metric.ball a R ⊆ Ω) :
    regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s ≤
      (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ))) /
        (r ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) *
        (regularizedDirichletEnergy hu a R - regularizedDirichletEnergy hu a r) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < r ^ (-(d : ℝ)) - R ^ (-(d : ℝ)) := sub_pos.mpr
    (Real.rpow_lt_rpow_of_neg (hs.trans_le hsr) hrR (neg_neg_of_pos hd'))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  simpa only [mul_comm] using
    h.regularizedDirichletEnergy_inner_drop_mul_le_outer_drop hd hΩ hΩb a hs hsr hrR.le hball


/-- A genuine high-energy anchor controls every smaller positive concentric
radius with the exact adjacent-drop ratio. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_of_anchor
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r R M ξ : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hrR : r < R)
    (hball : Metric.ball a R ⊆ Ω)
    (hupper : regularizedDirichletEnergy hu a R ≤ M)
    (hanchor : M - ξ ≤ regularizedDirichletEnergy hu a r) :
    M - (s ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) /
        (r ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) * ξ ≤
      regularizedDirichletEnergy hu a s := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < r ^ (-(d : ℝ)) - R ^ (-(d : ℝ)) := sub_pos.mpr
    (Real.rpow_lt_rpow_of_neg (hs.trans_le hsr) hrR (neg_neg_of_pos hd'))
  have hnum : 0 ≤ s ^ (-(d : ℝ)) - r ^ (-(d : ℝ)) := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hs hsr (neg_nonpos.mpr (Nat.cast_nonneg d)))
  have hdrop := h.regularizedDirichletEnergy_inner_drop_le_outer_drop
    hd hΩ hΩb a hs hsr hrR hball
  have hout : regularizedDirichletEnergy hu a R -
      regularizedDirichletEnergy hu a r ≤ ξ := by linarith only [hupper, hanchor]
  have hb := hdrop.trans (mul_le_mul_of_nonneg_left hout (div_nonneg hnum hden.le))
  have hk : (s ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) /
      (r ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) =
      1 + (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ))) /
        (r ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) := by
    field_simp [hden.ne']
    ring
  rw [hk]
  nlinarith only [hb, hanchor]

/-- A high anchor below q controls the full radial energy on B_q, using the
actual outer regularized energy and a strictly positive scale denominator. -/
theorem IsDomainStationary.radial_energy_le_of_anchor
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r q R M ξ : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqR : q < R)
    (hball : Metric.ball a R ⊆ Ω)
    (hupper : regularizedDirichletEnergy hu a R ≤ M)
    (hanchor : M - ξ ≤ regularizedDirichletEnergy hu a r) :
    (∫ y in Metric.ball a q, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      ((d : ℝ) / 4) / (q ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) * ξ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : 0 < q := hr.trans_le hrq
  have hden : 0 < q ^ (-(d : ℝ)) - R ^ (-(d : ℝ)) := sub_pos.mpr
    (Real.rpow_lt_rpow_of_neg hq hqR (neg_neg_of_pos hd'))
  have hmono := h.monotoneOn_regularizedDirichletEnergy hΩ hΩb a hball
    ⟨hr, hrq.trans hqR.le⟩ ⟨hq, hqR.le⟩ hrq
  have hb := h.radial_energy_le_regularizedDirichletEnergy_sub
    hd hΩ hΩb a hq hqR.le hball
  have hh : (4 / (d : ℝ) * (q ^ (-(d : ℝ)) - R ^ (-(d : ℝ)))) *
      (∫ y in Metric.ball a q, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ ξ := by
    linarith only [hb, hmono, hupper, hanchor]
  have hcoef : 0 < 4 / (d : ℝ) * (q ^ (-(d : ℝ)) - R ^ (-(d : ℝ))) :=
    mul_pos (div_pos (by norm_num) hd') hden
  apply ((le_div_iff₀ hcoef).mpr (by simpa only [mul_comm] using hh)).trans_eq
  field_simp [hd'.ne', hden.ne']


end DeGiorgi
end

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The squared radial residual on the fixed ball `B₂(0)` is controlled by
the regularized drop at each comparison point in `B₁(0)`. The source margin
`B₅(0) ⊆ Ω` contains every required ball `B₄(x)`. This coefficient form is
also used under integration against an independent spatial measure. -/
theorem IsDomainStationary.radial_residual_le_regularizedDirichletEnergy_sub
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 5 ⊆ Ω) {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    (4 / (d : ℝ) * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ)))) *
      (∫ y in Metric.ball (0 : E) 2, ‖weakDifferential hu y (x - y)‖ ^ 2) ≤
      regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1 := by
  have hxn : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have h23 : Metric.ball (0 : E) 2 ⊆ Metric.ball x 3 :=
    Metric.ball_subset_ball' (by simpa only [dist_zero_left] using
      (show (2 : ℝ) + ‖x‖ ≤ 3 by linarith))
  have h4 : Metric.ball x 4 ⊆ Ω := (Metric.ball_subset_ball'
    (show (4 : ℝ) + dist x 0 ≤ 5 by rw [dist_zero_right]; linarith)).trans hball
  have h3 : Metric.ball x 3 ⊆ Ω := (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4)).trans h4
  have hc : 0 ≤ 4 / (d : ℝ) * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num)
      (neg_nonpos.mpr (Nat.cast_nonneg d)))
  have hi : IntegrableOn (fun y => ‖weakDifferential hu y (y - x)‖ ^ 2) Ω :=
    (memLp_weakDifferential_apply_sub hu hΩb x).norm.integrable_sq
  have hle : (∫ y in Metric.ball (0 : E) 2, ‖weakDifferential hu y (x - y)‖ ^ 2) ≤
      ∫ y in Metric.ball x 3, ‖weakDifferential hu y (y - x)‖ ^ 2 := by
    have heq (y : E) : ‖weakDifferential hu y (x - y)‖ ^ 2 =
        ‖weakDifferential hu y (y - x)‖ ^ 2 := by rw [← neg_sub y x, map_neg, norm_neg]
    simp_rw [heq]
    exact setIntegral_mono_set (hi.mono_set h3) (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall fun y hy => h23 hy)
  have hdrop := h.radial_energy_le_regularizedDirichletEnergy_sub hd hΩ hΩb x
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4) h4
  have h13 := h.monotoneOn_regularizedDirichletEnergy hΩ hΩb x h4
    (by norm_num : (1 : ℝ) ∈ Ioc 0 4) (by norm_num : (3 : ℝ) ∈ Ioc 0 4) (by norm_num)
  exact ((mul_le_mul_of_nonneg_left hle hc).trans hdrop).trans (by linarith)

/-- Explicit inverse-coefficient form of the pointwise radial residual bound.
No spatial measure, plane, or target-manifold hypothesis is required. -/
theorem IsDomainStationary.integral_radial_residual_le_energyDrop
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 5 ⊆ Ω) {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    (∫ y in Metric.ball (0 : E) 2, ‖weakDifferential hu y (x - y)‖ ^ 2) ≤
      ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
        (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) := by
  let C := 4 / (d : ℝ) * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ)))
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (4 : ℝ) ^ (-(d : ℝ)) < (3 : ℝ) ^ (-(d : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos hdpos)
  have hC : 0 < C := mul_pos (div_pos (by norm_num) hdpos) (sub_pos.mpr hpow)
  have hbound := h.radial_residual_le_regularizedDirichletEnergy_sub hd hΩ hΩb hball hx
  have hdiv : (∫ y in Metric.ball (0 : E) 2,
      ‖weakDifferential hu y (x - y)‖ ^ 2) ≤
      (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) / C := by
    apply (le_div_iff₀ hC).mpr
    rw [mul_comm]
    exact hbound
  convert hdiv using 1
  dsimp [C]
  field_simp

end DeGiorgi
end
