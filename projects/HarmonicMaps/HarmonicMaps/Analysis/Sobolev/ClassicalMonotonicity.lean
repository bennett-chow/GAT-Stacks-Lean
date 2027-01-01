/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ClassicalEnergy
import HarmonicMaps.Analysis.Sobolev.EnergyDrop
import HarmonicMaps.MeasureTheory.BallIntegralPower

/-!
# The exact classical annular energy identity

The regularized virial relation expresses classical energy as a regularized
energy plus a radial moment. Fubini evaluates the integrated radial moment,
leaving the exact annular identity for genuine weak domain-stationary maps.
The outer-shell estimate bounds boundary energy by its homogeneous-volume
coefficient and the actual radial error, including dimensions below two.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:monotonicity` and
`e:monotonicity_integrated`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Set Filter
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem IsDomainStationary.scaledEnergy_eq_regularized_add_radial_of_bounded
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    scaledDirichletEnergy hu a r = (d : ℝ) / 2 * regularizedDirichletEnergy hu a r +
      2 * r ^ (-(d : ℝ)) * ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  let I := ∫ x in Metric.ball a r, weakEnergyDensity hu x
  let J := ∫ x in Metric.ball a r, weakEnergyDensity hu x * ‖x - a‖ ^ 2
  let K := ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2
  have hi := (integrable_weakEnergyDensity hu).mono_set hball
  have hj := ((integrable_weakEnergyDensity hu).mul_continuousOn_of_subset
    (by fun_prop : ContinuousOn (fun x : E => ‖x - a‖ ^ 2) (closure Ω))
      hΩ hΩb.isCompact_closure subset_closure).mono_set hball
  have hcut : (∫ x in Ω, weakEnergyDensity hu x *
      max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0) = I - (r ^ 2)⁻¹ * J := by
    have hh := regularizedDirichletEnergy_eq_integral_ball hu hΩ a hr hball
    unfold regularizedDirichletEnergy weightedDirichletEnergy at hh
    apply (mul_left_cancel₀ (Real.rpow_pos_of_pos hr (2 - (d : ℝ))).ne') at hh
    rw [hh]
    have hfun : (fun x : E => (1 - ‖x - a‖ ^ 2 / r ^ 2) * weakEnergyDensity hu x) =
        fun x => weakEnergyDensity hu x - (r ^ 2)⁻¹ *
          (weakEnergyDensity hu x * ‖x - a‖ ^ 2) := by funext x; ring
    rw [hfun, integral_sub hi (hj.const_mul _), integral_const_mul]
  have hv := h.integral_regularized_virial hΩ hΩb a hr hball
  rw [hcut] at hv
  change ((d : ℝ) - 2) * (I - (r ^ 2)⁻¹ * J) - 2 * (r ^ 2)⁻¹ * J +
    4 * (r ^ 2)⁻¹ * K = 0 at hv
  have hbalance : (d : ℝ) * (r ^ 2 * I - J) + 4 * K = 2 * r ^ 2 * I := by
    field_simp [hr.ne'] at hv
    nlinarith only [hv]
  have hp : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
    rw [show 2 - (d : ℝ) = 2 + -(d : ℝ) by ring, Real.rpow_add hr, Real.rpow_two]
  have hθ : regularizedDirichletEnergy hu a r = r ^ (-(d : ℝ)) * (r ^ 2 * I - J) := by
    unfold regularizedDirichletEnergy weightedDirichletEnergy
    rw [hcut, hp]
    field_simp [hr.ne']
  rw [hθ]
  change r ^ (2 - (d : ℝ)) * I = (d : ℝ) / 2 *
    (r ^ (-(d : ℝ)) * (r ^ 2 * I - J)) + 2 * r ^ (-(d : ℝ)) * K
  rw [hp]
  linear_combination -(r ^ (-(d : ℝ)) / 2) * hbalance

private theorem IsDomainStationary.scaledEnergy_sub_eq_integral_of_bounded
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hball : Metric.ball a r ⊆ Ω) :
    scaledDirichletEnergy hu a r - scaledDirichletEnergy hu a s =
      2 * ∫ x in Metric.ball a r \ Metric.ball a s,
        ‖x - a‖ ^ (-(d : ℝ)) * ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  let K := fun t => ∫ x in Metric.ball a t, ‖weakDifferential hu x (x - a)‖ ^ 2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hfΩ : IntegrableOn (fun x => ‖weakDifferential hu x (x - a)‖ ^ 2) Ω :=
    (memLp_weakDifferential_apply_sub hu hΩb a).norm.integrable_sq
  have hf := hfΩ.mono_set hball
  have hF := integral_rpow_mul_integral_ball a hf hd' hs hsr
  simp only [dist_eq_norm] at hF
  have hθ := h.regularizedDirichletEnergy_sub_eq_integral hΩ hΩb a hs hsr hball
  have hcoef : (∫ t in s..r, 4 * t ^ (2 - (d : ℝ)) / t ^ 3 * K t) =
      4 * ∫ t in s..r, t ^ (-(d : ℝ) - 1) * K t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : 0 < t := hs.trans_le
      ((show t ∈ Icc s r by simpa only [uIcc_of_le hsr] using ht).1)
    dsimp only
    rw [mul_div_assoc, ← Real.rpow_natCast t 3, ← Real.rpow_sub ht']
    have he : (2 - (d : ℝ)) - (3 : ℝ) = -(d : ℝ) - 1 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    ring
  change regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s =
    ∫ t in s..r, 4 * t ^ (2 - (d : ℝ)) / t ^ 3 * K t at hθ
  rw [hcoef] at hθ
  rw [h.scaledEnergy_eq_regularized_add_radial_of_bounded hΩ hΩb a (hs.trans_le hsr) hball,
    h.scaledEnergy_eq_regularized_add_radial_of_bounded hΩ hΩb a hs
      ((Metric.ball_subset_ball hsr).trans hball)]
  change (d : ℝ) / 2 * regularizedDirichletEnergy hu a r + 2 * r ^ (-(d : ℝ)) * K r -
    ((d : ℝ) / 2 * regularizedDirichletEnergy hu a s + 2 * s ^ (-(d : ℝ)) * K s) = _
  change (d : ℝ) * (∫ t in s..r, t ^ (-(d : ℝ) - 1) * K t) =
    s ^ (-(d : ℝ)) * K s - r ^ (-(d : ℝ)) * K r + _ at hF
  linear_combination (d : ℝ) / 2 * hθ + 2 * hF

/-- Classical energy equals a regularized energy plus the scaled radial moment. -/
theorem IsDomainStationary.scaledDirichletEnergy_eq_regularized_add_radial
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    scaledDirichletEnergy hu a r = (d : ℝ) / 2 * regularizedDirichletEnergy hu a r +
      2 * r ^ (-(d : ℝ)) * ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  have hstat := h.restrict hΩ Metric.isOpen_ball hball
  have hh := hstat.scaledEnergy_eq_regularized_add_radial_of_bounded measurableSet_ball
      Metric.isBounded_ball a hr (Subset.refl _)
  rw [regularizedDirichletEnergy_restrict hΩ Metric.isOpen_ball hball hu a hr (Subset.refl _)] at hh
  simpa only [scaledDirichletEnergy, weakEnergyDensity_restrict, weakDifferential_restrict] using hh

/-- The exact classical annular energy identity for every positive pair of admissible radii. -/
theorem IsDomainStationary.scaledDirichletEnergy_sub_eq_integral
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hball : Metric.ball a r ⊆ Ω) :
    scaledDirichletEnergy hu a r - scaledDirichletEnergy hu a s =
      2 * ∫ x in Metric.ball a r \ Metric.ball a s,
        ‖x - a‖ ^ (-(d : ℝ)) * ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  by_cases hd : 0 < d
  · have hstat := h.restrict hΩ Metric.isOpen_ball hball
    have hh := hstat.scaledEnergy_sub_eq_integral_of_bounded hd measurableSet_ball
        Metric.isBounded_ball a hs hsr (Subset.refl _)
    simpa only [scaledDirichletEnergy, weakEnergyDensity_restrict,
      weakDifferential_restrict] using hh
  · have hd0 : d = 0 := by omega
    subst d
    simp [scaledDirichletEnergy, weakEnergyDensity, weakDifferential_apply]


private theorem integrableOn_annular_radialDensity
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hball : Metric.ball a r ⊆ Ω) :
    IntegrableOn (fun x => ‖x - a‖ ^ (-(d : ℝ)) *
      ‖weakDifferential hu x (x - a)‖ ^ 2) (Metric.ball a r \ Metric.ball a s) := by
  have hf : IntegrableOn (fun x => ‖weakDifferential hu x (x - a)‖ ^ 2)
      (Metric.ball a r) := by
    have hh := (memLp_weakDifferential_apply_sub
      (fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j))
      Metric.isBounded_ball a).norm.integrable_sq
    simpa only [IntegrableOn, weakDifferential_restrict] using hh
  apply (hf.mono_set sdiff_subset).bdd_mul (c := s ^ (-(d : ℝ)))
    ((show Measurable (fun x : E => ‖x - a‖ ^ (-(d : ℝ))) by fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx
  have hxnorm : s ≤ ‖x - a‖ := by
    simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow_of_nonpos hs hxnorm (neg_nonpos.mpr (Nat.cast_nonneg d))

/-- Constant classical energy is equivalent to vanishing weak radial derivative on the annulus. -/
theorem IsDomainStationary.scaledDirichletEnergy_eq_iff_radial_ae_eq_zero
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hball : Metric.ball a r ⊆ Ω) :
    scaledDirichletEnergy hu a r = scaledDirichletEnergy hu a s ↔
      ∀ᵐ x ∂volume.restrict (Metric.ball a r \ Metric.ball a s),
        weakDifferential hu x (x - a) = 0 := by
  have hformula := h.scaledDirichletEnergy_sub_eq_integral hΩ a hs hsr hball
  constructor
  · intro heq
    have hz : (∫ x in Metric.ball a r \ Metric.ball a s,
        ‖x - a‖ ^ (-(d : ℝ)) * ‖weakDifferential hu x (x - a)‖ ^ 2) = 0 := by
      rw [heq, sub_self] at hformula
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg
        (Real.rpow_nonneg (norm_nonneg (x - a)) _) (sq_nonneg _))
      (integrableOn_annular_radialDensity hu a hs hball)).mp hz
    filter_upwards [hae, ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)]
      with x hx hmem
    have hxn : s ≤ ‖x - a‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hmem.2
    have hpos : 0 < ‖x - a‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (hs.trans_le hxn) _
    have hsq : ‖weakDifferential hu x (x - a)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hx).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hae
    have hz : (∫ x in Metric.ball a r \ Metric.ball a s,
        ‖x - a‖ ^ (-(d : ℝ)) * ‖weakDifferential hu x (x - a)‖ ^ 2) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      simp only [hx, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Pi.zero_apply]
    rw [hz, mul_zero] at hformula
    exact sub_eq_zero.mp hformula

private theorem IsDomainStationary.classical_drop_le_outer_radial
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hball : Metric.ball a r ⊆ Ω) :
    scaledDirichletEnergy hu a r - scaledDirichletEnergy hu a s ≤
      2 * s ^ (-(d : ℝ)) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  have hK : IntegrableOn (fun x => ‖weakDifferential hu x (x - a)‖ ^ 2)
      (Metric.ball a r) := by
    have hh := (memLp_weakDifferential_apply_sub
      (fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j))
      Metric.isBounded_ball a).norm.integrable_sq
    simpa only [IntegrableOn, weakDifferential_restrict] using hh
  have hF := integrableOn_annular_radialDensity hu a hs hball
  have hpoint : (∫ x in Metric.ball a r \ Metric.ball a s,
      ‖x - a‖ ^ (-(d : ℝ)) * ‖weakDifferential hu x (x - a)‖ ^ 2) ≤
      s ^ (-(d : ℝ)) *
        ∫ x in Metric.ball a r \ Metric.ball a s,
          ‖weakDifferential hu x (x - a)‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae hF ((hK.mono_set sdiff_subset).const_mul _)
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx
    have hxn : s ≤ ‖x - a‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hs hxn (neg_nonpos.mpr (Nat.cast_nonneg d)))
      (sq_nonneg _)
  have hmono : (∫ x in Metric.ball a r \ Metric.ball a s,
      ‖weakDifferential hu x (x - a)‖ ^ 2) ≤
      ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 :=
    setIntegral_mono_set hK (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall fun x hx => hx.1)
  rw [h.scaledDirichletEnergy_sub_eq_integral hΩ a hs hsr hball]
  calc
    _ ≤ 2 * (s ^ (-(d : ℝ)) *
        ∫ x in Metric.ball a r \ Metric.ball a s,
          ‖weakDifferential hu x (x - a)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hpoint (by norm_num)
    _ ≤ 2 * (s ^ (-(d : ℝ)) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
      gcongr
    _ = _ := by ring

/-- Actual energy on an annulus is controlled by the classical radial defect
and the exact homogeneous-volume difference. No positive-dimension restriction
or regularized-energy hypothesis is imposed. -/
theorem IsDomainStationary.integral_energy_annulus_le_radial_error
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hball : Metric.ball a r ⊆ Ω) :
    (∫ x in Metric.ball a r \ Metric.ball a s, weakEnergyDensity hu x) ≤
      max (1 - (s / r) ^ ((d : ℝ) - 2)) 0 *
        (∫ x in Metric.ball a r, weakEnergyDensity hu x) +
      2 * s ^ (-2 : ℝ) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  have hr : 0 < r := hs.trans_le hsr
  have hcancel : s ^ ((d : ℝ) - 2) * s ^ (2 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hs,
      show (d : ℝ) - 2 + (2 - (d : ℝ)) = 0 by ring, Real.rpow_zero]
  have hrad : s ^ ((d : ℝ) - 2) * s ^ (-(d : ℝ)) = s ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hratio : s ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) =
      (s / r) ^ ((d : ℝ) - 2) := by
    rw [Real.div_rpow hs.le hr.le,
      show 2 - (d : ℝ) = -((d : ℝ) - 2) by ring,
      Real.rpow_neg hr.le, div_eq_mul_inv]
  have hdrop := h.classical_drop_le_outer_radial hΩ a hs hsr hball
  have hh := mul_le_mul_of_nonneg_left hdrop
    (Real.rpow_nonneg hs.le ((d : ℝ) - 2))
  have hleft : s ^ ((d : ℝ) - 2) *
      (scaledDirichletEnergy hu a r - scaledDirichletEnergy hu a s) =
      (s / r) ^ ((d : ℝ) - 2) *
        (∫ x in Metric.ball a r, weakEnergyDensity hu x) -
        ∫ x in Metric.ball a s, weakEnergyDensity hu x := by
    simp only [scaledDirichletEnergy, mul_sub, ← mul_assoc, hratio, hcancel, one_mul]
  have hright : s ^ ((d : ℝ) - 2) *
      (2 * s ^ (-(d : ℝ)) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) =
      2 * s ^ (-2 : ℝ) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 := by
    calc
      _ = 2 * (s ^ ((d : ℝ) - 2) * s ^ (-(d : ℝ))) *
          ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 := by ring
      _ = _ := by rw [hrad]
  rw [hleft, hright] at hh
  have hcoeff := mul_le_mul_of_nonneg_right
    (le_max_left (1 - (s / r) ^ ((d : ℝ) - 2)) 0)
    (integral_nonneg (fun x => weakEnergyDensity_nonneg hu x) :
      0 ≤ ∫ x in Metric.ball a r, weakEnergyDensity hu x)
  rw [setIntegral_sdiff measurableSet_ball
    ((integrable_weakEnergyDensity hu).mono_set hball) (Metric.ball_subset_ball hsr)]
  linarith

end DeGiorgi
