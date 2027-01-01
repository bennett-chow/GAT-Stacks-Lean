/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SpatialWeightedEnergy
import HarmonicMaps.Analysis.Sobolev.LipschitzStationarity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lipschitz spatial weights for weak stationary maps

Rademacher's theorem and the nonsingular affine change of variables justify
differentiating each positive scale. The extended Lipschitz virial identity
then supplies the actual stationary derivative formula.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:monotonicity_weighted_density 2`,
snapshot `received-2026-10-23`.
-/
open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem ae_inv_smul_sub {p : E → Prop} (hp : ∀ᵐ x ∂volume, p x)
    (a : E) {r : ℝ} (hr : r ≠ 0) :
    ∀ᵐ x ∂volume.restrict Ω, p (r⁻¹ • (x - a)) := by
  have hmap : Measure.QuasiMeasurePreserving (fun x : E => r⁻¹ • (x - a)) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero hr)).comp
        (measurePreserving_add_right volume (-a)).quasiMeasurePreserving
  exact ae_mono Measure.restrict_le_self (hmap.ae hp)

private theorem aestronglyMeasurable_scaledProfile_fderiv (φ : E → ℝ) (a : E) (r : ℝ) :
    AEStronglyMeasurable
      (fun x : E => fderiv ℝ φ (r⁻¹ • (x - a)) (x - a)) (volume.restrict Ω) := by
  have hm : Measurable (fun x : E => fderiv ℝ φ (r⁻¹ • (x - a))) :=
    (measurable_fderiv ℝ φ).comp (by fun_prop)
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hm.aestronglyMeasurable.prodMk (by fun_prop))

/-- A Lipschitz spatial profile has the exact nonstationary derivative at each positive scale.
Rademacher's exceptional set is transported by the actual nonsingular affine map. -/
theorem hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (a : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (spatialWeightedDirichletEnergy hu φ a)
      (r ^ (2 - (d : ℝ)) / r *
        (2 - (d : ℝ)) * (∫ x in Ω, weakEnergyDensity hu x * φ (r⁻¹ • (x - a))) -
       r ^ (2 - (d : ℝ)) / r ^ 2 *
        ∫ x in Ω, weakEnergyDensity hu x * fderiv ℝ φ (r⁻¹ • (x - a)) (x - a)) r := by
  obtain ⟨R, hR⟩ := hΩb.exists_norm_le
  have hQ : ∀ᵐ x ∂volume.restrict Ω, ‖x - a‖ ≤ R + ‖a‖ := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact (norm_sub_le x a).trans (by gcongr; exact hR x hx)
  have hI := hasDerivAt_integral_mul_comp_smul_of_lipschitz_of_ae_differentiable
    (integrable_weakEnergyDensity hu) (q := fun x => x - a) (by fun_prop) hQ hφ r⁻¹
    (aestronglyMeasurable_scaledProfile_fderiv φ a r)
    (ae_inv_smul_sub hφ.ae_differentiableAt a hr.ne')
  have hcomp := hI.comp r (hasDerivAt_inv hr.ne')
  have hp := Real.hasDerivAt_rpow_const (p := 2 - (d : ℝ)) (Or.inl hr.ne')
  have hprod := hp.mul hcomp
  change HasDerivAt (spatialWeightedDirichletEnergy hu φ a) _ r at hprod
  convert! hprod using 1
  dsimp only [Function.comp_def]
  rw [Real.rpow_sub hr (2 - (d : ℝ)) 1, Real.rpow_one]
  field_simp [hr.ne']
  ring

/-- The stationary derivative only needs the actual rescaled profile support inside the domain. -/
theorem
  IsDomainStationary.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz_of_tsupport
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (a : E) {r : ℝ} (hr : 0 < r)
    (hφs : tsupport (fun x => φ (r⁻¹ • (x - a))) ⊆ Ω) :
    HasDerivAt (spatialWeightedDirichletEnergy hu φ a)
      (-2 * r ^ (2 - (d : ℝ)) / r ^ 2 * ∫ x in Ω,
        inner ℝ (weakDifferential hu x (gradient φ (r⁻¹ • (x - a))))
          (weakDifferential hu x (x - a))) r := by
  let η : E → ℝ := fun x => φ (r⁻¹ • (x - a))
  have hη : LipschitzWith (C * ‖r⁻¹‖₊) η := by
    have ht : LipschitzWith 1 (fun x : E => x - a) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
    simpa only [η, Function.comp_def, mul_one] using! hφ.comp ((lipschitzWith_smul r⁻¹).comp ht)
  have hvir := h.integral_virial_of_lipschitz hΩ hη (hφc.comp_inv_smul_sub a hr.ne')
    hφs a
  have hD (x : E) : fderiv ℝ η x (x - a) =
      r⁻¹ * fderiv ℝ φ (r⁻¹ • (x - a)) (x - a) := by
    rw [← inner_gradient_left, gradient_comp_smul_sub,
      real_inner_smul_left, inner_gradient_left]
  have hG (x : E) : gradient η x = r⁻¹ • gradient φ (r⁻¹ • (x - a)) :=
    gradient_comp_smul_sub φ a x r⁻¹
  have hI : IntegrableOn (fun x => weakEnergyDensity hu x * η x) Ω :=
    (integrable_weakEnergyDensity hu).mul_continuousOn_of_subset hη.continuous.continuousOn
      hΩ.measurableSet hΩb.isCompact_closure subset_closure
  obtain ⟨R, hR⟩ := hΩb.exists_norm_le
  have hJ : IntegrableOn (fun x => weakEnergyDensity hu x *
      fderiv ℝ φ (r⁻¹ • (x - a)) (x - a)) Ω := by
    refine (integrable_weakEnergyDensity hu).mul_bdd (c := (C : ℝ) * (R + ‖a‖))
      (aestronglyMeasurable_scaledProfile_fderiv φ a r) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    calc
      _ ≤ ‖fderiv ℝ φ (r⁻¹ • (x - a))‖ * ‖x - a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C : ℝ) * (R + ‖a‖) := by
        gcongr
        · exact norm_fderiv_le_of_lipschitz ℝ hφ
        · exact (norm_sub_le x a).trans (by gcongr; exact hR x hx)
  have hgradm : Measurable (fun x : E => gradient φ (r⁻¹ • (x - a))) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ φ).comp (by fun_prop))
  have hgradbound (x : E) : ‖gradient φ (r⁻¹ • (x - a))‖ ≤ C := by
    unfold gradient
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  have hgradlp : MemLp (fun x : E => gradient φ (r⁻¹ • (x - a))) ∞ (volume.restrict Ω) :=
    memLp_top_of_bound hgradm.aestronglyMeasurable C (Eventually.of_forall hgradbound)
  have hK := (memLp_weakDifferential_apply_of_memLp_top hu hgradlp).integrable_inner
    (memLp_weakDifferential_apply_sub hu hΩb a)
  have hint (x : E) : weakEnergyDensity hu x *
      (((d : ℝ) - 2) * η x + fderiv ℝ η x (x - a)) -
      2 * inner ℝ (weakDifferential hu x (gradient η x))
        (weakDifferential hu x (x - a)) =
      ((d : ℝ) - 2) * (weakEnergyDensity hu x * η x) +
        r⁻¹ * (weakEnergyDensity hu x * fderiv ℝ φ (r⁻¹ • (x - a)) (x - a)) -
        (2 * r⁻¹) * inner ℝ (weakDifferential hu x (gradient φ (r⁻¹ • (x - a))))
          (weakDifferential hu x (x - a)) := by
    rw [hD, hG, map_smul, real_inner_smul_left]
    ring
  simp_rw [hint] at hvir
  rw [integral_sub, integral_add] at hvir
  · simp only [integral_const_mul] at hvir
    have hder := DeGiorgi.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz
      hu hΩ.measurableSet hΩb hφ a hr
    convert hder using 1
    dsimp only [η] at hvir
    field_simp [hr.ne'] at hvir ⊢
    nlinarith only [hvir]
  · exact hI.const_mul _
  · exact hJ.const_mul _
  · exact (hI.const_mul _).add (hJ.const_mul _)
  · exact hK.const_mul _


/-- The exact stationary scale derivative extends to compactly supported Lipschitz profiles. -/
theorem IsDomainStationary.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    HasDerivAt (spatialWeightedDirichletEnergy hu φ a)
      (-2 * r ^ (2 - (d : ℝ)) / r ^ 2 * ∫ x in Ω,
        inner ℝ (weakDifferential hu x (gradient φ (r⁻¹ • (x - a))))
          (weakDifferential hu x (x - a))) r := by
  exact h.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz_of_tsupport
    hΩ hΩb hφ hφc a hr
    ((tsupport_comp_inv_smul_sub_subset_ball hφs a hr).trans hball)

/-- The squared radial comparison for a Lipschitz profile uses an essential gradient bound. -/
theorem IsDomainStationary.sq_mul_deriv_spatialWeightedDirichletEnergy_le_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ᵐ x ∂volume, ‖gradient φ x‖ ≤ L) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    (r * deriv (spatialWeightedDirichletEnergy hu φ a) r) ^ 2 ≤
      4 * L ^ 2 * scaledDirichletEnergy hu a r *
        (r ^ (-(d : ℝ)) * ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
  have hcs := sq_integral_spatial_radial_pairing_le hu hΩ.measurableSet hφs a hr hball
    (ae_inv_smul_sub hL a hr.ne')
  have hd := (h.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz
    hΩ hΩb hφ hφc hφs a hr hball).deriv
  rw [hd]
  have hp : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
    rw [show 2 - (d : ℝ) = 2 + -(d : ℝ) by ring, Real.rpow_add hr, Real.rpow_two]
  unfold scaledDirichletEnergy
  rw [hp]
  field_simp [hr.ne']
  simp only [one_div]
  nlinarith only [hcs]

/-- Radial change for a compactly supported Lipschitz profile, with exact constant two and
an a.e. bound on its actual gradient. -/
theorem IsDomainStationary.norm_mul_deriv_spatialWeightedDirichletEnergy_le_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ᵐ x ∂volume, ‖gradient φ x‖ ≤ L) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    ‖r * deriv (spatialWeightedDirichletEnergy hu φ a) r‖ ≤
      2 * L * Real.sqrt (scaledDirichletEnergy hu a r) *
        Real.sqrt (r ^ (-(d : ℝ)) *
          ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
  obtain ⟨x, hx⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ x)).trans hx
  have hE := scaledDirichletEnergy_nonneg hu a hr.le
  have hK : 0 ≤ r ^ (-(d : ℝ)) *
      ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ => sq_nonneg _)
  have hh := h.sq_mul_deriv_spatialWeightedDirichletEnergy_le_of_lipschitz
    hΩ hΩb hφ hφc hφs hL a hr hball
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hK,
    show (2 : ℝ) ^ 2 = 4 by norm_num] using hh

/-- The book's radial comparison estimate for Lipschitz profiles and a total-energy budget. -/
theorem
  IsDomainStationary.norm_mul_deriv_spatialWeightedDirichletEnergy_le_of_lipschitz_of_energy_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L Λ : ℝ}
    (hL : ∀ᵐ x ∂volume, ‖gradient φ x‖ ≤ L)
    (hΛ : (∫ x in Ω, weakEnergyDensity hu x) ≤ Λ)
    (a : E) (hball : Metric.ball a 1 ⊆ Ω) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖r * deriv (spatialWeightedDirichletEnergy hu φ a) r‖ ≤
      2 * L * Real.sqrt Λ * Real.sqrt (r ^ (-(d : ℝ)) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
  obtain ⟨x, hx⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ x)).trans hx
  apply (h.norm_mul_deriv_spatialWeightedDirichletEnergy_le_of_lipschitz
    hΩ hΩb hφ hφc hφs hL a hr ((Metric.ball_subset_ball hr1).trans hball)).trans
  gcongr
  exact (h.scaledDirichletEnergy_le_total_energy hΩ.measurableSet a hball hr hr1).trans hΛ

/-- Lipschitz dependence on radius on every closed interval bounded away from zero. -/
theorem IsDomainStationary.lipschitzOnWith_spatialWeightedDirichletEnergy_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L Λ : ℝ}
    (hL : ∀ᵐ x ∂volume, ‖gradient φ x‖ ≤ L)
    (hΛ : (∫ x in Ω, weakEnergyDensity hu x) ≤ Λ)
    (a : E) (hball : Metric.ball a 1 ⊆ Ω) {s : ℝ} (hs : 0 < s) :
    LipschitzOnWith (Real.toNNReal (2 * L * Λ / s))
      (spatialWeightedDirichletEnergy hu φ a) (Icc s 1) := by
  obtain ⟨x, hx⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ x)).trans hx
  have hΛ0 : 0 ≤ Λ := (integral_nonneg (weakEnergyDensity_nonneg hu)).trans hΛ
  apply (convex_Icc s 1).lipschitzOnWith_of_nnnorm_deriv_le
  · intro r hr
    exact (h.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz hΩ hΩb hφ hφc hφs a
      (hs.trans_le hr.1) ((Metric.ball_subset_ball hr.2).trans hball)).differentiableAt
  · intro r hr
    have hr0 := hs.trans_le hr.1
    have hK := (scaled_radial_integral_le_scaledDirichletEnergy hu a hr0
      ((Metric.ball_subset_ball hr.2).trans hball)).trans
      ((h.scaledDirichletEnergy_le_total_energy hΩ.measurableSet a hball hr0 hr.2).trans hΛ)
    have hh := h.norm_mul_deriv_spatialWeightedDirichletEnergy_le_of_lipschitz_of_energy_le
      hΩ hΩb hφ hφc hφs hL hΛ a hball hr0 hr.2
    have hb : ‖r * deriv (spatialWeightedDirichletEnergy hu φ a) r‖ ≤ 2 * L * Λ := by
      apply hh.trans
      calc
        _ ≤ 2 * L * Real.sqrt Λ * Real.sqrt Λ := by gcongr
        _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hΛ0]
    rw [norm_mul, Real.norm_of_nonneg hr0.le] at hb
    change ‖deriv (spatialWeightedDirichletEnergy hu φ a) r‖ ≤
      (Real.toNNReal (2 * L * Λ / s) : ℝ)
    rw [Real.coe_toNNReal (2 * L * Λ / s) (by positivity)]
    apply (le_div_iff₀ hs).mpr
    calc
      _ = s * ‖deriv (spatialWeightedDirichletEnergy hu φ a) r‖ := mul_comm _ _
      _ ≤ r * ‖deriv (spatialWeightedDirichletEnergy hu φ a) r‖ := by gcongr; exact hr.1
      _ ≤ _ := hb

end DeGiorgi
