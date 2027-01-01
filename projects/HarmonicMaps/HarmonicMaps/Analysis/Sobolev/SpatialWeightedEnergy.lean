/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ClassicalEnergy
import HarmonicMaps.Analysis.Calculus.SpatialWeight
import HarmonicMaps.MeasureTheory.SpatialWeightedIntegral
import HarmonicMaps.MeasureTheory.IntegralCauchySchwarz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spatially weighted Dirichlet energy

General smooth spatial profiles need not be radial or nonnegative. Their scale
derivative is controlled by the mixed radial stress-energy term. The map remains
a genuine H¹ map with distributional domain stationarity.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:monotonicity_weighted_density 2`
and `e:monotonicity:smoothed 2`, snapshot `received-2026-10-23`.
The present profile is smooth; the source's Lipschitz-profile extension is separate.
-/
open MeasureTheory Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Energy tested against a spatial profile at a specified center and scale. -/
def spatialWeightedDirichletEnergy (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (φ : E → ℝ) (a : E) (r : ℝ) : ℝ :=
  r ^ (2 - (d : ℝ)) * ∫ x in Ω, weakEnergyDensity hu x * φ (r⁻¹ • (x - a))

private theorem ae_norm_sub_le (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) : ∃ Q : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖x - a‖ ≤ Q := by
  obtain ⟨R, hR⟩ := hΩb.exists_norm_le
  refine ⟨R + ‖a‖, ?_⟩
  filter_upwards [ae_restrict_mem hΩ] with x hx
  exact (norm_sub_le x a).trans (by gcongr; exact hR x hx)

/-- The scale derivative for a C¹ spatial profile, before imposing stationarity. -/
theorem hasDerivAt_spatialWeightedDirichletEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (a : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (spatialWeightedDirichletEnergy hu φ a)
      (r ^ (2 - (d : ℝ)) / r *
        (2 - (d : ℝ)) * (∫ x in Ω, weakEnergyDensity hu x * φ (r⁻¹ • (x - a))) -
       r ^ (2 - (d : ℝ)) / r ^ 2 *
        ∫ x in Ω, weakEnergyDensity hu x * fderiv ℝ φ (r⁻¹ • (x - a)) (x - a)) r := by
  obtain ⟨Q, hQ⟩ := ae_norm_sub_le hΩ hΩb a
  have hI := hasDerivAt_integral_mul_comp_smul_of_contDiff
    (integrable_weakEnergyDensity hu) (q := fun x => x - a) (by fun_prop) hQ hφ r⁻¹
  have hcomp := hI.comp r (hasDerivAt_inv hr.ne')
  have hp := Real.hasDerivAt_rpow_const (p := 2 - (d : ℝ)) (Or.inl hr.ne')
  have hprod := hp.mul hcomp
  change HasDerivAt (spatialWeightedDirichletEnergy hu φ a) _ r at hprod
  convert! hprod using 1
  dsimp only [Function.comp_def]
  rw [Real.rpow_sub hr (2 - (d : ℝ)) 1, Real.rpow_one]
  field_simp [hr.ne']
  ring

private theorem integrable_energy_mul_continuous
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : Continuous f) : IntegrableOn (fun x => weakEnergyDensity hu x * f x) Ω :=
  (integrable_weakEnergyDensity hu).mul_continuousOn_of_subset hf.continuousOn hΩ
    hΩb.isCompact_closure subset_closure

/-- Domain stationarity gives the exact scale derivative for a smooth spatial profile. -/
theorem IsDomainStationary.hasDerivAt_spatialWeightedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    HasDerivAt (spatialWeightedDirichletEnergy hu φ a)
      (-2 * r ^ (2 - (d : ℝ)) / r ^ 2 * ∫ x in Ω,
        inner ℝ (weakDifferential hu x (gradient φ (r⁻¹ • (x - a))))
          (weakDifferential hu x (x - a))) r := by
  let η : E → ℝ := fun x => φ (r⁻¹ • (x - a))
  have hη : ContDiff ℝ ∞ η := by
    dsimp only [η]
    fun_prop
  have hvir := h.integral_virial hη (hφc.comp_inv_smul_sub a hr.ne')
    ((tsupport_comp_inv_smul_sub_subset_ball hφs a hr).trans hball) a
  have hD (x : E) : fderiv ℝ η x (x - a) =
      r⁻¹ * fderiv ℝ φ (r⁻¹ • (x - a)) (x - a) := by
    rw [← inner_gradient_left, gradient_comp_smul_sub,
      real_inner_smul_left, inner_gradient_left]
  have hG (x : E) : gradient η x = r⁻¹ • gradient φ (r⁻¹ • (x - a)) :=
    gradient_comp_smul_sub φ a x r⁻¹
  have hI := integrable_energy_mul_continuous hu hΩ hΩb hη.continuous
  have hJ := integrable_energy_mul_continuous hu hΩ hΩb
    (((hφ.continuous_fderiv (by simp)).comp (by fun_prop :
      Continuous (fun x : E => r⁻¹ • (x - a)))).clm_apply
      (by fun_prop : Continuous (fun x : E => x - a)))
  dsimp only [Function.comp_def] at hJ
  have hgradcont : Continuous (fun x : E => gradient φ (r⁻¹ • (x - a))) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hφ.continuous_fderiv (by simp)).comp (by fun_prop))
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hgradcont.continuousOn
  have hgradlp : MemLp (fun x : E => gradient φ (r⁻¹ • (x - a))) ∞ (volume.restrict Ω) := by
    apply memLp_top_of_bound hgradcont.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hC x (subset_closure hx)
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
    have hder := DeGiorgi.hasDerivAt_spatialWeightedDirichletEnergy hu hΩ hΩb
      (hφ.of_le (by simp)) a hr
    convert hder using 1
    dsimp only [η] at hvir
    field_simp [hr.ne'] at hvir ⊢
    nlinarith only [hvir]
  · exact hI.const_mul _
  · exact hJ.const_mul _
  · exact (hI.const_mul _).add (hJ.const_mul _)
  · exact hK.const_mul _

/-- Local Cauchy--Schwarz controls a supported spatial profile paired with any L² weak direction.
No stationarity, smoothness of the profile, or boundedness of the ambient domain is needed. -/
theorem sq_integral_spatial_pairing_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (hΩ : MeasurableSet Ω)
    {φ : E → ℝ} (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω)
    (hL : ∀ᵐ x ∂volume.restrict (Metric.ball a r),
      ‖gradient φ (r⁻¹ • (x - a))‖ ≤ L) {W : E → E}
    (hW : MemLp (fun x => weakDifferential hu x (W x)) 2
      (volume.restrict (Metric.ball a r))) :
    (∫ x in Ω, inner ℝ (weakDifferential hu x (gradient φ (r⁻¹ • (x - a))))
      (weakDifferential hu x (W x))) ^ 2 ≤
      (L ^ 2 * ∫ x in Metric.ball a r, weakEnergyDensity hu x) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (W x)‖ ^ 2 := by
  let V : E → E := fun x => gradient φ (r⁻¹ • (x - a))
  have hVm : Measurable V := by
    dsimp only [V, gradient]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ φ).comp (by fun_prop))
  have hVl : MemLp V ∞ (volume.restrict (Metric.ball a r)) :=
    memLp_top_of_bound hVm.aestronglyMeasurable L hL
  have hFr : MemLp (fun x => weakDifferential hu x (V x)) 2
      (volume.restrict (Metric.ball a r)) := by
    simpa only [weakDifferential_restrict] using memLp_weakDifferential_apply_of_memLp_top
      (fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j)) hVl
  have hI : (∫ x in Ω, inner ℝ (weakDifferential hu x (V x))
      (weakDifferential hu x (W x))) =
      ∫ x in Metric.ball a r, inner ℝ (weakDifferential hu x (V x))
        (weakDifferential hu x (W x)) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hball
    intro x hx
    have hz : r⁻¹ • (x - a) ∉ tsupport φ := by
      intro hz
      have hn := hφs hz
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one] at hn
      exact hx.2 (by simpa only [Metric.mem_ball, dist_eq_norm] using hn)
    have hVz : V x = 0 := by
      dsimp only [V, gradient]
      rw [fderiv_of_notMem_tsupport ℝ hz, map_zero]
    rw [hVz, map_zero, inner_zero_left]
  have hE : (∫ x in Metric.ball a r, ‖weakDifferential hu x (V x)‖ ^ 2) ≤
      L ^ 2 * ∫ x in Metric.ball a r, weakEnergyDensity hu x := by
    rw [← integral_const_mul]
    apply integral_mono_ae hFr.norm.integrable_sq
      (((integrable_weakEnergyDensity hu).mono_set hball).const_mul _)
    filter_upwards [hL] with x hx
    calc
      ‖weakDifferential hu x (V x)‖ ^ 2 ≤ weakEnergyDensity hu x * ‖V x‖ ^ 2 :=
        norm_weakDifferential_apply_sq_le hu x (V x)
      _ ≤ weakEnergyDensity hu x * L ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (weakEnergyDensity_nonneg hu x)
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = _ := by ring
  have hcs := (sq_integral_inner_le hFr hW).trans
    (mul_le_mul_of_nonneg_right hE (integral_nonneg fun x => sq_nonneg _))
  change (∫ x in Ω, inner ℝ (weakDifferential hu x (V x))
    (weakDifferential hu x (W x))) ^ 2 ≤ _
  rw [hI]
  exact hcs

/-- Local Cauchy--Schwarz controls the mixed spatial and radial pairing for a supported profile.
No stationarity, smoothness of the profile, or boundedness of the ambient domain is needed. -/
theorem sq_integral_spatial_radial_pairing_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (hΩ : MeasurableSet Ω)
    {φ : E → ℝ} (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω)
    (hL : ∀ᵐ x ∂volume.restrict (Metric.ball a r),
      ‖gradient φ (r⁻¹ • (x - a))‖ ≤ L) :
    (∫ x in Ω, inner ℝ (weakDifferential hu x (gradient φ (r⁻¹ • (x - a))))
      (weakDifferential hu x (x - a))) ^ 2 ≤
      (L ^ 2 * ∫ x in Metric.ball a r, weakEnergyDensity hu x) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 := by
  apply sq_integral_spatial_pairing_le hu hΩ hφs a hr hball hL
  simpa only [weakDifferential_restrict] using memLp_weakDifferential_apply_sub
    (fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j))
    Metric.isBounded_ball a

/-- The scale derivative is bounded by the geometric mean of energy and radial energy.
The constant is exactly two with the no-`1/2` Dirichlet convention, in squared form. -/
theorem IsDomainStationary.sq_mul_deriv_spatialWeightedDirichletEnergy_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ x, ‖gradient φ x‖ ≤ L) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    (r * deriv (spatialWeightedDirichletEnergy hu φ a) r) ^ 2 ≤
      4 * L ^ 2 * scaledDirichletEnergy hu a r *
        (r ^ (-(d : ℝ)) * ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
  have hcs := sq_integral_spatial_radial_pairing_le hu hΩ hφs a hr hball
    (Eventually.of_forall fun x => hL _)
  have hd := (h.hasDerivAt_spatialWeightedDirichletEnergy hΩ hΩb hφ hφc hφs a hr hball).deriv
  rw [hd]
  have hp : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
    rw [show 2 - (d : ℝ) = 2 + -(d : ℝ) by ring, Real.rpow_add hr, Real.rpow_two]
  unfold scaledDirichletEnergy
  rw [hp]
  field_simp [hr.ne']
  simp only [one_div]
  nlinarith only [hcs]


/-- Radial change of a general smooth spatially weighted energy, with exact constant two. -/
theorem IsDomainStationary.norm_mul_deriv_spatialWeightedDirichletEnergy_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ x, ‖gradient φ x‖ ≤ L) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    ‖r * deriv (spatialWeightedDirichletEnergy hu φ a) r‖ ≤
      2 * L * Real.sqrt (scaledDirichletEnergy hu a r) *
        Real.sqrt (r ^ (-(d : ℝ)) *
          ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ 0)).trans (hL 0)
  have hE := scaledDirichletEnergy_nonneg hu a hr.le
  have hK : 0 ≤ r ^ (-(d : ℝ)) *
      ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ => sq_nonneg _)
  have hh := h.sq_mul_deriv_spatialWeightedDirichletEnergy_le hΩ hΩb hφ hφc hφs hL a hr hball
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hK,
    show (2 : ℝ) ^ 2 = 4 by norm_num] using hh

/-- The total-energy budget gives the manuscript's smooth-profile radial estimate. -/
theorem IsDomainStationary.norm_mul_deriv_spatialWeightedDirichletEnergy_le_of_energy_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L Λ : ℝ}
    (hL : ∀ x, ‖gradient φ x‖ ≤ L)
    (hΛ : (∫ x in Ω, weakEnergyDensity hu x) ≤ Λ)
    (a : E) (hball : Metric.ball a 1 ⊆ Ω) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖r * deriv (spatialWeightedDirichletEnergy hu φ a) r‖ ≤
      2 * L * Real.sqrt Λ * Real.sqrt (r ^ (-(d : ℝ)) *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ 0)).trans (hL 0)
  apply (h.norm_mul_deriv_spatialWeightedDirichletEnergy_le hΩ hΩb hφ hφc hφs hL a hr
    ((Metric.ball_subset_ball hr1).trans hball)).trans
  gcongr
  exact (h.scaledDirichletEnergy_le_total_energy hΩ a hball hr hr1).trans hΛ


/-- On a radius interval bounded away from zero, a smooth spatial profile gives a Lipschitz
energy with an explicit constant. No uniform Lipschitz claim at radius zero is made. -/
theorem IsDomainStationary.lipschitzOnWith_spatialWeightedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L Λ : ℝ}
    (hL : ∀ x, ‖gradient φ x‖ ≤ L)
    (hΛ : (∫ x in Ω, weakEnergyDensity hu x) ≤ Λ)
    (a : E) (hball : Metric.ball a 1 ⊆ Ω) {s : ℝ} (hs : 0 < s) :
    LipschitzOnWith (Real.toNNReal (2 * L * Λ / s))
      (spatialWeightedDirichletEnergy hu φ a) (Icc s 1) := by
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ 0)).trans (hL 0)
  have hΛ0 : 0 ≤ Λ := (integral_nonneg (weakEnergyDensity_nonneg hu)).trans hΛ
  apply (convex_Icc s 1).lipschitzOnWith_of_nnnorm_deriv_le
  · intro r hr
    exact (h.hasDerivAt_spatialWeightedDirichletEnergy hΩ hΩb hφ hφc hφs a
      (hs.trans_le hr.1) ((Metric.ball_subset_ball hr.2).trans hball)).differentiableAt
  · intro r hr
    have hr0 := hs.trans_le hr.1
    have hK := (scaled_radial_integral_le_scaledDirichletEnergy hu a hr0
      ((Metric.ball_subset_ball hr.2).trans hball)).trans
      ((h.scaledDirichletEnergy_le_total_energy hΩ a hball hr0 hr.2).trans hΛ)
    have hh := h.norm_mul_deriv_spatialWeightedDirichletEnergy_le_of_energy_le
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
