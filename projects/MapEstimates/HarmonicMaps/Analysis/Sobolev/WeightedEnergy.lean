/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DomainStationarity
import HarmonicMaps.Analysis.Calculus.RadialWeight
import HarmonicMaps.MeasureTheory.WeightedIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth weighted Dirichlet energy and monotonicity

On a bounded measurable Euclidean domain, the genuine Sobolev energy density
admits differentiation under a smooth radial weight. Distributional domain
stationarity gives the exact radial derivative and monotonicity for decreasing
profiles. No continuity or classical differentiability of the map is assumed.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:monotonicity_weighted_density` and
`e:monotonicity:smoothed`, snapshot `received-2026-10-23`. The profile here is a
smooth function on the real line supported below `1/2`;
only its values on nonnegative arguments enter the energy. The characteristic
and truncated linear profiles require separate limiting arguments.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The scale-invariant weighted Dirichlet energy, with no factor `1/2`. -/
def weightedDirichletEnergy (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (φ : ℝ → ℝ) (a : E) (r : ℝ) : ℝ :=
  r ^ (2 - (d : ℝ)) * ∫ x in Ω,
    weakEnergyDensity hu x * φ (‖x - a‖ ^ 2 / (2 * r ^ 2))

private theorem hasDerivAt_inv_two_mul_sq {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => (2 * s ^ 2)⁻¹) (-(r ^ 3)⁻¹) r := by
  convert (((hasDerivAt_id r).pow 2).const_mul 2).inv
    (by simpa using mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hr)) using 1
  · ext s
    simp
  · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp

private theorem ae_norm_sub_sq_le (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) : ∃ Q : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖‖x - a‖ ^ 2‖ ≤ Q := by
  obtain ⟨R, hRpos, hR⟩ := hΩb.exists_pos_norm_le
  refine ⟨(R + ‖a‖) ^ 2, ?_⟩
  filter_upwards [ae_restrict_mem hΩ] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  gcongr
  exact (norm_sub_le x a).trans (by gcongr; exact hR x hx)

private theorem hasDerivAt_integral_radial_weakEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (a : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => ∫ x in Ω,
      weakEnergyDensity hu x * φ (‖x - a‖ ^ 2 / (2 * s ^ 2)))
      (-(r ^ 3)⁻¹ * ∫ x in Ω, weakEnergyDensity hu x *
        deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) * ‖x - a‖ ^ 2) r := by
  obtain ⟨Q, hQ⟩ := ae_norm_sub_sq_le hΩ hΩb a
  have hI := hasDerivAt_integral_mul_comp_smul (integrable_weakEnergyDensity hu)
    (q := fun x => ‖x - a‖ ^ 2) (by fun_prop) hQ hφ ((2 * r ^ 2)⁻¹)
  have h := hI.comp r (hasDerivAt_inv_two_mul_sq hr.ne')
  simpa only [Function.comp_def, div_eq_mul_inv, mul_comm] using! h


/-- The radius derivative before imposing domain stationarity. -/
theorem hasDerivAt_weightedDirichletEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (a : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (weightedDirichletEnergy hu φ a)
      (r ^ (2 - (d : ℝ)) / r ^ 3 *
        (((2 - (d : ℝ)) * r ^ 2) * (∫ x in Ω,
          weakEnergyDensity hu x * φ (‖x - a‖ ^ 2 / (2 * r ^ 2))) -
        ∫ x in Ω, weakEnergyDensity hu x *
          deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) * ‖x - a‖ ^ 2)) r := by
  have hI := hasDerivAt_integral_radial_weakEnergy hu hΩ hΩb hφ a hr
  have hp := Real.hasDerivAt_rpow_const (p := 2 - (d : ℝ)) (Or.inl hr.ne')
  have hprod := hp.mul hI
  change HasDerivAt (weightedDirichletEnergy hu φ a) _ r at hprod
  convert! hprod using 1
  rw [Real.rpow_sub hr (2 - (d : ℝ)) 1, Real.rpow_one]
  field_simp [hr.ne']
  ring

private theorem integrable_mul_continuous_on_bounded
    {e f : E → ℝ} (he : IntegrableOn e Ω) (hf : Continuous f)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) :
    IntegrableOn (fun x => e x * f x) Ω :=
  he.mul_continuousOn_of_subset hf.continuousOn hΩ hΩb.isCompact_closure subset_closure

/-- Stationarity tested with the smooth radial weight times the position vector. -/
theorem IsDomainStationary.integral_radial_virial
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Iio (1 / 2 : ℝ))
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    ((d : ℝ) - 2) * (∫ x in Ω,
        weakEnergyDensity hu x * φ (‖x - a‖ ^ 2 / (2 * r ^ 2))) +
      (r ^ 2)⁻¹ * (∫ x in Ω, weakEnergyDensity hu x *
        deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) * ‖x - a‖ ^ 2) -
      2 * (r ^ 2)⁻¹ * (∫ x in Ω, deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) *
        ‖weakDifferential hu x (x - a)‖ ^ 2) = 0 := by
  let q : E → ℝ := fun x => ‖x - a‖ ^ 2 / (2 * r ^ 2)
  have hq : ContDiff ℝ ∞ q := by
    exact ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).div_const _
  have hφd := hφ.differentiable (by simp)
  have hgrad (x : E) : HasGradientAt (fun y => φ (q y))
      ((deriv φ (q x) / r ^ 2) • (x - a)) x :=
    hasGradientAt_comp_norm_sq_div a x r (hφd (q x))
  have he := integrable_weakEnergyDensity hu
  have hI := integrable_mul_continuous_on_bounded he (hφ.continuous.comp hq.continuous) hΩ hΩb
  have hK := integrable_mul_continuous_on_bounded he
    (((hφ.continuous_deriv (by simp)).comp hq.continuous).mul
      (by fun_prop : Continuous (fun x : E => ‖x - a‖ ^ 2))) hΩ hΩb
  have hD := (memLp_weakDifferential_apply_sub hu hΩb a).norm.integrable_sq
  have hJ := integrable_mul_continuous_on_bounded hD
    ((hφ.continuous_deriv (by simp)).comp hq.continuous) hΩ hΩb
  have hvir := h.integral_virial (hφ.comp hq)
    (hasCompactSupport_comp_norm_sq_div hφs a hr)
    ((tsupport_comp_norm_sq_div_subset_ball hφs a hr).trans hball) a
  have hint (x : E) : weakEnergyDensity hu x *
      (((d : ℝ) - 2) * φ (q x) + fderiv ℝ (fun y => φ (q y)) x (x - a)) -
      2 * inner ℝ (weakDifferential hu x (gradient (fun y => φ (q y)) x))
        (weakDifferential hu x (x - a)) =
      ((d : ℝ) - 2) * (weakEnergyDensity hu x * φ (q x)) +
        (r ^ 2)⁻¹ * (weakEnergyDensity hu x * deriv φ (q x) * ‖x - a‖ ^ 2) -
        (2 * (r ^ 2)⁻¹) * (deriv φ (q x) * ‖weakDifferential hu x (x - a)‖ ^ 2) := by
    rw [(hgrad x).gradient, (hgrad x).hasFDerivAt.fderiv]
    simp only [map_smul, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, div_eq_mul_inv]
    ring
  simp only [Function.comp_def] at hvir
  simp_rw [hint] at hvir
  rw [integral_sub, integral_add] at hvir
  · simpa only [integral_const_mul] using hvir
  · exact hI.const_mul _
  · exact (hK.congr (Eventually.of_forall fun x => by dsimp; ring)).const_mul _
  · exact (hI.const_mul _).add
      ((hK.congr (Eventually.of_forall fun x => by dsimp; ring)).const_mul _)
  · exact (hJ.congr (Eventually.of_forall fun x => by dsimp; ring)).const_mul _


/-- Smooth weighted energy has the exact radial derivative under domain stationarity. -/
theorem IsDomainStationary.hasDerivAt_weightedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Iio (1 / 2 : ℝ))
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    HasDerivAt (weightedDirichletEnergy hu φ a)
      (-2 * r ^ (2 - (d : ℝ)) / r ^ 3 *
        ∫ x in Ω, deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) *
          ‖weakDifferential hu x (x - a)‖ ^ 2) r := by
  have hrad := h.integral_radial_virial hΩ hΩb hφ hφs a hr hball
  have hder := DeGiorgi.hasDerivAt_weightedDirichletEnergy hu hΩ hΩb
    (hφ.of_le (by simp)) a hr
  have halg : ((2 - (d : ℝ)) * r ^ 2) * (∫ x in Ω,
      weakEnergyDensity hu x * φ (‖x - a‖ ^ 2 / (2 * r ^ 2))) -
      (∫ x in Ω, weakEnergyDensity hu x *
        deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) * ‖x - a‖ ^ 2) =
      -2 * (∫ x in Ω, deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) *
        ‖weakDifferential hu x (x - a)‖ ^ 2) := by
    field_simp [hr.ne'] at hrad ⊢
    nlinarith only [hrad]
  apply hder.congr_deriv
  rw [halg]
  ring


/-- A profile nonincreasing on nonnegative arguments gives monotone weighted energy. -/
theorem IsDomainStationary.monotoneOn_weightedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Iio (1 / 2 : ℝ))
    (hφ' : ∀ t ∈ Ici (0 : ℝ), deriv φ t ≤ 0)
    (a : E) {R : ℝ} (hball : Metric.ball a R ⊆ Ω) :
    MonotoneOn (weightedDirichletEnergy hu φ a) (Ioc 0 R) := by
  have hder (r : ℝ) (hr : r ∈ Ioc 0 R) :=
    h.hasDerivAt_weightedDirichletEnergy hΩ hΩb hφ hφs a hr.1
      ((Metric.ball_subset_ball hr.2).trans hball)
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 R)
    (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [(hder r (interior_subset hr)).deriv]
  apply mul_nonneg_of_nonpos_of_nonpos
  · apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt
        (interior_subset hr).1) _)
    · exact le_of_lt (pow_pos (interior_subset hr).1 _)
  · apply integral_nonpos_of_ae
    exact Eventually.of_forall fun x => mul_nonpos_of_nonpos_of_nonneg
      (hφ' _ (by change (0 : ℝ) ≤ ‖x - a‖ ^ 2 / (2 * r ^ 2); positivity)) (sq_nonneg _)


/-- The defining domain integral equals the manuscript's integral over the radius ball. -/
theorem weightedDirichletEnergy_eq_integral_ball
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (hΩ : MeasurableSet Ω)
    {φ : ℝ → ℝ} (hφs : tsupport φ ⊆ Iio (1 / 2 : ℝ))
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    weightedDirichletEnergy hu φ a r = r ^ (2 - (d : ℝ)) *
      ∫ x in Metric.ball a r, weakEnergyDensity hu x *
        φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) := by
  unfold weightedDirichletEnergy
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hball
  intro x hx
  have hx' : x ∉ tsupport (fun y => φ (‖y - a‖ ^ 2 / (2 * r ^ 2))) :=
    fun hs => hx.2 (tsupport_comp_norm_sq_div_subset_ball hφs a hr hs)
  rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]

/-- The weighted derivative in the manuscript's rescaled radial-direction normalization. -/
theorem IsDomainStationary.mul_deriv_weightedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Iio (1 / 2 : ℝ))
    (hφ' : ∀ t ∈ Ici (0 : ℝ), deriv φ t ≤ 0)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    r * deriv (weightedDirichletEnergy hu φ a) r =
      2 * r ^ (2 - (d : ℝ)) * ∫ x in Ω,
        ‖weakDifferential hu x (r⁻¹ • (x - a))‖ ^ 2 *
          |deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2))| := by
  rw [(h.hasDerivAt_weightedDirichletEnergy hΩ hΩb hφ hφs a hr hball).deriv]
  have hint (x : E) :
      ‖weakDifferential hu x (r⁻¹ • (x - a))‖ ^ 2 *
          |deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2))| =
      (-(r ^ 2)⁻¹) * (deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) *
          ‖weakDifferential hu x (x - a)‖ ^ 2) := by
    rw [abs_of_nonpos (hφ' _ (by change (0 : ℝ) ≤ ‖x - a‖ ^ 2 / (2 * r ^ 2); positivity))]
    simp only [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hint]
  rw [integral_const_mul]
  field_simp [hr.ne']

end DeGiorgi
