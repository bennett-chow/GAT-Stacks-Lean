/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.SmoothTruncatedLinear
import HarmonicMaps.Analysis.Sobolev.WeightedEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Regularized Dirichlet energy

The truncated linear profile gives the book's regularized energy. Smooth positive-
part approximations justify its stationary virial identity by dominated convergence.
A separate Lipschitz differentiation theorem handles the profile corner; positive-
radius Euclidean spheres are null. The resulting radial derivative and monotonicity
hold at every admissible positive radius for genuine weak Sobolev maps.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `e:regularized_energy` and
`e:regularized_energy:monotonicity`, snapshot `received-2026-10-23`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem norm_sq_div_lt_half_iff (a x : E) {r : ℝ} (hr : 0 < r) :
    ‖x - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 ↔ x ∈ Metric.ball a r := by
  rw [Metric.mem_ball, dist_eq_norm, div_lt_iff₀ (by positivity : 0 < 2 * r ^ 2)]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - a)]

private theorem integral_mul_radial_indicator {e : E → ℝ} (a : E)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    (∫ x in Ω, e x * (if ‖x - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 then (-2 : ℝ) else 0)) =
      -2 * ∫ x in Metric.ball a r, e x := by
  have hfun : (fun x => e x *
      (if ‖x - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 then (-2 : ℝ) else 0)) =
      (fun x => -2 * (Metric.ball a r).indicator e x) := by
    funext x
    split_ifs with hq
    · rw [Set.indicator_of_mem ((norm_sq_div_lt_half_iff a x hr).mp hq)]
      ring
    · rw [Set.indicator_of_notMem (fun hx => hq ((norm_sq_div_lt_half_iff a x hr).mpr hx))]
      ring
  rw [hfun, integral_const_mul, integral_indicator measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hball]

/-- The stationary radial identity for the truncated linear profile, justified by smooth limits. -/
theorem IsDomainStationary.integral_regularized_virial
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    ((d : ℝ) - 2) * (∫ x in Ω, weakEnergyDensity hu x *
        max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0) -
      2 * (r ^ 2)⁻¹ * (∫ x in Metric.ball a r, weakEnergyDensity hu x * ‖x - a‖ ^ 2) +
      4 * (r ^ 2)⁻¹ * (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) = 0 := by
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q : E → ℝ := fun x => ‖x - a‖ ^ 2 / (2 * r ^ 2)
  have hq : AEStronglyMeasurable q (volume.restrict Ω) := by unfold q; fun_prop
  have hq₀ : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ q x :=
    Eventually.of_forall fun x => by unfold q; positivity
  have hI := Real.tendsto_integral_smoothTruncatedLinear
    (integrable_weakEnergyDensity hu) hq hq₀ hε hlim
  have heK : IntegrableOn (fun x => weakEnergyDensity hu x * ‖x - a‖ ^ 2) Ω :=
    (integrable_weakEnergyDensity hu).mul_continuousOn_of_subset
      (by fun_prop : ContinuousOn (fun x : E => ‖x - a‖ ^ 2) (closure Ω))
      hΩ hΩb.isCompact_closure subset_closure
  have hK := Real.tendsto_integral_deriv_smoothTruncatedLinear heK hq hε hlim
  have hJ := Real.tendsto_integral_deriv_smoothTruncatedLinear
    (memLp_weakDifferential_apply_sub hu hΩb a).norm.integrable_sq hq hε hlim
  change Tendsto _ _ (𝓝 (∫ x in Ω, weakEnergyDensity hu x * ‖x - a‖ ^ 2 *
    (if ‖x - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 then -2 else 0))) at hK
  rw [integral_mul_radial_indicator a hr hball] at hK
  change Tendsto _ _ (𝓝 (∫ x in Ω, ‖weakDifferential hu x (x - a)‖ ^ 2 *
    (if ‖x - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 then -2 else 0))) at hJ
  rw [integral_mul_radial_indicator a hr hball] at hJ
  have hz (j : ℕ) :
      ((d : ℝ) - 2) * (∫ x in Ω, weakEnergyDensity hu x * Real.smoothTruncatedLinear (ε j) (q x)) +
        (r ^ 2)⁻¹ * (∫ x in Ω, weakEnergyDensity hu x * ‖x - a‖ ^ 2 *
          deriv (Real.smoothTruncatedLinear (ε j)) (q x)) -
        (2 * (r ^ 2)⁻¹) * (∫ x in Ω, ‖weakDifferential hu x (x - a)‖ ^ 2 *
          deriv (Real.smoothTruncatedLinear (ε j)) (q x)) = 0 := by
    have hKcomm : (∫ x in Ω, weakEnergyDensity hu x * ‖x - a‖ ^ 2 *
        deriv (Real.smoothTruncatedLinear (ε j)) (q x)) =
        ∫ x in Ω, weakEnergyDensity hu x * deriv (Real.smoothTruncatedLinear (ε j)) (q x) *
          ‖x - a‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x => mul_right_comm _ _ _)
    have hJcomm : (∫ x in Ω, ‖weakDifferential hu x (x - a)‖ ^ 2 *
        deriv (Real.smoothTruncatedLinear (ε j)) (q x)) =
        ∫ x in Ω, deriv (Real.smoothTruncatedLinear (ε j)) (q x) *
          ‖weakDifferential hu x (x - a)‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hKcomm, hJcomm]
    exact h.integral_radial_virial hΩ hΩb (Real.contDiff_smoothTruncatedLinear (ε j))
      (Real.smoothTruncatedLinear_support_lt (hε j)) a hr hball
  have hL := ((hI.const_mul ((d : ℝ) - 2)).add (hK.const_mul (r ^ 2)⁻¹)).sub
    (hJ.const_mul (2 * (r ^ 2)⁻¹))
  have hzero : Tendsto (fun j =>
      ((d : ℝ) - 2) * (∫ x in Ω, weakEnergyDensity hu x * Real.smoothTruncatedLinear (ε j) (q x)) +
        (r ^ 2)⁻¹ * (∫ x in Ω, weakEnergyDensity hu x * ‖x - a‖ ^ 2 *
          deriv (Real.smoothTruncatedLinear (ε j)) (q x)) -
        (2 * (r ^ 2)⁻¹) * (∫ x in Ω, ‖weakDifferential hu x (x - a)‖ ^ 2 *
          deriv (Real.smoothTruncatedLinear (ε j)) (q x))) atTop (𝓝 0) := by
    simpa only [hz] using tendsto_const_nhds (x := (0 : ℝ))
  have heq := tendsto_nhds_unique hL hzero
  change ((d : ℝ) - 2) * _ + (r ^ 2)⁻¹ * (-2 * _) -
    (2 * (r ^ 2)⁻¹) * (-2 * _) = 0 at heq
  nlinarith only [heq]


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


private theorem ae_norm_sq_div_ne_half (a : E) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂volume.restrict Ω, ‖x - a‖ ^ 2 / (2 * r ^ 2) ≠ 1 / 2 := by
  have hs := measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere_of_ne_zero (volume : Measure E) a hr.ne')
  filter_upwards [ae_restrict_of_ae hs] with x hx
  intro he
  apply hx
  rw [Metric.mem_sphere, dist_eq_norm]
  have he' := (div_eq_iff (by positivity : 2 * r ^ 2 ≠ 0)).mp he
  nlinarith [norm_nonneg (x - a)]

private theorem hasDerivAt_integral_regularized_weakEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    HasDerivAt (fun s : ℝ => ∫ x in Ω, weakEnergyDensity hu x *
      max (1 - 2 * (‖x - a‖ ^ 2 / (2 * s ^ 2))) 0)
      (2 / r ^ 3 * ∫ x in Metric.ball a r, weakEnergyDensity hu x * ‖x - a‖ ^ 2) r := by
  obtain ⟨Q, hQ⟩ := ae_norm_sub_sq_le hΩ hΩb a
  let φ' : E → ℝ := fun x => if ‖x - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 then -2 else 0
  have hm : AEStronglyMeasurable φ' (volume.restrict Ω) := by
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hd : ∀ᵐ x ∂volume.restrict Ω,
      HasDerivAt (fun t : ℝ => max (1 - 2 * t) 0) (φ' x)
        ((2 * r ^ 2)⁻¹ * ‖x - a‖ ^ 2) := by
    filter_upwards [ae_norm_sq_div_ne_half (Ω := Ω) a hr] with x hx
    simpa only [φ', div_eq_mul_inv, mul_comm] using Real.hasDerivAt_truncatedLinear hx
  have hI := hasDerivAt_integral_mul_comp_smul_of_lipschitz
    (integrable_weakEnergyDensity hu) (q := fun x => ‖x - a‖ ^ 2)
    (by fun_prop) hQ Real.lipschitzWith_truncatedLinear hm ((2 * r ^ 2)⁻¹) hd
  have h := hI.comp r (hasDerivAt_inv_two_mul_sq hr.ne')
  have hcomm : (∫ x in Ω, weakEnergyDensity hu x * φ' x * ‖x - a‖ ^ 2) =
      ∫ x in Ω, weakEnergyDensity hu x * ‖x - a‖ ^ 2 * φ' x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_right_comm _ _ _)
  rw [hcomm, integral_mul_radial_indicator a hr hball] at h
  convert! h using 1
  · funext s
    simp only [Function.comp_def, div_eq_mul_inv, mul_comm]
  · ring

/-- The regularized scale-invariant energy with profile `(1 - 2t)₊`. -/
def regularizedDirichletEnergy (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a : E) (r : ℝ) : ℝ :=
  weightedDirichletEnergy hu (fun t => max (1 - 2 * t) 0) a r

/-- The regularized energy is nonnegative at every nonnegative radius. -/
theorem regularizedDirichletEnergy_nonneg
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (a : E)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ regularizedDirichletEnergy hu a r := by
  unfold regularizedDirichletEnergy weightedDirichletEnergy
  apply mul_nonneg (Real.rpow_nonneg hr _)
  exact integral_nonneg fun x => mul_nonneg (weakEnergyDensity_nonneg hu x) (le_max_right _ _)

/-- The exact regularized radial derivative, obtained from genuine domain stationarity. -/
theorem IsDomainStationary.hasDerivAt_regularizedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    HasDerivAt (regularizedDirichletEnergy hu a)
      (4 * r ^ (2 - (d : ℝ)) / r ^ 3 *
        ∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) r := by
  have hI := hasDerivAt_integral_regularized_weakEnergy hu hΩ hΩb a hr hball
  have hp := Real.hasDerivAt_rpow_const (p := 2 - (d : ℝ)) (Or.inl hr.ne')
  have hprod := hp.mul hI
  change HasDerivAt (regularizedDirichletEnergy hu a) _ r at hprod
  have hrad := h.integral_regularized_virial hΩ hΩb a hr hball
  have halg : ((2 - (d : ℝ)) * r ^ 2) * (∫ x in Ω, weakEnergyDensity hu x *
        max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0) +
      2 * (∫ x in Metric.ball a r, weakEnergyDensity hu x * ‖x - a‖ ^ 2) =
      4 * (∫ x in Metric.ball a r, ‖weakDifferential hu x (x - a)‖ ^ 2) := by
    field_simp [hr.ne'] at hrad ⊢
    nlinarith only [hrad]
  apply hprod.congr_deriv
  rw [Real.rpow_sub hr (2 - (d : ℝ)) 1, Real.rpow_one]
  have hf : ((2 - (d : ℝ)) * (r ^ (2 - (d : ℝ)) / r)) *
      (∫ x in Ω, weakEnergyDensity hu x * max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0) +
      r ^ (2 - (d : ℝ)) * (2 / r ^ 3 *
        ∫ x in Metric.ball a r, weakEnergyDensity hu x * ‖x - a‖ ^ 2) =
      r ^ (2 - (d : ℝ)) / r ^ 3 *
        (((2 - (d : ℝ)) * r ^ 2) * (∫ x in Ω, weakEnergyDensity hu x *
          max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0) +
        2 * (∫ x in Metric.ball a r, weakEnergyDensity hu x * ‖x - a‖ ^ 2)) := by
    field_simp [hr.ne']
  rw [hf, halg]
  ring



/-- The positive-part definition equals the manuscript's integral over the open ball. -/
theorem regularizedDirichletEnergy_eq_integral_ball
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (hΩ : MeasurableSet Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    regularizedDirichletEnergy hu a r = r ^ (2 - (d : ℝ)) *
      ∫ x in Metric.ball a r, (1 - ‖x - a‖ ^ 2 / r ^ 2) * weakEnergyDensity hu x := by
  unfold regularizedDirichletEnergy weightedDirichletEnergy
  congr 1
  have hb : (∫ x in Ω, weakEnergyDensity hu x *
      max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0) =
      ∫ x in Metric.ball a r, weakEnergyDensity hu x *
        max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hball
    intro x hx
    have hh : 1 / 2 ≤ ‖x - a‖ ^ 2 / (2 * r ^ 2) :=
      le_of_not_gt (fun hq => hx.2 ((norm_sq_div_lt_half_iff a x hr).mp hq))
    rw [max_eq_right (by linarith), mul_zero]
  rw [hb]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  have hh := (norm_sq_div_lt_half_iff a x hr).mpr hx
  dsimp only
  rw [max_eq_left (by linarith)]
  field_simp

/-- Restricting the domain does not change regularized energy on a retained radius ball. -/
theorem regularizedDirichletEnergy_restrict (hΩ : MeasurableSet Ω)
    {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ U) :
    regularizedDirichletEnergy (fun j => MemW1pWitness.restrict hU hUΩ (hu j)) a r =
      regularizedDirichletEnergy hu a r := by
  rw [regularizedDirichletEnergy_eq_integral_ball _ hU.measurableSet a hr hball,
    regularizedDirichletEnergy_eq_integral_ball hu hΩ a hr (hball.trans hUΩ)]
  rfl

/-- The regularized radial identity in the book's normalization. -/
theorem IsDomainStationary.mul_deriv_regularizedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    r * deriv (regularizedDirichletEnergy hu a) r =
      4 * r ^ (2 - (d : ℝ)) * ∫ x in Metric.ball a r,
        ‖weakDifferential hu x (r⁻¹ • (x - a))‖ ^ 2 := by
  rw [(h.hasDerivAt_regularizedDirichletEnergy hΩ hΩb a hr hball).deriv]
  have hint (x : E) : ‖weakDifferential hu x (r⁻¹ • (x - a))‖ ^ 2 =
      (r ^ 2)⁻¹ * ‖weakDifferential hu x (x - a)‖ ^ 2 := by
    simp only [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  simp_rw [hint]
  rw [integral_const_mul]
  field_simp [hr.ne']

/-- Regularized energy is nondecreasing throughout every admissible interval of positive radii. -/
theorem IsDomainStationary.monotoneOn_regularizedDirichletEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {R : ℝ} (hball : Metric.ball a R ⊆ Ω) :
    MonotoneOn (regularizedDirichletEnergy hu a) (Ioc 0 R) := by
  have hder (r : ℝ) (hr : r ∈ Ioc 0 R) :=
    h.hasDerivAt_regularizedDirichletEnergy hΩ hΩb a hr.1
      ((Metric.ball_subset_ball hr.2).trans hball)
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 R)
    (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [(hder r (interior_subset hr)).deriv]
  apply mul_nonneg
  · have hrpos : 0 < r := (interior_subset hr).1
    positivity
  · exact integral_nonneg fun x => sq_nonneg _

end DeGiorgi
end
