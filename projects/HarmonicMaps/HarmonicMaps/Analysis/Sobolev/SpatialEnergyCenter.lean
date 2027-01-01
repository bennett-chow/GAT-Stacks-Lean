/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.LipschitzSpatialEnergy
import HarmonicMaps.MeasureTheory.TranslatedWeightedIntegral

/-!
# Spatial change of weighted Dirichlet energy

Translation differentiability is justified for actual Lipschitz profiles by
Rademacher and dominated convergence. The stationary identity uses derivatives
of the test profile, without differentiating the weak map's L¹ energy density.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `thm: spatial ROC weighted energy`,
snapshot `received-2026-10-23`.
-/
open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem integrable_energy_fderiv_profile
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (a : E) (r : ℝ) :
    IntegrableOn (fun y => weakEnergyDensity hu y • fderiv ℝ φ (r⁻¹ • (y - a))) Ω := by
  refine ((integrable_weakEnergyDensity hu).norm.mul_const C).mono'
    ((integrable_weakEnergyDensity hu).aestronglyMeasurable.smul
      (((measurable_fderiv ℝ φ).comp (by fun_prop)).aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hφ) (norm_nonneg _)

/-- The weighted energy is Fréchet differentiable at every center for a Lipschitz profile.
This is a nonstationary statement and needs no compact-support hypothesis. -/
theorem hasFDerivAt_spatialWeightedDirichletEnergy_center
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (a : E) (r : ℝ) :
    HasFDerivAt (fun x => spatialWeightedDirichletEnergy hu φ x r)
      ((-r ^ (2 - (d : ℝ)) / r) •
        ∫ y in Ω, weakEnergyDensity hu y • fderiv ℝ φ (r⁻¹ • (y - a))) a := by
  let ψ : E → ℝ := fun z => φ (r⁻¹ • z)
  have hψ : LipschitzWith (C * ‖r⁻¹‖₊) ψ := hφ.comp (lipschitzWith_smul r⁻¹)
  have hh := hasFDerivAt_integral_mul_comp_sub_of_lipschitz
    (integrable_weakEnergyDensity hu) hΩ hΩb hψ a
  have hd := hh.2.const_smul (r ^ (2 - (d : ℝ)))
  change HasFDerivAt (fun x => spatialWeightedDirichletEnergy hu φ x r) _ a at hd
  convert! hd using 1
  ext v
  simp only [smul_apply]
  rw [ContinuousLinearMap.integral_apply (integrable_energy_fderiv_profile hu hφ a r),
    ContinuousLinearMap.integral_apply hh.1]
  simp only [ψ, fderiv_comp_smul, smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

/-- At a fixed positive radius, the spatial energy test is globally Lipschitz in its center.
This bound only uses the profile's Lipschitz constant and the total energy. -/
theorem lipschitzWith_spatialWeightedDirichletEnergy_center
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (r ^ (2 - (d : ℝ)) / r * C *
      ∫ y in Ω, weakEnergyDensity hu y))
      (fun x => spatialWeightedDirichletEnergy hu φ x r) := by
  have he0 : 0 ≤ ∫ y in Ω, weakEnergyDensity hu y := integral_nonneg (weakEnergyDensity_nonneg hu)
  have hp0 := Real.rpow_nonneg hr.le (2 - (d : ℝ))
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun a => (hasFDerivAt_spatialWeightedDirichletEnergy_center hu hΩ hΩb hφ a r).differentiableAt)
  intro a
  have hI := integrable_energy_fderiv_profile hu hφ a r
  have hbound : ‖∫ y in Ω, weakEnergyDensity hu y • fderiv ℝ φ (r⁻¹ • (y - a))‖ ≤
      C * ∫ y in Ω, weakEnergyDensity hu y := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    apply integral_mono hI.norm ((integrable_weakEnergyDensity hu).const_mul C)
    intro y
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (weakEnergyDensity_nonneg hu y)]
    calc
      _ ≤ weakEnergyDensity hu y * C := mul_le_mul_of_nonneg_left
        (norm_fderiv_le_of_lipschitz ℝ hφ) (weakEnergyDensity_nonneg hu y)
      _ = _ := mul_comm _ _
  change ‖fderiv ℝ (fun x => spatialWeightedDirichletEnergy hu φ x r) a‖ ≤
    (Real.toNNReal (r ^ (2 - (d : ℝ)) / r * C * ∫ y in Ω, weakEnergyDensity hu y) : ℝ)
  rw [Real.coe_toNNReal _ (by positivity),
    (hasFDerivAt_spatialWeightedDirichletEnergy_center hu hΩ hΩb hφ a r).fderiv,
    norm_smul, norm_div, norm_neg, Real.norm_of_nonneg hp0, Real.norm_of_nonneg hr.le]
  calc
    _ ≤ r ^ (2 - (d : ℝ)) / r * (C * ∫ y in Ω, weakEnergyDensity hu y) := by gcongr
    _ = _ := by ring

/-- The stationary spatial derivative in any direction is an actual weak directional-energy
pairing. The profile is Lipschitz and the source map is only H¹. -/
theorem IsDomainStationary.fderiv_spatialWeightedDirichletEnergy_center_apply
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a v : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    fderiv ℝ (fun x => spatialWeightedDirichletEnergy hu φ x r) a v =
      -2 * r ^ (2 - (d : ℝ)) / r * ∫ y in Ω,
        inner ℝ (weakDifferential hu y (gradient φ (r⁻¹ • (y - a))))
          (weakDifferential hu y v) := by
  let η : E → ℝ := fun y => φ (r⁻¹ • (y - a))
  have ht : LipschitzWith 1 (fun y : E => y - a) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
  have hη : LipschitzWith (C * ‖r⁻¹‖₊) η := by
    simpa only [η, Function.comp_def, mul_one] using! hφ.comp ((lipschitzWith_smul r⁻¹).comp ht)
  have hv := h.integral_directional_energy_of_lipschitz hΩ hη
    (hφc.comp_inv_smul_sub a hr.ne')
    ((tsupport_comp_inv_smul_sub_subset_ball hφs a hr).trans hball) v
  have hG (y : E) : gradient η y = r⁻¹ • gradient φ (r⁻¹ • (y - a)) :=
    gradient_comp_smul_sub φ a y r⁻¹
  have hD (y : E) : fderiv ℝ η y v = r⁻¹ * fderiv ℝ φ (r⁻¹ • (y - a)) v := by
    rw [← inner_gradient_left, hG, real_inner_smul_left, inner_gradient_left]
  have he (y : E) : weakEnergyDensity hu y *
      (r⁻¹ * fderiv ℝ φ (r⁻¹ • (y - a)) v) =
      r⁻¹ * (weakEnergyDensity hu y * fderiv ℝ φ (r⁻¹ • (y - a)) v) := by ring
  simp_rw [hD, hG, map_smul, real_inner_smul_left, he] at hv
  rw [integral_const_mul, integral_const_mul] at hv
  have hi : (∫ y in Ω, weakEnergyDensity hu y * fderiv ℝ φ (r⁻¹ • (y - a)) v) =
      2 * ∫ y in Ω, inner ℝ (weakDifferential hu y (gradient φ (r⁻¹ • (y - a))))
        (weakDifferential hu y v) := by
    field_simp [hr.ne'] at hv
    simpa only [one_div] using hv
  rw [(hasFDerivAt_spatialWeightedDirichletEnergy_center hu hΩ.measurableSet hΩb hφ a r).fderiv,
    smul_apply, ContinuousLinearMap.integral_apply (integrable_energy_fderiv_profile hu hφ a r)]
  simp only [smul_apply, smul_eq_mul]
  rw [hi]
  ring

/-- The spatial derivative is bounded by the geometric mean of the local energy and the
energy in the chosen direction, with exact constant two. -/
theorem IsDomainStationary.norm_fderiv_spatialWeightedDirichletEnergy_center_apply_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ᵐ y ∂volume, ‖gradient φ y‖ ≤ L) (a v : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Ω) :
    ‖fderiv ℝ (fun x => spatialWeightedDirichletEnergy hu φ x r) a v‖ ≤
      2 * L / r * Real.sqrt (scaledDirichletEnergy hu a r) *
        Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Metric.ball a r,
          ‖weakDifferential hu y v‖ ^ 2) := by
  have hmap : Measure.QuasiMeasurePreserving (fun y : E => r⁻¹ • (y - a)) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero hr.ne')).comp
        (measurePreserving_add_right volume (-a)).quasiMeasurePreserving
  have hW : MemLp (fun y => weakDifferential hu y v) 2
      (volume.restrict (Metric.ball a r)) := by
    simpa only [weakDifferential_restrict] using memLp_weakDifferential_apply
      (fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j)) v
  have hcs := sq_integral_spatial_pairing_le hu hΩ.measurableSet hφs a hr hball
    (ae_mono Measure.restrict_le_self (hmap.ae hL)) hW
  obtain ⟨y, hy⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ y)).trans hy
  have hE := scaledDirichletEnergy_nonneg hu a hr.le
  have hJ : 0 ≤ r ^ (2 - (d : ℝ)) * ∫ y in Metric.ball a r,
      ‖weakDifferential hu y v‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ => sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [h.fderiv_spatialWeightedDirichletEnergy_center_apply hΩ hΩb hφ hφc hφs a v hr hball]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt hE, Real.sq_sqrt hJ]
  unfold scaledDirichletEnergy
  field_simp [hr.ne']
  simp only [one_div]
  exact hcs

/-- The total-energy version requires a unit ball at the center and radius at most one. -/
theorem
  IsDomainStationary.norm_fderiv_spatialWeightedDirichletEnergy_center_apply_le_of_energy_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L Λ : ℝ}
    (hL : ∀ᵐ y ∂volume, ‖gradient φ y‖ ≤ L)
    (hΛ : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    (a v : E) (hball : Metric.ball a 1 ⊆ Ω) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖fderiv ℝ (fun x => spatialWeightedDirichletEnergy hu φ x r) a v‖ ≤
      2 * L / r * Real.sqrt Λ * Real.sqrt (r ^ (2 - (d : ℝ)) *
        ∫ y in Metric.ball a r, ‖weakDifferential hu y v‖ ^ 2) := by
  obtain ⟨y, hy⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ y)).trans hy
  apply (h.norm_fderiv_spatialWeightedDirichletEnergy_center_apply_le
    hΩ hΩb hφ hφc hφs hL a v hr ((Metric.ball_subset_ball hr1).trans hball)).trans
  gcongr
  exact (h.scaledDirichletEnergy_le_total_energy hΩ.measurableSet a hball hr hr1).trans hΛ

/-- Comparison of weighted energies at two centers along an admissible segment. The cost
uses the actual energy in the displacement direction on the domain. -/
theorem IsDomainStationary.norm_spatialWeightedDirichletEnergy_sub_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ᵐ y ∂volume, ‖gradient φ y‖ ≤ L) (a b : E) {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    ‖spatialWeightedDirichletEnergy hu φ b r - spatialWeightedDirichletEnergy hu φ a r‖ ≤
      2 * L / r * Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, ‖weakDifferential hu y (b - a)‖ ^ 2) := by
  obtain ⟨y, hy⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ y)).trans hy
  let F : ℝ → ℝ := fun t => spatialWeightedDirichletEnergy hu φ (a + t • (b - a)) r
  have hd (t : ℝ) : HasDerivAt F
      (fderiv ℝ (fun x => spatialWeightedDirichletEnergy hu φ x r) (a + t • (b - a))
        (b - a)) t := by
    have hh := hasFDerivAt_spatialWeightedDirichletEnergy_center hu hΩ.measurableSet hΩb
      hφ (a + t • (b - a)) r
    rw [← hh.fderiv] at hh
    simpa only [F, Function.comp_def, one_smul] using!
      hh.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (b - a)).const_add a)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv F t‖ ≤
      2 * L / r * Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, ‖weakDifferential hu y (b - a)‖ ^ 2) := by
    rw [(hd t).deriv]
    apply (h.norm_fderiv_spatialWeightedDirichletEnergy_center_apply_le
      hΩ hΩb hφ hφc hφs hL (a + t • (b - a)) (b - a) hr (hballs t ht)).trans
    unfold scaledDirichletEnergy
    have he := setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall fun x hx => hballs t ht hx)
    have hv := setIntegral_mono_set (memLp_weakDifferential_apply hu (b - a)).norm.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg ‖weakDifferential hu x (b - a)‖)
      (Eventually.of_forall fun x hx => hballs t ht hx)
    gcongr
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) hb (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [F, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero,
    norm_one, mul_one] using hh

end DeGiorgi
