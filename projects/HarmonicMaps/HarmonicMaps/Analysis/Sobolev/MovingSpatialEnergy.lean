/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.LipschitzSpatialEnergy
import HarmonicMaps.Analysis.Sobolev.RegularizedSpatialEnergy

/-!
# Spatially weighted energy with radially moving centers

The center moves as r • a, so the translated profile is φ(y - a), with support
in the ball of radius two when φ is supported in the unit ball and ‖a‖ ≤ 1.
A truncated quadratic profile also compares regularized energies at arbitrary
simultaneously contracted centers and radii, retaining the actual closed
support window and the radial energy about the contraction base. A fixed-scale
comparison combines this with monotonicity and spatial continuity; it is the
analytic input for Chapter9, `l:annular_decomp:radial_center_gap` (working v60).

Source: Chow--Jiang--Naber, `Chapter4.tex`, `c:radial_weighted_estimate`,
snapshot `received-2026-10-23`.
-/
open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Moving the center radially translates the profile with a minus sign. -/
theorem spatialWeightedDirichletEnergy_smul_center_eq
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (φ : E → ℝ) (a : E)
    {r : ℝ} (hr : r ≠ 0) :
    spatialWeightedDirichletEnergy hu φ (r • a) r =
      spatialWeightedDirichletEnergy hu (fun y => φ (y - a)) 0 r := by
  unfold spatialWeightedDirichletEnergy
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- The exact derivative along simultaneous radial dilation of the scale and center. -/
theorem IsDomainStationary.hasDerivAt_spatialWeightedDirichletEnergy_smul_center
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a : E) (ha : ‖a‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasDerivAt (fun t => spatialWeightedDirichletEnergy hu φ (t • a) t)
      (-2 * r ^ (-(d : ℝ)) * ∫ y in Ω,
        inner ℝ (weakDifferential hu y (gradient φ (r⁻¹ • y - a)))
          (weakDifferential hu y y)) r := by
  let ψ : E → ℝ := fun y => φ (y - a)
  have ht : LipschitzWith 1 (fun y : E => y - a) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
  have hψ : LipschitzWith C ψ := by
    simpa only [ψ, Function.comp_def, mul_one] using hφ.comp ht
  have hψc : HasCompactSupport ψ := by
    simpa only [inv_one, one_smul] using hφc.comp_inv_smul_sub a one_ne_zero
  have hs : tsupport (fun y => ψ (r⁻¹ • (y - 0))) ⊆ Ω := by
    have heq : (fun y => ψ (r⁻¹ • (y - 0))) =
        fun y => φ (r⁻¹ • (y - r • a)) := by
      funext y
      simp only [ψ, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [heq]
    apply (tsupport_comp_inv_smul_sub_subset_ball hφs (r • a) hr).trans
    apply (Metric.ball_subset_ball' (y := (0 : E)) ?_).trans hball
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hd := h.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz_of_tsupport
    hΩ hΩb hψ hψc 0 hr hs
  have heq : (fun t => spatialWeightedDirichletEnergy hu φ (t • a) t) =ᶠ[𝓝 r]
      spatialWeightedDirichletEnergy hu ψ 0 := by
    filter_upwards [eventually_ne_nhds hr.ne'] with t ht
    exact spatialWeightedDirichletEnergy_smul_center_eq hu φ a ht
  have hg (y : E) : gradient ψ y = gradient φ (y - a) := by
    simpa only [one_smul] using gradient_comp_smul_sub φ a y 1
  have hp : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
    rw [show 2 - (d : ℝ) = 2 + -(d : ℝ) by ring, Real.rpow_add hr, Real.rpow_two]
  convert hd.congr_of_eventuallyEq heq using 1
  simp only [sub_zero, hg, hp]
  field_simp [hr.ne']

private theorem norm_integral_weakDifferential_inner_radial_le
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hΩb : Bornology.IsBounded Ω) (a : E) (V : E → E)
    (hVm : Measurable V) {L : ℝ} (hL0 : 0 ≤ L)
    (hV : ∀ᵐ y ∂volume.restrict Ω, ‖V y‖ ≤ L) :
    ‖∫ y in Ω, inner ℝ (weakDifferential hu y (V y))
        (weakDifferential hu y (y - a))‖ ≤
      L * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
  have hA := memLp_weakDifferential_apply_of_memLp_top hu
    (memLp_top_of_bound hVm.aestronglyMeasurable L hV)
  have hB := memLp_weakDifferential_apply_sub hu hΩb a
  have hE : (∫ y in Ω, ‖weakDifferential hu y (V y)‖ ^ 2) ≤
      L ^ 2 * ∫ y in Ω, weakEnergyDensity hu y := by
    rw [← integral_const_mul]
    apply integral_mono_ae hA.norm.integrable_sq ((integrable_weakEnergyDensity hu).const_mul _)
    filter_upwards [hV] with y hy
    calc
      _ ≤ weakEnergyDensity hu y * ‖V y‖ ^ 2 := norm_weakDifferential_apply_sq_le hu y (V y)
      _ ≤ weakEnergyDensity hu y * L ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hy 2) (weakEnergyDensity_nonneg hu y)
      _ = _ := by ring
  have hcs := (sq_integral_inner_le hA hB).trans
    (mul_le_mul_of_nonneg_right hE (integral_nonneg fun y => sq_nonneg _))
  have he0 : 0 ≤ ∫ y in Ω, weakEnergyDensity hu y := integral_nonneg (weakEnergyDensity_nonneg hu)
  have hk0 : 0 ≤ ∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2 :=
    integral_nonneg fun y => sq_nonneg _
  have hb : ‖∫ y in Ω, inner ℝ (weakDifferential hu y (V y))
        (weakDifferential hu y (y - a))‖ ≤
      L * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt he0, Real.sq_sqrt hk0,
      mul_assoc] using hcs
  exact hb

/-- Radial moving-center change is controlled by the actual radial derivative on the domain. -/
theorem IsDomainStationary.norm_deriv_spatialWeightedDirichletEnergy_smul_center_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ᵐ x ∂volume, ‖gradient φ x‖ ≤ L) (a : E) (ha : ‖a‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖deriv (fun t => spatialWeightedDirichletEnergy hu φ (t • a) t) r‖ ≤
      2 * r ^ (-(d : ℝ)) * L * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Ω, ‖weakDifferential hu y y‖ ^ 2) := by
  let V : E → E := fun y => gradient φ (r⁻¹ • y - a)
  have hmap : Measure.QuasiMeasurePreserving (fun y : E => r⁻¹ • y - a) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right volume (-a)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero hr.ne'))
  have hV : ∀ᵐ y ∂volume.restrict Ω, ‖V y‖ ≤ L :=
    ae_mono Measure.restrict_le_self (hmap.ae hL)
  have hVm : Measurable V := by
    unfold V gradient
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ φ).comp (by fun_prop))
  obtain ⟨y, hy⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ y)).trans hy
  have hb : ‖∫ y in Ω, inner ℝ (weakDifferential hu y (V y))
        (weakDifferential hu y y)‖ ≤
      L * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Ω, ‖weakDifferential hu y y‖ ^ 2) := by
    simpa only [sub_zero] using
      norm_integral_weakDifferential_inner_radial_le hu hΩb 0 V hVm hL0 hV
  rw [(h.hasDerivAt_spatialWeightedDirichletEnergy_smul_center
    hΩ hΩb hball hφ hφc hφs a ha hr hr1).deriv, norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  norm_num only [norm_neg, Real.norm_ofNat]
  change 2 * r ^ (-(d : ℝ)) * ‖∫ y in Ω,
    inner ℝ (weakDifferential hu y (V y)) (weakDifferential hu y y)‖ ≤ _
  calc
    _ ≤ 2 * r ^ (-(d : ℝ)) *
        (L * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Ω, ‖weakDifferential hu y y‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- Quantitative comparison along radial movement of the center, with the exact support window. -/
theorem IsDomainStationary.norm_spatialWeightedDirichletEnergy_sub_smul_center_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {L : ℝ}
    (hL : ∀ᵐ x ∂volume, ‖gradient φ x‖ ≤ L) (a : E) (ha : ‖a‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖spatialWeightedDirichletEnergy hu φ a 1 -
        spatialWeightedDirichletEnergy hu φ (r • a) r‖ ≤
      2 * r ^ (-(d : ℝ)) * L * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Ω, ‖weakDifferential hu y y‖ ^ 2) * (1 - r) := by
  obtain ⟨y, hy⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ y)).trans hy
  have hd (t : ℝ) (ht : t ∈ Icc r 1) :=
    h.hasDerivAt_spatialWeightedDirichletEnergy_smul_center
      hΩ hΩb hball hφ hφc hφs a ha (hr.trans_le ht.1) ht.2
  have hb (t : ℝ) (ht : t ∈ Icc r 1) :
      ‖deriv (fun t => spatialWeightedDirichletEnergy hu φ (t • a) t) t‖ ≤
        2 * r ^ (-(d : ℝ)) * L * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Ω, ‖weakDifferential hu y y‖ ^ 2) := by
    apply (h.norm_deriv_spatialWeightedDirichletEnergy_smul_center_le
      hΩ hΩb hball hφ hφc hφs hL a ha (hr.trans_le ht.1) ht.2).trans
    have hp : t ^ (-(d : ℝ)) ≤ r ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr ht.1 (neg_nonpos.mpr (Nat.cast_nonneg d))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hL0)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hb (convex_Icc r 1)
    (left_mem_Icc.mpr hr1) (right_mem_Icc.mpr hr1)
  simpa only [one_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1)] using hh

/-- Vanishing weak radial derivative gives exact local homogeneity of the energy tests. -/
theorem
  IsDomainStationary.spatialWeightedDirichletEnergy_eq_smul_center_of_radial_ae_eq_zero
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    (hrad : ∀ᵐ y ∂volume.restrict Ω, weakDifferential hu y y = 0)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a : E) (ha : ‖a‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    spatialWeightedDirichletEnergy hu φ a 1 =
      spatialWeightedDirichletEnergy hu φ (r • a) r := by
  have hL : ∀ᵐ y : E ∂volume, ‖gradient φ y‖ ≤ C := by
    apply Eventually.of_forall
    intro y
    unfold gradient
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  have hK : (∫ y in Ω, ‖weakDifferential hu y y‖ ^ 2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hrad] with y hy
    simp only [hy, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply]
  have hh := h.norm_spatialWeightedDirichletEnergy_sub_smul_center_le
    hΩ hΩb hball hφ hφc hφs hL a ha hr hr1
  rw [hK, Real.sqrt_zero, mul_zero, zero_mul] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

/-- A single radial-energy tolerance works for all target dimensions, maps, centers, and
Lipschitz profiles. This is the Euclidean energy-measure comparison in Chapter 4. -/
theorem exists_radial_energy_measure_comparison_tolerance (d : ℕ) (Λ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {n : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball 0 2)),
      IsDomainStationary hu →
      (∫ y in Metric.ball 0 2, weakEnergyDensity hu y) ≤ Λ →
      (⨍ y in Metric.ball 0 2, ‖weakDifferential hu y y‖ ^ 2) < δ →
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0}, LipschitzWith C φ →
      HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 1 →
      ∀ {L : ℝ}, (∀ᵐ y ∂volume, ‖gradient φ y‖ ≤ L) →
      ∀ a, ‖a‖ ≤ 1 → ∀ {r : ℝ}, ε ≤ r → r ≤ 1 →
      ‖spatialWeightedDirichletEnergy hu φ a 1 -
          spatialWeightedDirichletEnergy hu φ (r • a) r‖ ≤ ε * L := by
  let V : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 2)).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  let A : ℝ := 2 * ε ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt V
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let δ : ℝ := (ε / (A + 1)) ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro n u hu h hΛ hsmall φ C hφ hφc hφs L hL a ha r hεr hr1
  have hr : 0 < r := hε.trans_le hεr
  obtain ⟨y, hy⟩ := hL.exists
  have hL0 : 0 ≤ L := (norm_nonneg (gradient φ y)).trans hy
  have hK : (∫ y in Metric.ball 0 2, ‖weakDifferential hu y y‖ ^ 2) ≤ V * δ := by
    rw [setAverage_eq, smul_eq_mul] at hsmall
    exact ((inv_mul_lt_iff₀ hV).mp hsmall).le
  have hS : Real.sqrt (∫ y in Metric.ball 0 2, ‖weakDifferential hu y y‖ ^ 2) ≤
      Real.sqrt V * (ε / (A + 1)) := by
    apply (Real.sqrt_le_sqrt hK).trans_eq
    dsimp only [δ]
    rw [Real.sqrt_mul hV.le, Real.sqrt_sq (by positivity)]
  have hp : r ^ (-(d : ℝ)) ≤ ε ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hε hεr (neg_nonpos.mpr (Nat.cast_nonneg d))
  have he := Real.sqrt_le_sqrt hΛ
  have hn := h.norm_spatialWeightedDirichletEnergy_sub_smul_center_le
    Metric.isOpen_ball Metric.isBounded_ball (Subset.rfl) hφ hφc hφs hL a ha hr hr1
  apply hn.trans
  calc
    _ ≤ 2 * ε ^ (-(d : ℝ)) * L * Real.sqrt Λ *
        (Real.sqrt V * (ε / (A + 1))) * 1 := by
      gcongr 2 * ?_ * L * ?_ * ?_ * ?_
      linarith
    _ = L * (A * (ε / (A + 1))) := by dsimp only [A]; ring
    _ ≤ L * ε := by
      apply mul_le_mul_of_nonneg_left _ hL0
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < A + 1)).mpr
      nlinarith
    _ = ε * L := mul_comm _ _

private theorem IsDomainStationary.norm_deriv_spatialEnergy_le_of_tsupport
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (a : E) {r : ℝ} (hr : 0 < r)
    (hφs : tsupport (fun y => φ (r⁻¹ • (y - a))) ⊆ Ω) :
    ‖deriv (spatialWeightedDirichletEnergy hu φ a) r‖ ≤
      2 * r ^ (-(d : ℝ)) * C * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
  let V : E → E := fun y => gradient φ (r⁻¹ • (y - a))
  have hV : ∀ᵐ y ∂volume.restrict Ω, ‖V y‖ ≤ C := by
    apply Eventually.of_forall
    intro y
    unfold V gradient
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  have hVm : Measurable V := by
    unfold V gradient
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ φ).comp (by fun_prop))
  have hb := norm_integral_weakDifferential_inner_radial_le
    hu hΩb a V hVm C.coe_nonneg hV
  have hd := (h.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz_of_tsupport
    hΩ hΩb hφ hφc a hr hφs).deriv
  have hp : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
    rw [show 2 - (d : ℝ) = 2 + -(d : ℝ) by ring, Real.rpow_add hr, Real.rpow_two]
  rw [hd, hp]
  rw [show -2 * (r ^ 2 * r ^ (-(d : ℝ))) / r ^ 2 =
    -2 * r ^ (-(d : ℝ)) by field_simp [hr.ne']]
  rw [norm_mul, norm_mul, norm_neg, Real.norm_ofNat,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ (2 * r ^ (-(d : ℝ))) *
        (C * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2)) := by
      gcongr
    _ = _ := by ring

/-- Actual regularized energies at simultaneously contracted centers and radii differ
by the radial energy about the contraction base point. The stated closed-ball
window contains every moving compact support. -/
theorem IsDomainStationary.norm_regularizedDirichletEnergy_sub_contract_center_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (a b : E)
    {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (ht1 : t ≤ 1)
    (hwindow : Metric.closedBall a (‖b - a‖ + q) ⊆ Ω) :
    ‖regularizedDirichletEnergy hu b q -
        regularizedDirichletEnergy hu (a + t • (b - a)) (t * q)‖ ≤
      4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
        Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2) * (1 - t) := by
  let φ := quadraticBallCutoff (b - a) q
  let C : ℝ≥0 := ⟨2 / q, by positivity⟩
  have hφ : LipschitzWith C φ := lipschitzWith_quadraticBallCutoff (b - a) hq
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall (b - a) q).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_quadraticBallCutoff_subset_closedBall (b - a) hq)
  have hsupport (v : ℝ) (hv : v ∈ Icc t 1) :
      tsupport (fun y => φ (v⁻¹ • (y - a))) ⊆ Ω := by
    have hv0 : 0 < v := ht.trans_le hv.1
    intro y hy
    apply hwindow
    have hs := tsupport_quadraticBallCutoff_subset_closedBall (b - a) hq
      (tsupport_comp_subset_preimage φ (by fun_prop :
        Continuous (fun y : E => v⁻¹ • (y - a))) hy)
    rw [Metric.mem_closedBall, dist_eq_norm] at hs ⊢
    have hn : ‖v⁻¹ • (y - a)‖ ≤ ‖b - a‖ + q := by
      calc
        _ = ‖(v⁻¹ • (y - a) - (b - a)) + (b - a)‖ := by congr 1; abel
        _ ≤ ‖v⁻¹ • (y - a) - (b - a)‖ + ‖b - a‖ := norm_add_le _ _
        _ ≤ ‖b - a‖ + q := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le)] at hn
    exact ((inv_mul_le_iff₀ hv0).mp hn).trans
      ((mul_le_mul_of_nonneg_right hv.2 (add_nonneg (norm_nonneg _) hq.le)).trans_eq
        (one_mul _))
  have hdiff (v : ℝ) (hv : v ∈ Icc t 1) :
      DifferentiableAt ℝ (spatialWeightedDirichletEnergy hu φ a) v :=
    (h.hasDerivAt_spatialWeightedDirichletEnergy_of_lipschitz_of_tsupport
      hΩ hΩb hφ hφc a (ht.trans_le hv.1) (hsupport v hv)).differentiableAt
  have hbound (v : ℝ) (hv : v ∈ Icc t 1) :
      ‖deriv (spatialWeightedDirichletEnergy hu φ a) v‖ ≤
        2 * t ^ (-(d : ℝ)) * C * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
    apply (h.norm_deriv_spatialEnergy_le_of_tsupport hΩ hΩb hφ hφc a
      (ht.trans_le hv.1) (hsupport v hv)).trans
    have hp : v ^ (-(d : ℝ)) ≤ t ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht hv.1 (neg_nonpos.mpr (Nat.cast_nonneg d))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) C.coe_nonneg)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (convex_Icc t 1) (left_mem_Icc.mpr ht1) (right_mem_Icc.mpr ht1)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at hmean
  have h1 := regularizedDirichletEnergy_dilate_eq_quadratic_spatialEnergy hu a (b - a) hq
    (by norm_num : (0 : ℝ) < 1)
  have ha : a + (1 : ℝ) • (b - a) = b := by simp only [one_smul]; abel
  rw [ha, one_mul] at h1
  have htq := regularizedDirichletEnergy_dilate_eq_quadratic_spatialEnergy hu a (b - a) hq ht
  rw [h1, htq, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
  have hpow : q ^ (2 - (d : ℝ)) / q = q ^ (1 - (d : ℝ)) := by
    calc
      _ = q ^ (2 - (d : ℝ)) / q ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = q ^ ((2 - (d : ℝ)) - 1) := (Real.rpow_sub hq _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ ≤ q ^ (2 - (d : ℝ)) *
        (2 * t ^ (-(d : ℝ)) * C * Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2) * (1 - t)) :=
      mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hq.le _)
    _ = 4 * (q ^ (2 - (d : ℝ)) / q) * t ^ (-(d : ℝ)) *
        Real.sqrt (∫ y in Ω, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Ω, ‖weakDifferential hu y (y - a)‖ ^ 2) * (1 - t) := by
      rw [show (C : ℝ) = 2 / q from rfl]
      ring
    _ = _ := by rw [hpow]

open Metric

/-- Small radial energy about `a` makes its regularized energy nearly maximal
at nearby centers. The explicit margin keeps every moving support and every
monotonicity query inside the same actual source. -/
theorem IsDomainStationary.regularizedDirichletEnergy_le_center_add_radial_error
    {a : EuclideanSpace ℝ (Fin d)} {R A q : ℝ}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a R)}
    (h : IsDomainStationary hu) {z : EuclideanSpace ℝ (Fin d)}
    (hz : dist z a ≤ A) (hq : 0 < q) (hmargin : A + q < R)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    regularizedDirichletEnergy hu z q ≤ regularizedDirichletEnergy hu a q +
      2 * q ^ (1 - (d : ℝ)) * (∫ y in ball a R, weakEnergyDensity hu y) * t * A +
      4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
        Real.sqrt (∫ y in ball a R, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in ball a R, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
  let b := a + t • (z - a)
  let energy := ∫ y in ball a R, weakEnergyDensity hu y
  let radialEnergy := ∫ y in ball a R, ‖weakDifferential hu y (y - a)‖ ^ 2
  have hE : 0 ≤ energy := integral_nonneg (weakEnergyDensity_nonneg hu)
  have hA : 0 ≤ A := dist_nonneg.trans hz
  have hwindow : closedBall a (‖z - a‖ + q) ⊆ ball a R := by
    intro y hy
    have hzn : ‖z - a‖ ≤ A := by simpa only [dist_eq_norm] using hz
    exact (show dist y a ≤ ‖z - a‖ + q from hy).trans_lt (by linarith only [hzn, hmargin])
  have hcontract := h.norm_regularizedDirichletEnergy_sub_contract_center_le
    isOpen_ball isBounded_ball a z hq ht ht1 hwindow
  have hcontract' : regularizedDirichletEnergy hu z q -
      regularizedDirichletEnergy hu b (t * q) ≤
        4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) * Real.sqrt energy * Real.sqrt radialEnergy := by
    apply (le_abs_self _).trans
    have hc : |regularizedDirichletEnergy hu z q -
        regularizedDirichletEnergy hu b (t * q)| ≤
        (4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) * Real.sqrt energy * Real.sqrt radialEnergy) *
          (1 - t) := by
      simpa only [b, energy, radialEnergy, Real.norm_eq_abs] using hcontract
    apply hc.trans
    have hcoef : 0 ≤ 4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
        Real.sqrt energy * Real.sqrt radialEnergy := by
      positivity
    nlinarith only [mul_nonneg hcoef ht.le]
  have hba : dist b a = t * dist z a := by
    simp only [b, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
  have hbaA : dist b a ≤ A := by
    rw [hba]
    exact (mul_le_mul_of_nonneg_left hz ht.le).trans
      ((mul_le_mul_of_nonneg_right ht1 hA).trans_eq (one_mul _))
  have hball : ball b q ⊆ ball a R := by
    apply ball_subset_ball'
    linarith only [hbaA, hmargin]
  have htq : 0 < t * q := mul_pos ht hq
  have htqle : t * q ≤ q := (mul_le_mul_of_nonneg_right ht1 hq.le).trans_eq (one_mul q)
  have hmono := h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
    b hball ⟨htq, htqle⟩ ⟨hq, le_rfl⟩ htqle
  have hlip := lipschitzWith_regularizedDirichletEnergy_center hu
    measurableSet_ball isBounded_ball hq
  have hdiff := hlip.dist_le_mul b a
  have hdiff' : regularizedDirichletEnergy hu b q - regularizedDirichletEnergy hu a q ≤
      2 * q ^ (1 - (d : ℝ)) * energy * t * A := by
    apply (le_abs_self _).trans
    have hc : |regularizedDirichletEnergy hu b q - regularizedDirichletEnergy hu a q| ≤
        2 * q ^ (1 - (d : ℝ)) * energy * dist b a := by
      have hcoef : 0 ≤ 2 * q ^ (1 - (d : ℝ)) * energy := by positivity
      simpa only [energy, Real.dist_eq, Real.coe_toNNReal _ hcoef] using hdiff
    apply hc.trans
    rw [hba]
    have hp := mul_le_mul_of_nonneg_left hz
      (show 0 ≤ 2 * q ^ (1 - (d : ℝ)) * energy * t by positivity)
    nlinarith only [hp]
  change regularizedDirichletEnergy hu z q ≤ regularizedDirichletEnergy hu a q +
    2 * q ^ (1 - (d : ℝ)) * energy * t * A +
      4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) * Real.sqrt energy * Real.sqrt radialEnergy
  linarith only [hcontract', hmono, hdiff']

end DeGiorgi
