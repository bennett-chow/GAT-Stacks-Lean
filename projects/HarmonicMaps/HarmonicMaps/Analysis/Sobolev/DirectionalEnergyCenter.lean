/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DirectionalEnergyMeasure
import HarmonicMaps.QuantitativeStratification.EnergyMeasureSymmetry
import HarmonicMaps.MeasureTheory.RadialBallApproximation

/-!
# Actual directional energy limits at centers in a symmetry plane

Varying-target translation and the arbitrary-center radial limit give the
comparison while preserving the actual weak measures.
The actual source domain, stationary maps, energy measures and direction are
retained. The conclusion concerns radial profiles and open balls only, not
translation invariance of the directional measure on arbitrary sets.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology BoundedContinuousFunction CompactlySupported ContDiff
  RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem center_directional_radial_fderiv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x v : E) :
    fderiv ℝ (fun y : E => φ (‖y‖ ^ 2)) x v =
      2 * deriv φ (‖x‖ ^ 2) * inner ℝ x v := by
  have hh := ((hφ.differentiable (by simp)) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have he := congrArg (fun A : E →L[ℝ] ℝ => A v) hh.fderiv
  simpa only [Function.comp_def, smul_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_comm, mul_left_comm, mul_assoc] using he

private theorem integral_comp_sub_eq_of_varying_translation
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ)) (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)
      atTop (𝓝 0))
    {χ : E → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (a b : E) (hab : b - a ∈ L) {r : ℝ} (hr : 0 < r)
    (hχs : tsupport χ ⊆ ball 0 r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, ball (a + t • (b - a)) r ⊆ Ω) :
    (∫ y, χ (y - b) ∂(μ : Measure E)) =
      ∫ y, χ (y - a) ∂(μ : Measure E) := by
  let ψ (x : E) := χ (r • x)
  have hψ : Continuous ψ := hχ.comp (continuous_const_smul r)
  have hψc : HasCompactSupport ψ :=
    hχc.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')
  have hψs : tsupport ψ ⊆ ball 0 1 := by
    intro x hx
    have hh := hχs (tsupport_comp_subset_preimage χ
      (continuous_const_smul r) hx)
    have hn : r * ‖x‖ < r * 1 := by
      simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mul_one] using hh
    simpa only [mem_ball, dist_zero_right] using (mul_lt_mul_iff_right₀ hr).mp hn
  have he := energyMeasure_limit_translation_invariance_varying_target
    hus hs hΩ hΩb hμ L htan hψ hψc hψs a b hab hr hballs
  simpa only [ψ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using he

private theorem tendsto_radial_energy_at_center_of_tangential
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hΩb : Bornology.IsBounded Ω) (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)
      atTop (𝓝 0))
    (a b : E) (hab : b - a ∈ L)
    (hrad : Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y (y - a)‖ ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y (y - b)‖ ^ 2)
      atTop (𝓝 0) := by
  have hb (i : ℕ) : (∫ y in Ω, ‖weakDifferential (hus i) y (y - b)‖ ^ 2) ≤
      2 * (∫ y in Ω, ‖weakDifferential (hus i) y (y - a)‖ ^ 2) +
        (2 * ‖b - a‖ ^ 2) * ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add
        (((memLp_weakDifferential_apply_sub (hus i) hΩb a).norm.integrable_sq).const_mul 2)
        ((integrable_weakTangentialEnergyDensity (hus i) L).const_mul _)]
    apply integral_mono_ae (memLp_weakDifferential_apply_sub (hus i) hΩb b).norm.integrable_sq
      ((((memLp_weakDifferential_apply_sub (hus i) hΩb a).norm.integrable_sq).const_mul 2).add
        ((integrable_weakTangentialEnergyDensity (hus i) L).const_mul _))
    apply Eventually.of_forall
    intro y
    change ‖weakDifferential (hus i) y (y - b)‖ ^ 2 ≤
      2 * ‖weakDifferential (hus i) y (y - a)‖ ^ 2 +
        (2 * ‖b - a‖ ^ 2) * weakTangentialEnergyDensity (hus i) L y
    have he : y - b = (y - a) - (b - a) := by abel
    rw [he, map_sub]
    have hh := pow_le_pow_left₀
      (norm_nonneg (weakDifferential (hus i) y (y - a) - weakDifferential (hus i) y (b - a)))
      (norm_sub_le (weakDifferential (hus i) y (y - a))
        (weakDifferential (hus i) y (b - a))) 2
    have hd := norm_weakDifferential_apply_sq_le_tangentialEnergyDensity (hus i) L y hab
    nlinarith only [hh, hd, sq_nonneg (‖weakDifferential (hus i) y (y - a)‖ -
      ‖weakDifferential (hus i) y (b - a)‖)]
  exact squeeze_zero (fun i => integral_nonneg fun y => sq_nonneg _) hb
    (by simpa only [mul_zero, add_zero] using
      (hrad.const_mul 2).add (htan.const_mul (2 * ‖b - a‖ ^ 2)))

/-- Along a plane of vanishing actual tangential energy, directional weak limits
have equal radial-profile integrals at two admissible centers. This uses the
same directional measure, retaining all concentrated directional energy. -/
theorem integral_radial_profile_directional_limit_center_eq
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (v : E)
    (hν : Tendsto (fun i => weakDirectionalEnergyMeasure (hus i) v) atTop (𝓝 ν))
    (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)
      atTop (𝓝 0))
    (a b : E) (hab : b - a ∈ L)
    (hrad : Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y (y - a)‖ ^ 2)
      atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, ball (a + t • (b - a)) r ⊆ Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport (fun y : E => φ (‖y‖ ^ 2)))
    (hφs : tsupport (fun y : E => φ (‖y‖ ^ 2)) ⊆ ball 0 r) :
    (∫ y, φ (‖y - b‖ ^ 2) ∂(ν : Measure E)) =
      ∫ y, φ (‖y - a‖ ^ 2) ∂(ν : Measure E) := by
  let η (x : E) := φ (‖x‖ ^ 2)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := hφ.comp (contDiff_norm_sq ℝ)
  let χ (x : E) := η x * ‖v‖ ^ 2 + inner ℝ x v * fderiv ℝ η x v
  have hχ : Continuous χ := (hη.continuous.mul continuous_const).add
    ((continuous_id.inner continuous_const).mul
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hχs : tsupport χ ⊆ tsupport η := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (by simp only [χ, image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn, zero_apply, zero_mul, mul_zero, add_zero])
  have hχc : HasCompactSupport χ := hφc.of_isClosed_subset isClosed_closure hχs
  have hmass : Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x)
      atTop (𝓝 ((μ : Measure E).real univ)) := by
    simpa only [integral_weakEnergyMeasure, BoundedContinuousFunction.coe_one,
      Pi.one_apply, mul_one, integral_const, smul_eq_mul, weakEnergyMeasure_real_univ] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (1 : E →ᵇ ℝ)
  obtain ⟨Λ, hΛ⟩ := (Metric.isBounded_range_of_tendsto _ hmass).exists_norm_le
  have henergy (i : ℕ) : (∫ x in Ω, weakEnergyDensity (hus i) x) ≤ Λ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hΛ _ ⟨i, rfl⟩)
  have hlim : ∀ f : C_c(E, ℝ), tsupport f ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * f x) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    intro f _
    simpa only [integral_weakEnergyMeasure,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f.toBoundedContinuousFunction
  have hradb := tendsto_radial_energy_at_center_of_tangential hus hΩb L htan a b hab hrad
  have hba : ball a r ⊆ Ω := by
    simpa only [zero_smul, add_zero] using hballs 0 ⟨le_rfl, by norm_num⟩
  have hbb : ball b r ⊆ Ω := by
    have he : a + (1 : ℝ) • (b - a) = b := by simp only [one_smul]; abel
    simpa only [he] using hballs 1 ⟨by norm_num, le_rfl⟩
  have hvir (c : E) (hcball : ball c r ⊆ Ω)
      (hcrad : Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y (y - c)‖ ^ 2)
        atTop (𝓝 0)) :
      2 * (∫ y, η (y - c) ∂(ν : Measure E)) =
        ∫ y, χ (y - c) ∂(μ : Measure E) := by
    have hηcc : HasCompactSupport (fun y : E => η (y - c)) := by
      simpa only [Function.comp_def, Homeomorph.coe_addRight, η, sub_eq_add_neg] using
        hφc.comp_homeomorph (Homeomorph.addRight (-c))
    have hηcs : tsupport (fun y : E => η (y - c)) ⊆ Ω := by
      intro y hy
      have hh := hφs (tsupport_comp_subset_preimage η
        (by fun_prop : Continuous (fun y : E => y - c)) hy)
      exact hcball (by simpa only [mem_ball, dist_eq_norm, sub_zero] using hh)
    have ht := tendsto_integral_radial_profile_directional_energy_at_center
      hΩ.measurableSet hΩb hus hs henergy hlim c hcrad hφ hηcc hηcs v
    let ηc : C_c(E, ℝ) := ⟨⟨fun y => η (y - c), hη.continuous.comp (by fun_prop)⟩, hηcc⟩
    have hηc_apply (y : E) : ηc y = η (y - c) := rfl
    have hνt : Tendsto (fun i => 2 * ∫ y in Ω,
        η (y - c) * ‖weakDifferential (hus i) y v‖ ^ 2) atTop
        (𝓝 (2 * ∫ y, η (y - c) ∂(ν : Measure E))) := by
      simpa only [integral_weakDirectionalEnergyMeasure,
        CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
        hηc_apply, mul_comm] using
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν
          ηc.toBoundedContinuousFunction).const_mul 2
    calc
      _ = ∫ y, φ (‖y - c‖ ^ 2) * ‖v‖ ^ 2 +
          2 * deriv φ (‖y - c‖ ^ 2) * (inner ℝ (y - c) v) ^ 2 ∂(μ : Measure E) :=
        tendsto_nhds_unique hνt ht
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro y
        dsimp only [χ]
        rw [center_directional_radial_fderiv hφ]
        dsimp only [η]
        ring
  have htrans := integral_comp_sub_eq_of_varying_translation
    hus hs hΩ hΩb hμ L htan hχ hχc a b hab hr (hχs.trans hφs) hballs
  linarith only [hvir a hba hrad, hvir b hbb hradb, htrans]

private theorem tendsto_integral_translated_radial_approximation
    {ν : FiniteMeasure E} {r : ℝ} {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ j, Continuous (fun x : E => φ j (‖x‖ ^ 2)))
    (hb : ∀ j (x : E), 0 ≤ φ j (‖x‖ ^ 2) ∧ φ j (‖x‖ ^ 2) ≤ 1)
    (hlim : ∀ x : E, Tendsto (fun j => φ j (‖x‖ ^ 2)) atTop
      (𝓝 ((ball (0 : E) r).indicator (fun _ => (1 : ℝ)) x))) (c : E) :
    Tendsto (fun j => ∫ x, φ j (‖x - c‖ ^ 2) ∂(ν : Measure E)) atTop
      (𝓝 ((ν : Measure E).real (ball c r))) := by
  have he (x : E) : (ball (0 : E) r).indicator (fun _ => (1 : ℝ)) (x - c) =
      (ball c r).indicator (fun _ => (1 : ℝ)) x := by
    have hm : x - c ∈ ball (0 : E) r ↔ x ∈ ball c r := by
      simp only [mem_ball, dist_eq_norm, sub_zero]
    by_cases hx : x ∈ ball c r
    · rw [indicator_of_mem hx, indicator_of_mem (hm.mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun hh => hx (hm.mp hh))]
  have ht := tendsto_integral_of_dominated_convergence (μ := (ν : Measure E))
    (F := fun j (x : E) => φ j (‖x - c‖ ^ 2))
    (f := (ball c r).indicator (fun _ => (1 : ℝ))) (fun _ : E => (1 : ℝ))
    (fun j => ((hφ j).comp (by fun_prop : Continuous (fun x : E => x - c))).aestronglyMeasurable)
    (integrable_const 1)
    (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb j (x - c)).1]
      exact (hb j (x - c)).2)
    (Eventually.of_forall fun x => by simpa only [he x] using hlim (x - c))
  simpa only [integral_indicator measurableSet_ball, integral_const, smul_eq_mul,
    mul_one, measureReal_restrict_apply_univ] using ht

/-- Actual directional weak-limit measures have the same open-ball mass at
centers differing by a direction of vanishing tangential energy. The radial
error at the second center is derived, and all intervening balls stay in the
actual stationary source. No boundary-null or full measure-translation premise
is used. -/
theorem measureReal_ball_directional_energy_limit_center_eq
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (v : E)
    (hν : Tendsto (fun i => weakDirectionalEnergyMeasure (hus i) v) atTop (𝓝 ν))
    (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)
      atTop (𝓝 0))
    (a b : E) (hab : b - a ∈ L)
    (hrad : Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y (y - a)‖ ^ 2)
      atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, ball (a + t • (b - a)) r ⊆ Ω) :
    (ν : Measure E).real (ball b r) = (ν : Measure E).real (ball a r) := by
  obtain ⟨φ, hφ, hlim, _⟩ := exists_smooth_radial_ball_approximation (d := d) hr
  have he (j : ℕ) : (∫ y, φ j (‖y - b‖ ^ 2) ∂(ν : Measure E)) =
      ∫ y, φ j (‖y - a‖ ^ 2) ∂(ν : Measure E) :=
    integral_radial_profile_directional_limit_center_eq hus hs hΩ hΩb hμ v hν L htan
      a b hab hrad hr hballs (hφ j).1 (hφ j).2.1 (hφ j).2.2.1
  have ha := tendsto_integral_translated_radial_approximation
    (ν := ν) (fun j => (hφ j).1.continuous.comp (continuous_norm.pow 2))
    (fun j => (hφ j).2.2.2) hlim a
  have hb := tendsto_integral_translated_radial_approximation
    (ν := ν) (fun j => (hφ j).1.continuous.comp (continuous_norm.pow 2))
    (fun j => (hφ j).2.2.2) hlim b
  exact tendsto_nhds_unique hb (ha.congr fun j => (he j).symm)

end DeGiorgi
