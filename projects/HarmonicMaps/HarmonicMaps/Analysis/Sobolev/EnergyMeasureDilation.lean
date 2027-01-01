/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DomainStationarity
import HarmonicMaps.MeasureTheory.IntegralCauchySchwarz
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# The dilation generator in vague energy limits

On an actual common bounded domain, stationarity and vanishing radial energy
force the Euler test identity in every vague energy limit. Only a uniform local
energy bound is used, not convergence of the energy on the whole domain. The
sequence may have varying finite target dimensions; the fixed-target theorem
remains a specialization of that common proof.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Vanishing radial energy forces the local distributional homogeneity identity
for a vague limit of the actual stationary energy densities. The finite target
dimension may vary with the sequence index; only the source and scalar energy
bound are common to the sequence. -/
theorem integral_dilation_generator_energy_limit_eq_zero_varying_target
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {targetDim : ℕ → ℕ}
    {vs : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => vs i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {Λ : ℝ} (hΛ : ∀ i, (∫ x in Ω, weakEnergyDensity (hus i) x) ≤ Λ)
    {μ : Measure E}
    (hlim : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x) atTop
        (𝓝 (∫ x, φ x ∂μ)))
    (hrad : Tendsto (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x x‖ ^ 2) atTop (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ((d : ℝ) - 2) * φ x + fderiv ℝ φ x x ∂μ) = 0 := by
  let χ (x : E) := ((d : ℝ) - 2) * φ x + fderiv ℝ φ x x
  have hχ : Continuous χ :=
    (continuous_const.mul hφ.continuous).add
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_id)
  have hχs : tsupport χ ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (by simp only [χ, image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn, mul_zero, zero_apply, add_zero])
  let χc : C_c(E, ℝ) := ⟨⟨χ, hχ⟩, hφc.of_isClosed_subset isClosed_closure hχs⟩
  obtain ⟨C, hC⟩ := (hφc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  have hG (x : E) : ‖gradient φ x‖ ≤ C := by
    unfold gradient
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact hC x
  have hGm : Continuous (gradient φ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hA (i : ℕ) := memLp_weakDifferential_apply_of_memLp_top (hus i)
    (memLp_top_of_bound hGm.aestronglyMeasurable C (Eventually.of_forall hG))
  have hB (i : ℕ) : MemLp (fun x => weakDifferential (hus i) x x) 2 (volume.restrict Ω) := by
    simpa only [sub_zero] using memLp_weakDifferential_apply_sub (hus i) hΩb 0
  have hχi (i : ℕ) : IntegrableOn (fun x => weakEnergyDensity (hus i) x * χ x) Ω :=
    (integrable_weakEnergyDensity (hus i)).mul_continuousOn_of_subset
      hχ.continuousOn hΩ hΩb.isCompact_closure subset_closure
  have hE (i : ℕ) :
      (∫ x in Ω, ‖weakDifferential (hus i) x (gradient φ x)‖ ^ 2) ≤ C ^ 2 * Λ := by
    calc
      _ ≤ C ^ 2 * ∫ x in Ω, weakEnergyDensity (hus i) x := by
        rw [← integral_const_mul]
        apply integral_mono_ae (hA i).norm.integrable_sq
          ((integrable_weakEnergyDensity (hus i)).const_mul _)
        apply Eventually.of_forall
        intro x
        calc
          _ ≤ weakEnergyDensity (hus i) x * ‖gradient φ x‖ ^ 2 :=
            norm_weakDifferential_apply_sq_le (hus i) x (gradient φ x)
          _ ≤ weakEnergyDensity (hus i) x * C ^ 2 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hG x) 2) (weakEnergyDensity_nonneg (hus i) x)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hΛ i) (sq_nonneg _)
  have heq (i : ℕ) : (∫ x in Ω, weakEnergyDensity (hus i) x * χ x) =
      2 * ∫ x in Ω, inner ℝ (weakDifferential (hus i) x (gradient φ x))
        (weakDifferential (hus i) x x) := by
    have hv := (hs i).integral_virial hφ hφc hφs 0
    simp only [sub_zero] at hv
    rw [integral_sub (hχi i) (((hA i).integrable_inner (hB i)).const_mul 2),
      integral_const_mul, sub_eq_zero] at hv
    exact hv
  have hsq (i : ℕ) : (∫ x in Ω, weakEnergyDensity (hus i) x * χ x) ^ 2 ≤
      (4 * (C ^ 2 * Λ)) * ∫ x in Ω, ‖weakDifferential (hus i) x x‖ ^ 2 := by
    rw [heq, mul_pow]
    have hh := (sq_integral_inner_le (hA i) (hB i)).trans
      (mul_le_mul_of_nonneg_right (hE i) (integral_nonneg fun x => sq_nonneg _))
    nlinarith
  have hzsq := squeeze_zero (fun i => sq_nonneg _) hsq
    (by simpa only [mul_zero] using hrad.const_mul (4 * (C ^ 2 * Λ)))
  have hz : Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * χ x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hzsq
  exact tendsto_nhds_unique (hlim χc (hχs.trans hφs)) hz

/-- Vanishing radial energy forces the local distributional homogeneity identity
for a vague limit of the actual stationary energy densities. -/
theorem integral_dilation_generator_energy_limit_eq_zero
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {Λ : ℝ} (hΛ : ∀ i, (∫ x in Ω, weakEnergyDensity (hus i) x) ≤ Λ)
    {μ : Measure E}
    (hlim : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x) atTop
        (𝓝 (∫ x, φ x ∂μ)))
    (hrad : Tendsto (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x x‖ ^ 2) atTop (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ((d : ℝ) - 2) * φ x + fderiv ℝ φ x x ∂μ) = 0 := by
  exact integral_dilation_generator_energy_limit_eq_zero_varying_target
    hΩ hΩb (targetDim := fun _ => n) (vs := us) hus hs hΛ hlim hrad hφ hφc hφs

end DeGiorgi
