/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DomainStationarity
import HarmonicMaps.MeasureTheory.IntegralCauchySchwarz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Radial-test directional energy limits at an arbitrary center

The center-zero public API is retained as a thin specialization.
The same actual source, stationarity, boundedness and weak total-energy tests
are retained; only the profile and radial error are translated.

Targets may have different finite dimensions along the actual stationary
sequence. The conclusion is obtained from total-energy vague convergence and
vanishing actual radial derivative energy, without a directional limit measure
or a homogeneity hypothesis.

Source: Chow--Jiang--Naber, corrected working Chapter4,
`p:stationary:radial_directional_limit`, revision 2026-10-25-v51.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported ContDiff RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem radial_profile_gradient_at_center {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (a x : E) :
    gradient (fun y : E => φ (‖y - a‖ ^ 2)) x = (2 * deriv φ (‖x - a‖ ^ 2)) • (x - a) := by
  have hh := ((hφ.differentiable (by simp)) (‖x - a‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a))
  have hg : HasGradientAt (fun y : E => φ (‖y - a‖ ^ 2))
      ((2 * deriv φ (‖x - a‖ ^ 2)) • (x - a)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    apply hh.congr_fderiv
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring
  exact hg.gradient

/-- Radial-test directional energies of actual stationary maps converge from
vague total-energy convergence and vanishing radial derivative energy. The
target dimension may vary with the sequence index. -/
theorem tendsto_integral_radial_profile_directional_energy_at_center
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {n : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (n i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {Λ : ℝ} (hΛ : ∀ i, (∫ x in Ω, weakEnergyDensity (hus i) x) ≤ Λ)
    {μ : Measure E}
    (hlim : ∀ f : C_c(E, ℝ), tsupport f ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * f x) atTop
        (𝓝 (∫ x, f x ∂μ)))
    (a : E)
    (hrad : Tendsto (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x (x - a)‖ ^ 2)
      atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hηc : HasCompactSupport (fun x : E => φ (‖x - a‖ ^ 2)))
    (hηs : tsupport (fun x : E => φ (‖x - a‖ ^ 2)) ⊆ Ω) (v : E) :
    Tendsto (fun i => 2 * ∫ x in Ω, φ (‖x - a‖ ^ 2) *
      ‖weakDifferential (hus i) x v‖ ^ 2) atTop
      (𝓝 (∫ x, φ (‖x - a‖ ^ 2) * ‖v‖ ^ 2 +
        2 * deriv φ (‖x - a‖ ^ 2) * (inner ℝ (x - a) v) ^ 2 ∂μ)) := by
  let η (x : E) := φ (‖x - a‖ ^ 2)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η :=
    hφ.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hG (x : E) : gradient η x = (2 * deriv φ (‖x - a‖ ^ 2)) • (x - a) :=
    radial_profile_gradient_at_center hφ a x
  have hD (x w : E) : fderiv ℝ η x w =
      2 * deriv φ (‖x - a‖ ^ 2) * inner ℝ (x - a) w := by
    rw [← inner_gradient_left, hG, real_inner_smul_left]
  let χ (x : E) := η x * ‖v‖ ^ 2 + inner ℝ (x - a) v * fderiv ℝ η x v
  have hχ : Continuous χ :=
    (hη.continuous.mul continuous_const).add
      (((continuous_id.sub continuous_const).inner continuous_const).mul
        ((hη.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hχs : tsupport χ ⊆ tsupport η := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (by simp only [χ, image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn, zero_apply, zero_mul, mul_zero, add_zero])
  let χc : C_c(E, ℝ) := ⟨⟨χ, hχ⟩, hηc.of_isClosed_subset isClosed_closure hχs⟩
  obtain ⟨C, hC⟩ := (hηc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hη.continuous_fderiv (by simp))
  let K : ℝ := C * ‖v‖ ^ 2
  let W (x : E) := (fderiv ℝ η x v) • v
  have hWc : Continuous W :=
    ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const
  have hW (x : E) : ‖W x‖ ≤ K := by
    calc
      ‖W x‖ = ‖fderiv ℝ η x v‖ * ‖v‖ := norm_smul _ _
      _ ≤ (C * ‖v‖) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact ((fderiv ℝ η x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
      _ = K := by dsimp only [K]; ring
  have hA (i : ℕ) := memLp_weakDifferential_apply_of_memLp_top (hus i)
    (memLp_top_of_bound hWc.aestronglyMeasurable K (Eventually.of_forall hW))
  have hB (i : ℕ) : MemLp (fun x => weakDifferential (hus i) x (x - a)) 2
      (volume.restrict Ω) := by
    exact memLp_weakDifferential_apply_sub (hus i) hΩb a
  have hχi (i : ℕ) : IntegrableOn
      (fun x => weakEnergyDensity (hus i) x * χ x) Ω :=
    (integrable_weakEnergyDensity (hus i)).mul_continuousOn_of_subset
      hχ.continuousOn hΩ hΩb.isCompact_closure subset_closure
  have hTi (i : ℕ) : IntegrableOn
      (fun x => η x * ‖weakDifferential (hus i) x v‖ ^ 2) Ω := by
    have hv : IntegrableOn (fun x => ‖weakDifferential (hus i) x v‖ ^ 2) Ω :=
      (memLp_weakDifferential_apply (hus i) v).norm.integrable_sq
    simpa only [mul_comm] using hv.mul_continuousOn_of_subset
      hη.continuous.continuousOn hΩ hΩb.isCompact_closure subset_closure
  have hAi (i : ℕ) :
      (∫ x in Ω, ‖weakDifferential (hus i) x (W x)‖ ^ 2) ≤ K ^ 2 * Λ := by
    calc
      _ ≤ K ^ 2 * ∫ x in Ω, weakEnergyDensity (hus i) x := by
        rw [← integral_const_mul]
        apply integral_mono_ae (hA i).norm.integrable_sq
          ((integrable_weakEnergyDensity (hus i)).const_mul _)
        apply Eventually.of_forall
        intro x
        calc
          _ ≤ weakEnergyDensity (hus i) x * ‖W x‖ ^ 2 :=
            norm_weakDifferential_apply_sq_le (hus i) x (W x)
          _ ≤ weakEnergyDensity (hus i) x * K ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hW x) 2)
              (weakEnergyDensity_nonneg (hus i) x)
          _ = _ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hΛ i) (sq_nonneg _)
  have hcross (i : ℕ) (x : E) :
      inner ℝ (x - a) v * inner ℝ (weakDifferential (hus i) x (gradient η x))
        (weakDifferential (hus i) x v) =
      inner ℝ (weakDifferential (hus i) x (W x)) (weakDifferential (hus i) x (x - a)) := by
    rw [hG, map_smul, real_inner_smul_left]
    dsimp only [W]
    rw [hD, map_smul, real_inner_smul_left,
      real_inner_comm (weakDifferential (hus i) x (x - a)) (weakDifferential (hus i) x v)]
    ring
  let J (i : ℕ) := ∫ x in Ω,
    inner ℝ (weakDifferential (hus i) x (W x)) (weakDifferential (hus i) x (x - a))
  have heq (i : ℕ) :
      2 * (∫ x in Ω, η x * ‖weakDifferential (hus i) x v‖ ^ 2) =
      (∫ x in Ω, weakEnergyDensity (hus i) x * χ x) - 2 * J i := by
    have hv : (∫ x in Ω, weakEnergyDensity (hus i) x * χ x -
        2 * (η x * ‖weakDifferential (hus i) x v‖ ^ 2) -
        2 * inner ℝ (weakDifferential (hus i) x (W x))
          (weakDifferential (hus i) x (x - a))) = 0 := by
      convert (hs i).integral_directional_virial hη hηc hηs a v using 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only [χ]
      rw [show 2 * inner ℝ (x - a) v *
          inner ℝ (weakDifferential (hus i) x (gradient η x))
            (weakDifferential (hus i) x v) =
          2 * (inner ℝ (x - a) v *
            inner ℝ (weakDifferential (hus i) x (gradient η x))
              (weakDifferential (hus i) x v)) by ring, hcross]
      ring
    have hsub : IntegrableOn (fun x => weakEnergyDensity (hus i) x * χ x -
        2 * (η x * ‖weakDifferential (hus i) x v‖ ^ 2)) Ω :=
      (hχi i).sub ((hTi i).const_mul 2)
    rw [integral_sub hsub
        (((hA i).integrable_inner (hB i)).const_mul 2),
      integral_sub (hχi i) ((hTi i).const_mul 2),
      integral_const_mul, integral_const_mul] at hv
    dsimp only [J]
    linarith only [hv]
  have hsq (i : ℕ) : (J i) ^ 2 ≤ (K ^ 2 * Λ) *
      ∫ x in Ω, ‖weakDifferential (hus i) x (x - a)‖ ^ 2 :=
    (sq_integral_inner_le (hA i) (hB i)).trans
      (mul_le_mul_of_nonneg_right (hAi i) (integral_nonneg fun x => sq_nonneg _))
  have hzsq := squeeze_zero (fun i => sq_nonneg (J i)) hsq
    (by simpa only [mul_zero] using hrad.const_mul (K ^ 2 * Λ))
  have hz : Tendsto J atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs]
      using (Real.continuous_sqrt.tendsto 0).comp hzsq
  have hlχ : Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * χ x)
      atTop (𝓝 (∫ x, χ x ∂μ)) := hlim χc (hχs.trans hηs)
  have ht : Tendsto
      (fun i => 2 * ∫ x in Ω, η x * ‖weakDifferential (hus i) x v‖ ^ 2)
      atTop (𝓝 (∫ x, χ x ∂μ)) := by
    simpa only [mul_zero, sub_zero, ← heq] using hlχ.sub (hz.const_mul 2)
  have hform : χ = fun x => φ (‖x - a‖ ^ 2) * ‖v‖ ^ 2 +
      2 * deriv φ (‖x - a‖ ^ 2) * (inner ℝ (x - a) v) ^ 2 := by
    funext x
    dsimp only [χ]
    rw [hD]
    dsimp only [η]
    ring
  simpa only [η, hform] using ht

/-- Radial-test directional energies of actual stationary maps converge from
vague total-energy convergence and vanishing radial derivative energy. The
target dimension may vary with the sequence index. -/
theorem tendsto_integral_radial_profile_directional_energy
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {n : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (n i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {Λ : ℝ} (hΛ : ∀ i, (∫ x in Ω, weakEnergyDensity (hus i) x) ≤ Λ)
    {μ : Measure E}
    (hlim : ∀ f : C_c(E, ℝ), tsupport f ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * f x) atTop
        (𝓝 (∫ x, f x ∂μ)))
    (hrad : Tendsto (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x x‖ ^ 2)
      atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hηc : HasCompactSupport (fun x : E => φ (‖x‖ ^ 2)))
    (hηs : tsupport (fun x : E => φ (‖x‖ ^ 2)) ⊆ Ω) (v : E) :
    Tendsto (fun i => 2 * ∫ x in Ω, φ (‖x‖ ^ 2) *
      ‖weakDifferential (hus i) x v‖ ^ 2) atTop
      (𝓝 (∫ x, φ (‖x‖ ^ 2) * ‖v‖ ^ 2 +
        2 * deriv φ (‖x‖ ^ 2) * (inner ℝ x v) ^ 2 ∂μ)) := by
  simpa only [sub_zero] using
    tendsto_integral_radial_profile_directional_energy_at_center
      hΩ hΩb hus hs hΛ hlim 0 (by simpa only [sub_zero] using hrad) hφ
      (by simpa only [sub_zero] using hηc) (by simpa only [sub_zero] using hηs) v

end DeGiorgi
