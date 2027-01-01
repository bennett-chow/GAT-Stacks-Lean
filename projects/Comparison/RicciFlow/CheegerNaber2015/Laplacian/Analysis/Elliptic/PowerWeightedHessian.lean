/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PowerGradientDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.WeightedHessian
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Positive-power correction measures dominate the actual weighted Hessian. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original harmonic function constructs one positive correction measure
for its gradient power, with actual weighted Hessian domination through zeros. -/
theorem exists_regular_measure_gradient_power_with_weighted_hessian_bound
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hκ : 0 ≤ κ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hcoef : 0 ≤ 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ricciBoundedBelowOn g univ (-κ)) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal
        ((β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
          (Module.finrank ℝ E : ℝ)) * normSq0S g x 2 (hessTensorAt g u x) *
            Real.sqrt (normGradSqFun g u x) ^ (β - 2))) ≤ ν ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) ^ β * ΔG g φ x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
            (β * κ) * ∫ x, Real.sqrt (normGradSqFun g u x) ^ β * φ x
              ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  let C : ℝ := β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
    (Module.finrank ℝ E : ℝ)
  have he := normGradSqFun_contMDiff g hu
  have hq : Continuous (fun x => q x ^ β) :=
    he.continuous.sqrt.rpow_const (fun _ => Or.inr hβ0)
  have hw := neg_gradient_power_isLaplacianLEDistributionalOn_of_harmonic
    g hu isOpen_univ (fun x _ => hharm x) hκ hβ0 hβ1 hcoef hRic
  obtain ⟨ν, hνr, hνf, hν⟩ := exists_regular_measure_of_laplacian_lower_bound g hq
    (continuous_const.mul hq) hw
  let : ν.Regular := hνr
  have hU : IsOpen {x | 0 < normGradSqFun g u x} := isOpen_lt continuous_const he.continuous
  have hqs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ β)
      {x | 0 < normGradSqFun g u x} := by
    intro x hx
    exact ((Real.contDiffAt_rpow_const_of_ne (Real.sqrt_pos.mpr hx).ne').contMDiffAt.comp x
      ((contMDiffOn_sqrt_pos_locus he).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  have hr := (ae_restrict_iff' hU.measurableSet).mp
    (rnDeriv_laplacian_measure_eq_on_contMDiffOn g (continuous_const.mul hq) hU hqs hν)
  have hle : (fun x => ENNReal.ofReal
      (C * normSq0S g x 2 (hessTensorAt g u x) * q x ^ (β - 2))) ≤ᵐ[μ] ν.rnDeriv μ := by
    filter_upwards [hr] with x hx
    by_cases hp : 0 < normGradSqFun g u x
    · rw [hx hp]
      apply ENNReal.ofReal_le_ofReal
      have hb := laplacian_gradient_power_ge_hessian_of_harmonic g hu isOpen_univ
        (fun y _ => hharm y) hβ0 hβ1 hRic (mem_univ x) hp
      change C * normSq0S g x 2 (hessTensorAt g u x) * q x ^ (β - 2) -
        (β * κ) * q x ^ β ≤ laplacian (LeviCivita g) g (fun y => q y ^ β) x at hb
      change C * normSq0S g x 2 (hessTensorAt g u x) * q x ^ (β - 2) ≤
        laplacian (LeviCivita g) g (fun y => q y ^ β) x + (β * κ) * q x ^ β
      linarith only [hb]
    · have hz : q x = 0 := by
        have hez : normGradSqFun g u x = 0 :=
          le_antisymm (not_lt.mp hp) (normGradSqFun_nonneg g u x)
        simp only [q, hez, Real.sqrt_zero]
      simp only [hz, Real.zero_rpow (by linarith : β - 2 ≠ 0), mul_zero,
        ENNReal.ofReal_zero, zero_le]
  refine ⟨ν, hνr, hνf, (withDensity_mono hle).trans (Measure.withDensity_rnDeriv_le ν μ), ?_⟩
  intro φ hφ
  have hh := hν φ hφ
  change (∫ x, q x ^ β * ΔG g φ x ∂μ) +
    (∫ x, ((β * κ) * q x ^ β) * φ x ∂μ) = ∫ x, φ x ∂ν at hh
  simp only [mul_assoc, integral_const_mul] at hh
  dsimp only [q, μ] at hh
  simp only [mul_assoc]
  linarith only [hh]

omit [SigmaCompactSpace M] in
/-- The actual weighted Hessian expression is measurable for every real exponent,
including its canonical real-power values at critical points. -/
theorem measurable_power_weighted_hessian_density
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (β : ℝ) :
    Measurable (fun x => normSq0S g x 2 (hessTensorAt g u x) *
      Real.sqrt (normGradSqFun g u x) ^ (β - 2)) := by
  have hH : Continuous (fun x => normSq0S g x 2 (hessTensorAt g u x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      hu.contMDiffOn (mem_univ x)
  exact hH.measurable.mul ((normGradSqFun_contMDiff g hu).continuous.sqrt.measurable.pow_const _)

/-- Strict positivity of the explicit improved-Kato coefficient gives actual
compact integrability of the stronger weighted Hessian, without a positive
gradient lower bound. -/
theorem integrableOn_power_weighted_hessian_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hκ : 0 ≤ κ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcoef : 0 < 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ricciBoundedBelowOn g univ (-κ)) {K : Set M} (hK : IsCompact K) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g u x) *
      Real.sqrt (normGradSqFun g u x) ^ (β - 2)) K (riemannianVolumeMeasure I M g) := by
  let C : ℝ := β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
    (Module.finrank ℝ E : ℝ)
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hC : 0 < C := div_pos (mul_pos hβ0 hcoef) hn
  obtain ⟨ν, hνr, _, hm, _⟩ :=
    exists_regular_measure_gradient_power_with_weighted_hessian_bound
      g hu hharm hκ hβ0.le hβ1 hcoef.le hRic
  let : ν.Regular := hνr
  have hf := measurable_power_weighted_hessian_density g hu β
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_const.mul hf).aestronglyMeasurable.restrict
      (Eventually.of_forall (fun x => mul_nonneg hC.le
        (mul_nonneg (normSq0S_nonneg g x 2 _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))))).mp
  have hlt := (Measure.le_iff.mp hm K hK.measurableSet).trans_lt (hK.measure_lt_top (μ := ν))
  rw [withDensity_apply _ hK.measurableSet] at hlt
  simpa only [Pi.mul_apply, mul_assoc] using hlt.ne

/-- Actual weighted Hessian mass is controlled by gradient-length oscillation
and Ricci error, with a supplied absolute-Laplacian cutoff. -/
theorem integral_power_weighted_hessian_le_oscillation_of_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hκ : 0 ≤ κ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcoef : 0 < 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ricciBoundedBelowOn g univ (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {A K : Set M} (hA : MeasurableSet A) (hK : IsCompact K)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    (β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
      (Module.finrank ℝ E : ℝ)) *
      (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) *
        Real.sqrt (normGradSqFun g u x) ^ (β - 2)
          ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, |Real.sqrt (normGradSqFun g u x) ^ β - c|
        ∂riemannianVolumeMeasure I M g) +
      (β * κ) * ∫ x in K, Real.sqrt (normGradSqFun g u x) ^ β
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => Real.sqrt (normGradSqFun g u x) ^ β
  let W := fun x => normSq0S g x 2 (hessTensorAt g u x) *
    Real.sqrt (normGradSqFun g u x) ^ (β - 2)
  let C : ℝ := β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
    (Module.finrank ℝ E : ℝ)
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hC : 0 < C := div_pos (mul_pos hβ0 hcoef) hn
  have hβκ : 0 ≤ β * κ := mul_nonneg hβ0.le hκ
  obtain ⟨ν, hνr, _, hm, hν⟩ :=
    exists_regular_measure_gradient_power_with_weighted_hessian_bound
      g hu hharm hκ hβ0.le hβ1 hcoef.le hRic
  let : ν.Regular := hνr
  have hq : Continuous q :=
    (normGradSqFun_contMDiff g hu).continuous.sqrt.rpow_const (fun _ => Or.inr hβ0.le)
  have hid : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂μ) + (∫ x, ((β * κ) * q x) * φ x ∂μ) = ∫ x, φ x ∂ν := by
    intro φ hφ
    have hh := hν φ hφ
    simp only [mul_assoc, integral_const_mul]
    dsimp only [q, μ]
    linarith
  have hmass := measure_le_oscillation_of_laplacian_identity_cutoff g hq
    (continuous_const.mul hq) hid η hK hηK hη0 hη1 hηA hΔ c
  have hb (x) : |(β * κ) * q x| = (β * κ) * q x :=
    abs_of_nonneg (mul_nonneg hβκ (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  simp only [Pi.mul_apply, hb, integral_const_mul] at hmass
  have hAK : A ⊆ K := by
    intro x hx
    by_contra hn
    have hz : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hηK h))
    linarith [hηA x hx]
  have hW : IntegrableOn W A μ :=
    (integrableOn_power_weighted_hessian_of_harmonic
      g hu hharm hκ hβ0 hβ1 hcoef hRic hK).mono_set hAK
  have hW0 (x) : 0 ≤ W x :=
    mul_nonneg (normSq0S_nonneg g x 2 _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hrhs : 0 ≤ D * (∫ x in K, |q x - c| ∂μ) + (β * κ) * ∫ x in K, q x ∂μ := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hD : 0 ≤ D := (abs_nonneg _).trans (hΔ x hx)
      exact add_nonneg (mul_nonneg hD (integral_nonneg fun _ => abs_nonneg _))
        (mul_nonneg hβκ (integral_nonneg fun _ =>
          Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  apply (ENNReal.ofReal_le_ofReal_iff hrhs).mp
  change ENNReal.ofReal (C * ∫ x in A, W x ∂μ) ≤ _
  rw [← integral_const_mul]
  rw [ofReal_integral_eq_lintegral_ofReal (hW.const_mul C)
    (Eventually.of_forall (fun x => mul_nonneg hC.le (hW0 x))) ]
  have hmA := Measure.le_iff.mp hm A hA
  rw [withDensity_apply _ hA] at hmA
  simpa only [W, C, mul_assoc] using hmA.trans hmass

end DifferentialGeometry
