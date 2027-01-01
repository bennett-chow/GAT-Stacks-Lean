/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ImprovedGradientKato
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormRNDensity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianMeasureMass

/-! Weighted actual Hessian measure, with zero extension at critical points. -/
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

/-- The actual positive correction measure dominates the weighted Hessian
measure. Division by zero gives the specified zero extension on the critical set;
no assertion that the singular part vanishes is needed. -/
theorem withDensity_weighted_hessian_le_gradient_norm_measure_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hRic : ricciBoundedBelowOn g univ (-κ)) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
            ∂riemannianVolumeMeasure I M g) :
    (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal
      (normSq0S g x 2 (hessTensorAt g u x) /
        ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x)))) ≤ ν := by
  let μ := riemannianVolumeMeasure I M g
  have hU : IsOpen {x | 0 < normGradSqFun g u x} :=
    isOpen_lt continuous_const (normGradSqFun_contMDiff g hu).continuous
  have hr := (ae_restrict_iff' hU.measurableSet).mp
    (rnDeriv_gradient_norm_measure_eq_of_harmonic g hu hharm κ hν)
  have hle : (fun x => ENNReal.ofReal
      (normSq0S g x 2 (hessTensorAt g u x) /
        ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x)))) ≤ᵐ[μ]
          ν.rnDeriv μ := by
    filter_upwards [hr] with x hx
    by_cases hp : 0 < normGradSqFun g u x
    · rw [hx hp]
      apply ENNReal.ofReal_le_ofReal
      have hk := laplacian_gradient_norm_ge_of_harmonic g hu isOpen_univ
        (fun y _ => hharm y) hRic (mem_univ x) hp
      rw [laplacian_gradient_norm_eq_of_harmonic g hu isOpen_univ
        (fun y _ => hharm y) (mem_univ x) hp] at hk
      linarith only [hk]
    · have hz : normGradSqFun g u x = 0 :=
        le_antisymm (not_lt.mp hp) (normGradSqFun_nonneg g u x)
      simp only [hz, Real.sqrt_zero, mul_zero, div_zero, ENNReal.ofReal_zero, zero_le]
  exact (withDensity_mono hle).trans (Measure.withDensity_rnDeriv_le ν μ)

omit [SigmaCompactSpace M] in
/-- The zero extension of the weighted Hessian density is measurable. In
particular, its singular denominator causes no measurability assumption. -/
theorem measurable_weighted_hessian_density
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    Measurable (fun x => normSq0S g x 2 (hessTensorAt g u x) /
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))) := by
  have hH : Continuous (fun x => normSq0S g x 2 (hessTensorAt g u x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      hu.contMDiffOn (mem_univ x)
  exact hH.measurable.div
    (measurable_const.mul (normGradSqFun_contMDiff g hu).continuous.sqrt.measurable)

/-- Finite correction mass gives actual integrability of the weighted Hessian
on every compact set, even when critical points lie in that set. -/
private theorem integrableOn_weighted_hessian_of_measure
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hRic : ricciBoundedBelowOn g univ (-κ)) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
            ∂riemannianVolumeMeasure I M g)
    {K : Set M} (hK : IsCompact K) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g u x) /
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))) K
        (riemannianVolumeMeasure I M g) := by
  have hm := withDensity_weighted_hessian_le_gradient_norm_measure_of_harmonic g hu hharm hRic hν
  have hf := measurable_weighted_hessian_density g hu
  apply (lintegral_ofReal_ne_top_iff_integrable
    hf.aestronglyMeasurable.restrict (Eventually.of_forall (fun x => by
      exact div_nonneg (normSq0S_nonneg g x 2 _) (by positivity)))).mp
  have hlt := (Measure.le_iff.mp hm K hK.measurableSet).trans_lt (hK.measure_lt_top (μ := ν))
  rw [withDensity_apply _ hK.measurableSet] at hlt
  exact hlt.ne

/-- A harmonic function constructs the same positive correction measure with
the weighted Hessian domination and all original smooth-test identities. -/
theorem exists_regular_measure_gradient_norm_with_weighted_hessian_bound
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ)) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal
        (normSq0S g x 2 (hessTensorAt g u x) /
          ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x)))) ≤ ν ∧
      (ν.singularPart (riemannianVolumeMeasure I M g))
        (frontier {x | normGradSqFun g u x = 0})ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
            κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
              ∂riemannianVolumeMeasure I M g := by
  obtain ⟨ν, hνr, hνf, hνs, hν⟩ :=
    exists_regular_measure_gradient_norm_with_critical_singular_support g hu hharm hκ hRic
  let : ν.Regular := hνr
  exact ⟨ν, hνr, hνf,
    withDensity_weighted_hessian_le_gradient_norm_measure_of_harmonic g hu hharm hRic hν,
    hνs, hν⟩

/-- The actual weighted Hessian of a harmonic function is integrable on compact
sets under a Ricci lower bound. The correction measure is constructed internally. -/
theorem integrableOn_weighted_hessian_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ))
    {K : Set M} (hK : IsCompact K) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g u x) /
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))) K
        (riemannianVolumeMeasure I M g) := by
  obtain ⟨ν, hνr, _, _, hν⟩ :=
    exists_regular_measure_gradient_norm_with_critical_singular_support g hu hharm hκ hRic
  let : ν.Regular := hνr
  exact integrableOn_weighted_hessian_of_measure g hu hharm hRic hν hK

/-- Actual weighted Hessian mass is controlled by gradient-length oscillation
and Ricci error, with a supplied absolute-Laplacian cutoff. -/
theorem integral_weighted_hessian_le_oscillation_of_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {A K : Set M} (hA : MeasurableSet A) (hK : IsCompact K)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) /
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))
        ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, |Real.sqrt (normGradSqFun g u x) - c|
        ∂riemannianVolumeMeasure I M g) +
      κ * ∫ x in K, Real.sqrt (normGradSqFun g u x)
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  let W := fun x => normSq0S g x 2 (hessTensorAt g u x) /
    ((Module.finrank ℝ E : ℝ) * q x)
  obtain ⟨ν, hνr, _, hm, _, hν⟩ :=
    exists_regular_measure_gradient_norm_with_weighted_hessian_bound g hu hharm hκ hRic
  let : ν.Regular := hνr
  have hq : Continuous q := (normGradSqFun_contMDiff g hu).continuous.sqrt
  have hid : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂μ) + (∫ x, (κ * q x) * φ x ∂μ) = ∫ x, φ x ∂ν := by
    intro φ hφ
    have hh := hν φ hφ
    simp only [mul_assoc, integral_const_mul]
    dsimp only [q, μ]
    linarith
  have hmass := measure_le_oscillation_of_laplacian_identity_cutoff g hq
    (continuous_const.mul hq) hid η hK hηK hη0 hη1 hηA hΔ c
  have hb (x) : |κ * q x| = κ * q x := abs_of_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _))
  simp only [Pi.mul_apply, hb, integral_const_mul] at hmass
  have hAK : A ⊆ K := by
    intro x hx
    by_contra hn
    have hz : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hηK h))
    linarith [hηA x hx]
  have hW : IntegrableOn W A μ :=
    (integrableOn_weighted_hessian_of_harmonic g hu hharm hκ hRic hK).mono_set hAK
  have hW0 (x) : 0 ≤ W x := div_nonneg (normSq0S_nonneg g x 2 _) (by positivity)
  have hrhs : 0 ≤ D * (∫ x in K, |q x - c| ∂μ) + κ * ∫ x in K, q x ∂μ := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hD : 0 ≤ D := (abs_nonneg _).trans (hΔ x hx)
      exact add_nonneg (mul_nonneg hD (integral_nonneg fun _ => abs_nonneg _))
        (mul_nonneg hκ (integral_nonneg fun _ => Real.sqrt_nonneg _))
  apply (ENNReal.ofReal_le_ofReal_iff hrhs).mp
  rw [ofReal_integral_eq_lintegral_ofReal hW (Eventually.of_forall hW0)]
  have hmA := Measure.le_iff.mp hm A hA
  rw [withDensity_apply _ hA] at hmA
  exact hmA.trans hmass

end DifferentialGeometry
