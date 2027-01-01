/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormGlobalDensity

/-! The scalar distributional Laplacian is an actual locally integrable function. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The explicit zero-extended Bochner quotient is locally integrable and
represents the scalar gradient-length Laplacian against every compact smooth test. -/
theorem laplacian_gradient_norm_eq_locallyIntegrable_density_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ)) :
    let q := fun x => Real.sqrt (normGradSqFun g u x)
    let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
      ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
    (∀ K : Set M, IsCompact K → IntegrableOn ρ K (riemannianVolumeMeasure I M g)) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
          ∫ x, ρ x * φ x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
    ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
  let B := fun x => ρ x + κ * q x
  have hq : Continuous q := (normGradSqFun_contMDiff g hu).continuous.sqrt
  have hB (x : M) : 0 ≤ B x := by
    by_cases hp : 0 < normGradSqFun g u x
    · have hk := laplacian_gradient_norm_ge_of_harmonic g hu isOpen_univ
        (fun y _ => hharm y) hRic (mem_univ x) hp
      rw [laplacian_gradient_norm_eq_of_harmonic g hu isOpen_univ
        (fun y _ => hharm y) (mem_univ x) hp] at hk
      have hn : 0 ≤ normSq0S g x 2 (hessTensorAt g u x) /
          ((Module.finrank ℝ E : ℝ) * q x) := by
        apply div_nonneg (normSq0S_nonneg g x 2 _)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      change 0 ≤ ρ x + κ * q x
      change ρ x ≥ _ at hk
      linarith only [hk, hn]
    · have hz : normGradSqFun g u x = 0 :=
        le_antisymm (not_lt.mp hp) (normGradSqFun_nonneg g u x)
      simp only [B, ρ, q, hz, Real.sqrt_zero, div_zero, mul_zero, add_zero, le_refl]
  obtain ⟨ν, hνr, hνf, hνac, _, hν⟩ :=
    exists_absolutelyContinuous_measure_laplacian_gradient_norm_of_harmonic g hu hharm hκ hRic
  let : ν.Regular := hνr
  let : IsFiniteMeasureOnCompacts ν := hνf
  have hr := rnDeriv_gradient_norm_measure_eq_ae_of_harmonic g hu hharm hκ hRic hν
  have hrB : (fun x => (ν.rnDeriv μ x).toReal) =ᵐ[μ] B := by
    filter_upwards [hr] with x hx
    rw [hx]
    exact ENNReal.toReal_ofReal (hB x)
  have hBi (K : Set M) (hK : IsCompact K) : IntegrableOn B K μ :=
    (Measure.integrableOn_toReal_rnDeriv (ν := μ) (hK.measure_lt_top (μ := ν)).ne).congr
      hrB.restrict
  constructor
  · intro K hK
    have hh := (hBi K hK).sub ((hq.continuousOn.integrableOn_compact hK).const_mul κ)
    convert hh using 1
    funext x
    simp only [Pi.sub_apply, B, add_sub_cancel_right]
    rfl
  · intro φ hφ
    have hφi : Integrable (φ : M → ℝ) ν := φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ
    have hBφ : Integrable (fun x => B x * φ x) μ :=
      ((integrable_toReal_rnDeriv_mul_iff hνac).mpr hφi).congr
        (hrB.mono fun x hx => congrArg (fun t => t * φ x) hx)
    have hqφ : Integrable (fun x => q x * φ x) μ :=
      (hq.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hφ.mul_left
    have hBint : (∫ x, B x * φ x ∂μ) = ∫ x, φ x ∂ν := by
      rw [← integral_toReal_rnDeriv_mul hνac]
      exact integral_congr_ae (hrB.symm.mono fun x hx => congrArg (fun t => t * φ x) hx)
    have heq : (fun x => ρ x * φ x) = (fun x => B x * φ x - κ * (q x * φ x)) := by
      funext x
      dsimp only [B]
      ring
    change (∫ x, q x * ΔG g φ x ∂μ) = ∫ x, ρ x * φ x ∂μ
    rw [heq, integral_sub hBφ (hqφ.const_mul κ), integral_const_mul, hBint]
    exact hν φ hφ

end DifferentialGeometry
