/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalGradientNormL1Density
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Native signed measures and exact variation for scalar harmonic-gradient Laplacians. -/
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

/-- Every actual compact smooth localization of the scalar harmonic-gradient
Laplacian has its canonical signed density measure, with exact native variation
and absolute continuity. The product-test identity uses that same density. -/
theorem local_harmonic_gradient_norm_signed_density_properties
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hηc : HasCompactSupport (η : M → ℝ))
    (hηU : tsupport (η : M → ℝ) ⊆ U) :
    let μ := riemannianVolumeMeasure I M g
    let q := fun x => Real.sqrt (normGradSqFun g u x)
    let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
      ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
    let σ : SignedMeasure M := μ.withDensityᵥ (fun x => η x * ρ x)
    IsFiniteMeasure σ.variation ∧ σ.variation ≪ μ ∧
      σ.variation = μ.withDensity (fun x => ENNReal.ofReal |η x * ρ x|) ∧
      (∀ A : Set M, MeasurableSet A → σ A = ∫ x in A, η x * ρ x ∂μ) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯,
        (∫ x, q x * ΔG g (η * φ) x ∂μ) = ∫ x, (η x * ρ x) * φ x ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
    ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
  let σ : SignedMeasure M := μ.withDensityᵥ (fun x => η x * ρ x)
  have hd := laplacian_gradient_norm_density_of_contMDiffOn_harmonic g hU hu hharm hκ hRic
  have hiK : IntegrableOn (fun x => η x * ρ x) (tsupport (η : M → ℝ)) μ :=
    IntegrableOn.continuousOn_mul η.contMDiff.continuous.continuousOn (hd.1 _ hηc hηU) hηc
  have hi : Integrable (fun x => η x * ρ x) μ :=
    hiK.integrable_of_forall_notMem_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hv : σ.variation = μ.withDensity (fun x => ENNReal.ofReal |η x * ρ x|) := by
    simpa only [σ, Real.enorm_eq_ofReal_abs] using Measure.variation_withDensityᵥ hi
  have hfin : IsFiniteMeasure σ.variation := by
    rw [hv]
    exact isFiniteMeasure_withDensity_ofReal hi.abs.2
  refine ⟨hfin, ?_, hv, ?_, ?_⟩
  · rw [hv]
    exact withDensity_absolutelyContinuous μ _
  · intro A hA
    exact withDensityᵥ_apply hi hA
  · intro φ
    have hh := hd.2 (η * φ) hηc.mul_right
      (tsupport_mul_subset_left.trans hηU)
    exact hh.trans (integral_congr_ae (Eventually.of_forall fun x => by
      change ρ x * (η x * φ x) = (η x * ρ x) * φ x
      ring))

end DifferentialGeometry
