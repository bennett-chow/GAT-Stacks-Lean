/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.WeightedHessian
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedGradient

/-! # Weighted contracted Bianchi and tested Green identities for densities

These static identities use the actual logarithmic potential, intrinsic
Hessian and Riemannian measure. They supply the integration steps in
Bamler III `Prop_scalar curvature_almost_ss` without normalization of mass.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The density-weighted contracted Bianchi identity with the actual
intrinsic Hessian. It includes dimension zero and requires no flow or
mass normalization. -/
theorem integral_density_ricci_hessian_identity
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    let f := perelmanPotential n τ u
    (∫ x, u x * (inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) -
      metricRicciAt g x (vec2 (gradientFun g f x) (gradientFun g f x)) -
      (1 / 2 : ℝ) * metricScalarAt g x *
        (laplacian (LeviCivita g) g f x - normGradSqFun g f x))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let f := perelmanPotential n τ u
  let F := fun x => inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) -
    metricRicciAt g x (vec2 (gradientFun g f x) (gradientFun g f x)) -
    (1 / 2 : ℝ) * metricScalarAt g x *
      (laplacian (LeviCivita g) g f x - normGradSqFun g f x)
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have hh := weighted_hess_split g hf
  simp_rw [hessianSec_eq_hessTensorAt, ← laplacian_levi_eq g hf] at hh
  change (∫ x, F x ∂expNegPotentialWeightedMeasure μ f) = 0 at hh
  have hm : AEMeasurable (fun x => ENNReal.ofReal (expNegPotentialDensity f x)) μ :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp hf.continuous.neg)).aemeasurable
  rw [expNegPotentialWeightedMeasure_integral_eq_base μ f F hm] at hh
  have hd := density_potential n u hτ hpos
  change (∫ x, u x * F x ∂μ) = 0
  calc
    _ = perelmanDensityPrefactor n τ * (∫ x, expNegPotentialDensity f x * F x ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← congrFun hd x]
      dsimp only [perelmanDensity, expNegPotentialDensity, f]
      ring
    _ = 0 := by rw [hh, mul_zero]

/-- The tested drift-Laplacian identity in a form suitable for combining
weighted geometric identities. The test can have either sign. -/
theorem integral_density_test_drift_identity
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    let f := perelmanPotential n τ u
    (∫ x, u x * (ψ x * (laplacian (LeviCivita g) g f x - normGradSqFun g f x) +
      g.inner x (gradientFun g ψ x) (gradientFun g f x))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential n τ u
  let L := laplacian (LeviCivita g) g f
  let q := normGradSqFun g f
  let B := fun x => g.inner x (gradientFun g ψ x) (gradientFun g f x)
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have hL : Continuous L := (contMDiff_laplacian_leviCivita g hf).continuous
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hB : Continuous B :=
    (contMDiff_g_inner_of_smooth_sections g (gradG g ⟨ψ, hψ⟩) (gradG g ⟨f, hf⟩)).continuous
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := hi ((hu.continuous.mul hψ.continuous).mul hL)
  have h2 := hi ((hu.continuous.mul hψ.continuous).mul hq)
  have h3 := hi (hu.continuous.mul hB)
  have hh := integral_density_exp_test_laplacian_potential g n hτ hu hpos 0 hψ
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero, one_mul] at hh
  change (∫ x, u x * ψ x * L x ∂μ) = (∫ x, u x * ψ x * q x ∂μ) -
    (∫ x, u x * B x ∂μ) at hh
  change (∫ x, u x * (ψ x * (L x - q x) + B x) ∂μ) = 0
  have he : (∫ x, u x * (ψ x * (L x - q x) + B x) ∂μ) =
      (∫ x, u x * ψ x * L x ∂μ) - (∫ x, u x * ψ x * q x ∂μ) +
        (∫ x, u x * B x ∂μ) := by
    erw [← integral_sub h1 h2, ← integral_add (h1.sub h2) h3]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  rw [he, hh]
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
