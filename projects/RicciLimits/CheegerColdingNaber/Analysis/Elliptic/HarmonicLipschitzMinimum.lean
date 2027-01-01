/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LocalLipschitzGreen
import CheegerColdingNaber.Analysis.Sobolev.GradientEnergyMeasurability
import CheegerColdingNaber.Geometry.Operator.GradientEnergySupport
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! Exact local Dirichlet-energy minimization of actual smooth harmonic functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact intrinsic Lipschitz perturbation of a finite-energy local harmonic function
adds exactly its own nonnegative energy. Neither completeness nor a Ricci bound
nor smooth boundary of the open domain is required. -/
theorem integral_normGradSq_add_eq_of_harmonic_lipschitz
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hEu : IntegrableOn (normGradSqFun g u) U (riemannianVolumeMeasure I M g))
    {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    IntegrableOn (normGradSqFun g (u + φ)) U (riemannianVolumeMeasure I M g) ∧
    (∫ x in U, normGradSqFun g (u + φ) x ∂riemannianVolumeMeasure I M g) =
      (∫ x in U, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) +
        ∫ x, normGradSqFun g φ x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨hCi, hgreen⟩ :=
    integrable_inner_gradFun_and_local_lipschitz_green g hU hu hφ hφc hφU
  have hzero (x : M) (hx : x ∉ U) : gradFun g φ x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (hφU hh)))
  have hcross : (∫ x, g.inner x (gradFun g u x) (gradFun g φ x) ∂μ) = 0 := by
    rw [hgreen]
    suffices (fun x => φ x * laplacian (LeviCivita g) g u x) = fun _ => (0 : ℝ) by
      rw [this, integral_zero, neg_zero]
    funext x
    by_cases hx : x ∈ U
    · rw [hharm x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hφU hh)), zero_mul]
  have hcrossU : (∫ x in U, g.inner x (gradFun g u x) (gradFun g φ x) ∂μ) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hzero x hx, map_zero])]
    exact hcross
  have hφEi : Integrable (normGradSqFun g φ) μ :=
    integrable_normGradSq_compact_lipschitz g hφ hφc
  have hφEU : (∫ x in U, normGradSqFun g φ x ∂μ) = ∫ x, normGradSqFun g φ x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [normGradSqFun_def, hzero x hx, map_zero]
  have hadd (x : M) (hx : x ∈ U) (hφx : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x) :
      normGradSqFun g (u + φ) x =
      normGradSqFun g u x + 2 * g.inner x (gradFun g u x) (gradFun g φ x) +
        normGradSqFun g φ x := by
    have hg : gradFun g (u + φ) x = gradFun g u x + gradFun g φ x :=
      Geometry.Connection.gradFun_add g
        ((hu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        hφx
    simp only [normGradSqFun_def, hg, map_add, add_apply]
    rw [g.symm x (gradFun g φ x) (gradFun g u x)]
    ring
  have hae : (normGradSqFun g (u + φ)) =ᵐ[μ.restrict U]
      (fun x => normGradSqFun g u x + 2 * g.inner x (gradFun g u x) (gradFun g φ x) +
        normGradSqFun g φ x) := by
    filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet,
      ae_restrict_of_ae (Analysis.Sobolev.Chart.ae_mdiff_of_lip g hφ)] with x hx hφx
    exact hadd x hx hφx
  refine ⟨((hEu.add (hCi.integrableOn.const_mul 2)).add hφEi.integrableOn).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  have hsum := integral_add (hEu.add (hCi.integrableOn.const_mul 2)) hφEi.integrableOn
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add hEu (hCi.integrableOn.const_mul 2), integral_const_mul,
    hcrossU, mul_zero, add_zero, hφEU]

/-- Actual local harmonic functions minimize Dirichlet energy against every
compact intrinsic Lipschitz perturbation on the same open domain. -/
theorem integral_normGradSq_le_add_of_harmonic_lipschitz
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hEu : IntegrableOn (normGradSqFun g u) U (riemannianVolumeMeasure I M g))
    {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    (∫ x in U, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) ≤
      ∫ x in U, normGradSqFun g (u + φ) x ∂riemannianVolumeMeasure I M g := by
  rw [(integral_normGradSq_add_eq_of_harmonic_lipschitz g hU hu hharm hEu hφ hφc hφU).2]
  exact le_add_of_nonneg_right (integral_nonneg (normGradSqFun_nonneg g φ))
end DifferentialGeometry
