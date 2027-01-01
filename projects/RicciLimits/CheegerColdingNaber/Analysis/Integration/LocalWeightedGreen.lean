/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LocalGreenCompactTest
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Weighted Green identities for nonlinear local harmonic coordinates. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Nonlinear scalar composition gives the exact local weighted Green identity
for every smooth compact test, with all gradient pairings integrable. -/
theorem integrable_weighted_inner_gradFun_and_local_green
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Integrable (fun x => deriv ψ (u x) * g.inner x (gradFun g u x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, deriv ψ (u x) * g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * (deriv ψ (u x) * laplacian (LeviCivita g) g u x +
        deriv (deriv ψ) (u x) * normGradSqFun g u x)
        ∂riemannianVolumeMeasure I M g := by
  have hcomp := hψ.contMDiff.comp_contMDiffOn hu
  obtain ⟨hi, heq⟩ := integrable_inner_gradFun_and_local_green g hU hcomp hφ hφc hφU
  have hψd := hψ.differentiable (by simp)
  have hψdd : Differentiable ℝ (deriv ψ) :=
    ((hψ.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable (by simp)
  have hleft (x : M) : g.inner x (gradFun g (fun y => ψ (u y)) x) (gradFun g φ x) =
      deriv ψ (u x) * g.inner x (gradFun g u x) (gradFun g φ x) := by
    by_cases hx : x ∈ tsupport φ
    · have hd := (hu.contMDiffAt (hU.mem_nhds (hφU hx))).mdifferentiableAt (by simp)
      have hgrad := gradientFun_comp g (hψd (u x)) hd
      simp only [gradient_eq_gradFun] at hgrad
      rw [hgrad, map_smul, smul_apply, smul_eq_mul]
    · have hz := gradFun_eq_zero_of_eventuallyEq_zero g
        (notMem_tsupport_iff_eventuallyEq.mp hx)
      rw [hz, map_zero, map_zero, mul_zero]
  have hright (x : M) : φ x * laplacian (LeviCivita g) g (fun y => ψ (u y)) x =
      φ x * (deriv ψ (u x) * laplacian (LeviCivita g) g u x +
        deriv (deriv ψ) (u x) * normGradSqFun g u x) := by
    by_cases hx : x ∈ tsupport φ
    · have huat := hu.contMDiffAt (hU.mem_nhds (hφU hx))
      have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y := by
        filter_upwards [hU.mem_nhds (hφU hx)] with y hy
        exact (hu.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
      rw [laplacian_comp_at (LeviCivita g) g hψd (hψdd (u x)) hnear
        ((gradientFun_contMDiffAt g huat).mdifferentiableAt (by simp))]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  simp only [Function.comp_def] at heq
  exact ⟨hi.congr (Eventually.of_forall hleft), by simpa only [hleft, hright] using heq⟩

/-- For a local harmonic coordinate, nonlinear weighted gradient tests have
an exact formula involving its actual squared gradient and the scalar test. -/
theorem integral_weighted_inner_gradFun_eq_of_harmonic
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, deriv ψ (u x) * g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * deriv (deriv ψ) (u x) * normGradSqFun g u x
        ∂riemannianVolumeMeasure I M g := by
  rw [(integrable_weighted_inner_gradFun_and_local_green g hU hu hφ hφc hφU hψ).2]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [hharm x (hφU hx), mul_zero, zero_add, mul_assoc]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, zero_mul]
end DifferentialGeometry
