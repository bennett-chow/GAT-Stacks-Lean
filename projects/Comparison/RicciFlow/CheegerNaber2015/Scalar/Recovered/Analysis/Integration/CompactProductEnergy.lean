/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Operator.GradientEnergySupport
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! Exact compact-product energy identity, valid on noncompact manifolds. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Exact cutoff-product energy: only the cutoff must have compact support. -/
theorem integral_normGradSq_mul_eq
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) :
    (∫ x, normGradSqFun g (fun y => φ y * u y) x ∂riemannianVolumeMeasure I M g) =
      -(∫ x, (φ x) ^ 2 * u x * ΔG g ⟨u, hu⟩ x ∂riemannianVolumeMeasure I M g) +
      ∫ x, (u x) ^ 2 * normGradSqFun g φ x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let ψ := fun x => φ x ^ 2 * u x
  have hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := (hφ.pow 2).mul hu
  have hφsq : HasCompactSupport (fun x => φ x * φ x) := hφc.mul_right
  have hψc : HasCompactSupport ψ := by
    simpa only [ψ, pow_two, Pi.mul_apply] using! hφsq.mul_right (f' := u)
  have hprod (x : M) : normGradSqFun g (fun y => φ y * u y) x =
      g.inner x (gradFun g u x) (gradFun g ψ x) + u x ^ 2 * normGradSqFun g φ x := by
    have ha := gradientFun_mul g (hφ.mdifferentiableAt (by simp) (x := x))
      (hu.mdifferentiableAt (by simp) (x := x))
    have hφ2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => φ y ^ 2) x :=
      (hφ.mdifferentiableAt (by simp) (x := x)).pow 2
    have hb : gradientFun g (fun y => φ y ^ 2 * u y) x =
        φ x ^ 2 • gradientFun g u x + u x • gradientFun g (fun y => φ y ^ 2) x :=
      gradientFun_mul g hφ2 (hu.mdifferentiableAt (by simp) (x := x))
    rw [gradientFun_pow g 1 (hφ.mdifferentiableAt (by simp) (x := x))] at hb
    simp only [gradient_eq_gradFun] at ha hb
    simp only [normGradSqFun_def, ha, ψ, hb, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x (gradFun g φ x) (gradFun g u x)]
    norm_num
    ring
  have hEi : Integrable (fun x => normGradSqFun g (fun y => φ y * u y) x) μ :=
    (normGradSqFun_contMDiff g (hφ.mul hu)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hφc.mul_right)
  have hRi : Integrable (fun x => u x ^ 2 * normGradSqFun g φ x) μ :=
    ((hu.continuous.pow 2).mul
      (normGradSqFun_contMDiff g hφ).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hφc).mul_left
  have hCi : Integrable (fun x => g.inner x (gradFun g u x) (gradFun g ψ x)) μ := by
    apply (hEi.sub hRi).congr
    exact Eventually.of_forall (fun x => by dsimp only [Pi.sub_apply]; linarith only [hprod x])
  simp_rw [hprod]
  rw [integral_add hCi hRi,
    integral_inner_gradFun_eq_neg_integral_test_laplacian g hu hψ hψc]
end DifferentialGeometry
