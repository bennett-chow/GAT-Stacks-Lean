/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.FunctionalAnalysis.HilbertGluingEnergy
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! Actual geometric energy of a scalar cutoff interpolation. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise interpolation cost uses the actual gradients and the square
of the scalar mismatch. No bound on the cutoff or function energies is assumed. -/
theorem normGradSq_cutoff_mix_le (g : SmoothRiemannianMetric I M)
    {f h χ : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hχ : MDifferentiableAt I 𝓘(ℝ, ℝ) χ x)
    (hχx : χ x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    normGradSqFun g (fun y => h y + χ y * (f y - h y)) x ≤
      (1 + ε) * (χ x * normGradSqFun g f x + (1 - χ x) * normGradSqFun g h x) +
        (1 + ε⁻¹) * (f x - h x) ^ 2 * normGradSqFun g χ x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hgrad : gradFun g (fun y => h y + χ y * (f y - h y)) x =
      (χ x • gradFun g f x + (1 - χ x) • gradFun g h x) +
        (f x - h x) • gradFun g χ x := by
    have ha := Geometry.Connection.gradFun_add g hh (hχ.mul (hf.sub hh))
    simp only [Pi.mul_apply, Pi.sub_apply] at ha
    rw [ha]
    have hp := gradientFun_mul g hχ (hf.sub hh)
    simp only [Geometry.Connection.gradient_eq_gradFun, Pi.sub_apply] at hp
    change gradFun g (χ * (f - h)) x = _ at hp
    have hs := Geometry.Connection.gradFun_sub g hf hh
    change gradFun g (f - h) x = _ at hs
    rw [hp, hs]
    module
  have henergy (v : TangentSpace I x) : g.inner x v v = ‖v‖ ^ 2 :=
    real_inner_self_eq_norm_sq v
  have hn := InnerProductSpace.norm_convex_mix_add_sq_le
    (gradFun g f x) (gradFun g h x) ((f x - h x) • gradFun g χ x) hχx hε
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hn
  simp only [normGradSqFun_def, hgrad, henergy]
  convert hn using 1; ring
end DifferentialGeometry
