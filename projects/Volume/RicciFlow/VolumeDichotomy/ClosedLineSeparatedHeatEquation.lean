/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.LineCoordinateFourierLaplacian

/-! # The separated heat equation on the regular line product

In the final step of Bamler III v2, Theorem 15.50, the horizontal evolution
multiplies a solution of the one-dimensional heat equation. This calculation
uses a time-independent harmonic unit coordinate in a regular spacetime chart.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a regular chart the product of a horizontal heat solution and a real
heat solution pulled back along the line coordinate satisfies the native heat
equation. Both heat solutions are tested at the same physical time. -/
theorem closedLine_separated_heat_at_regular_point
    (g : SmoothRiemannianMetric I M) (b : C^∞⟮I, M; ℝ⟯)
    (U : ℝ → M → ℝ) (B : ℝ → ℝ → ℝ) (t : ℝ) (x : M)
    (hU : ContMDiff I 𝓘(ℝ) ∞ (U t)) (hB : ContDiff ℝ ∞ (B t))
    (hu : HasDerivAt (fun s => U s x) (laplacian (LeviCivita g) g (U t) x) t)
    (hv : HasDerivAt (fun s => B s (b x)) (deriv (deriv (B t)) (b x)) t)
    (hlap : laplacian (LeviCivita g) g (b : M → ℝ) x = 0)
    (hunit : g.inner x (gradientFun g b x) (gradientFun g b x) = 1)
    (hhorizontal : g.inner x (gradientFun g (U t) x) (gradientFun g b x) = 0) :
    HasDerivAt (fun s => U s x * B s (b x))
      (laplacian (LeviCivita g) g (fun y => U t y * B t (b y)) x) t := by
  let V := fun y => B t (b y)
  have hV : ContMDiff I 𝓘(ℝ) ∞ V := hB.contMDiff.comp b.contMDiff
  have hb := b.contMDiff.mdifferentiable (by simp)
  have hB' := hB.differentiable (by simp)
  have hB'' : Differentiable ℝ (deriv (B t)) :=
    (contDiff_infty_iff_deriv.mp hB).2.differentiable (by simp)
  have hΔ : laplacian (LeviCivita g) g V x = deriv (deriv (B t)) (b x) := by
    simpa only [V,hlap,hunit,mul_zero,mul_one,zero_add] using
      laplacian_comp (LeviCivita g) g hB' (hB'' (b x)) hb
        ((gradientFun_contMDiffAt g (b.contMDiff x)).mdifferentiableAt (by simp))
  have hgrad : gradientFun g V x = deriv (B t) (b x) • gradientFun g b x :=
    gradientFun_comp g (hB' (b x)) (hb x)
  have hUV := laplacian_mul_at (LeviCivita g) g
    (Filter.Eventually.of_forall (hU.mdifferentiable (by simp)))
    (Filter.Eventually.of_forall (hV.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g (hU x)).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (hV x)).mdifferentiableAt (by simp))
  rw [hΔ, hgrad] at hUV
  simp only [map_smul, smul_eq_mul, hhorizontal, mul_zero, add_zero] at hUV
  convert hu.mul hv using 1
  change laplacian (LeviCivita g) g (fun y => U t y * V y) x = _
  rw [hUV]
  dsimp only [V]
  ring

end RicciFlow.VolumeDichotomy
