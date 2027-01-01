/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LineCoordinateFourierLaplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Actual cosine eigenfunctions recover harmonic unit-gradient geometry -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The genuine intrinsic chain rule before imposing any harmonic or unit
condition on the coordinate. -/
theorem laplacian_cos_coordinate
    (g : SmoothRiemannianMetric I M) (b : C^∞⟮I, M; ℝ⟯) (k a : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun y => Real.cos (k*(b y-a))) x =
      (-Real.sin (k*(b x-a))*k) * laplacian (LeviCivita g) g b x +
        (-k^2*Real.cos (k*(b x-a))) *
          g.inner x (gradientFun g b x) (gradientFun g b x) := by
  let φ := fun r : ℝ => Real.cos (k*(r-a))
  have hd1 (r : ℝ) : HasDerivAt φ (-Real.sin (k*(r-a))*k) r := by
    simpa [φ,mul_comm] using (((hasDerivAt_id r).sub_const a).const_mul k).cos
  have heq : deriv φ = fun r => -Real.sin (k*(r-a))*k := funext fun r => (hd1 r).deriv
  have hd2 (r : ℝ) : HasDerivAt (fun r => -Real.sin (k*(r-a))*k)
      (-k^2*Real.cos (k*(r-a))) r := by
    have hlin : HasDerivAt (fun r : ℝ => k*(r-a)) k r := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id r).sub_const a).const_mul k
    have hh := hlin.sin.neg.mul_const k
    convert hh using 1; first | rfl | ring
  have hcomp := laplacian_comp (LeviCivita g) g
    (fun r => (hd1 r).differentiableAt)
    (by rw [heq]; exact (hd2 (b x)).differentiableAt)
    (b.contMDiff.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (b.contMDiff x)).mdifferentiableAt (by simp))
  rw [(hd1 (b x)).deriv,heq,(hd2 (b x)).deriv] at hcomp
  exact hcomp

/-- The actual elliptic cosine-mode identities at all phases force precisely
harmonicity and unit norm of the actual gradient. -/
theorem harmonic_unit_of_cos_eigenfunctions
    (g : SmoothRiemannianMetric I M) (b : C^∞⟮I, M; ℝ⟯) (x : M)
    (hmodes : ∀ a : ℝ,
      laplacian (LeviCivita g) g (fun y => Real.cos (b y-a)) x = -Real.cos (b x-a)) :
    laplacian (LeviCivita g) g b x = 0 ∧
      g.inner x (gradientFun g b x) (gradientFun g b x) = 1 := by
  have hformula (a : ℝ) :
      laplacian (LeviCivita g) g (fun y => Real.cos (b y-a)) x =
        -Real.sin (b x-a) * laplacian (LeviCivita g) g b x +
          -Real.cos (b x-a) * g.inner x (gradientFun g b x) (gradientFun g b x) := by
    simpa only [one_mul,one_pow,mul_one,neg_mul] using laplacian_cos_coordinate g b 1 a x
  have hzero := hmodes (b x)
  rw [hformula] at hzero
  simp only [sub_self,Real.sin_zero,Real.cos_zero,neg_zero,zero_mul,zero_add] at hzero
  have hnorm : g.inner x (gradientFun g b x) (gradientFun g b x) = 1 := by linarith
  have hhalf := hmodes (b x-Real.pi/2)
  rw [hformula] at hhalf
  have hangle : b x-(b x-Real.pi/2) = Real.pi/2 := by ring
  rw [hangle,Real.sin_pi_div_two,Real.cos_pi_div_two] at hhalf
  refine ⟨?_,hnorm⟩
  linarith
end RicciFlow.VolumeDichotomy
