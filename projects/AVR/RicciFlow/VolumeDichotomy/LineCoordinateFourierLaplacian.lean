/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Genuine intrinsic Fourier Laplacian for a harmonic unit line coordinate -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- True intrinsic chain rule at a harmonic unit-gradient coordinate. -/
theorem laplacian_cos_harmonic_unit_coordinate
    (g : SmoothRiemannianMetric I M) (b : C^∞⟮I, M; ℝ⟯) (k a : ℝ) (x : M)
    (hlap : laplacian (LeviCivita g) g (b : M → ℝ) x = 0)
    (hunit : g.inner x (gradientFun g b x) (gradientFun g b x) = 1) :
    laplacian (LeviCivita g) g (fun y => Real.cos (k*(b y-a))) x =
      -k^2 * Real.cos (k*(b x-a)) := by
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
  rw [(hd1 (b x)).deriv,heq,(hd2 (b x)).deriv,hlap,hunit] at hcomp
  simpa [φ] using hcomp
end RicciFlow.VolumeDichotomy
