/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineHeatModes

/-! # Mixed Fourier tests of two evolving caloric functions

On an original closed row, the splitting coordinate is itself a heat solution.
Its heat equation cancels the first spatial derivative of the line mode. The two
remaining errors measure its deviation from unit gradient and the directional
derivative of the horizontal heat evolution.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact heat residual of the mixed Gaussian test at a physical pole and time. -/
theorem closedLine_mixed_mode_residual_of_caloric_height
    (g : SmoothRiemannianMetric I M) (u w : ℝ → M → ℝ) (s k θ t : ℝ) (x : M)
    (su : ContMDiff I 𝓘(ℝ) ∞ (u t)) (sw : ContMDiff I 𝓘(ℝ) ∞ (w t))
    (hu : HasDerivAt (fun q => u q x) (laplacian (LeviCivita g) g (u t) x) t)
    (hw : HasDerivAt (fun q => w q x) (laplacian (LeviCivita g) g (w t) x) t) :
    let v (q : ℝ) (y : M) := u q y * closedLineHeatMode s k θ q (w q y)
    deriv (fun q => v q x) t - laplacian (LeviCivita g) g (v t) x =
      Real.exp (-(k ^ 2) * (t - s)) *
        (u t x * k ^ 2 * Real.cos (k * w t x - θ) *
          (g.inner x (gradientFun g (w t) x) (gradientFun g (w t) x) - 1) +
        2 * k * Real.sin (k * w t x - θ) *
          g.inner x (gradientFun g (u t) x) (gradientFun g (w t) x)) := by
  intro v
  let A := Real.exp (-(k ^ 2) * (t - s))
  let B := closedLineHeatMode s k θ t
  have lin (z : ℝ) : HasDerivAt (fun r : ℝ => k * r - θ) k z := by
    simpa using (((hasDerivAt_id z).const_mul k).sub_const θ)
  have first (z : ℝ) : HasDerivAt B (A * (-Real.sin (k * z - θ) * k)) z :=
    (lin z).cos.const_mul A
  have second (z : ℝ) : deriv (deriv B) z = A * (-(Real.cos (k * z - θ) * k) * k) := by
    rw [show deriv B = _ from funext fun r => (first r).deriv]
    exact (((lin z).sin.neg.mul_const k).const_mul A).deriv
  let V (y : M) := B (w t y)
  have smoothB : ContDiff ℝ ∞ B := by
    change ContDiff ℝ ∞ (fun z : ℝ => A * Real.cos (k * z - θ))
    fun_prop
  have sv : ContMDiff I 𝓘(ℝ) ∞ V := smoothB.contMDiff.comp sw
  have hΔ := laplacian_comp (LeviCivita g) g (fun z => (first z).differentiableAt)
    ((contDiff_infty_iff_deriv.mp smoothB).2.differentiable (by simp) (w t x))
    (sw.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (sw x)).mdifferentiableAt (by simp))
  have grad : gradientFun g V x = deriv B (w t x) • gradientFun g (w t) x :=
    gradientFun_comp g (first _).differentiableAt (sw.mdifferentiable (by simp) x)
  have prod := laplacian_mul_at (LeviCivita g) g
    (Filter.Eventually.of_forall (su.mdifferentiable (by simp)))
    (Filter.Eventually.of_forall (sv.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g (su x)).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (sv x)).mdifferentiableAt (by simp))
  change laplacian (LeviCivita g) g V x = _ at hΔ
  rw [hΔ,grad,(second _),(first _).deriv] at prod
  have dt := (hu.mul (((((hasDerivAt_id t).sub_const s).const_mul (-(k ^ 2))).exp).mul
    (((hw.const_mul k).sub_const θ).cos))).deriv
  change deriv (fun q => v q x) t = _ at dt
  change deriv (fun q => v q x) t - laplacian (LeviCivita g) g (fun y => u t y * V y) x = _
  rw [dt,prod]
  simp only [V,B,closedLineHeatMode,A,map_smul,smul_eq_mul,id_eq,Pi.mul_apply]
  ring

end RicciFlow.VolumeDichotomy
