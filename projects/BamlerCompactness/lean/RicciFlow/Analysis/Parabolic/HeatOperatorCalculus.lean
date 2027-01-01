/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.OnePointComparison
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Time amplitudes and scalar composition of the geometric heat operator
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem heatOperator_time_mul (g : ℝ → SmoothRiemannianMetric I M)
    {A : ℝ → ℝ} {u : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hA : DifferentiableAt ℝ A t) (hut : DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u t) x) :
    heatOperator g (fun s y => A s * u s y) t x =
      deriv A t * u t x + A t * heatOperator g u t x := by
  have hspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hus).mono
      fun _ hy => hy.mdifferentiableAt (by norm_num)
  have hgrad := (gradientFun_contMDiffAt_one (g t) hus).mdifferentiableAt (by norm_num)
  have hlap := laplacian_smul_at (LeviCivita (g t)) (g t) (A t) hspace hgrad
  change laplacian (LeviCivita (g t)) (g t) (fun y => A t * u t y) x =
    A t * laplacian (LeviCivita (g t)) (g t) (u t) x at hlap
  unfold heatOperator
  rw [(hA.hasDerivAt.fun_mul hut.hasDerivAt).deriv,hlap]
  ring

theorem heatOperator_comp (g : ℝ → SmoothRiemannianMetric I M)
    {φ : ℝ → ℝ} {u : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hφ : Differentiable ℝ φ) (hφ' : DifferentiableAt ℝ (deriv φ) (u t x))
    (hut : DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u t) x) :
    heatOperator g (fun s y => φ (u s y)) t x =
      deriv φ (u t x) * heatOperator g u t x -
        deriv (deriv φ) (u t x) *
          (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) := by
  have hspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hus).mono
      fun _ hy => hy.mdifferentiableAt (by norm_num)
  have hgrad := (gradientFun_contMDiffAt_one (g t) hus).mdifferentiableAt (by norm_num)
  have hlap := laplacian_comp_at (LeviCivita (g t)) (g t) hφ hφ' hspace hgrad
  have hd := ((hφ (u t x)).hasDerivAt.comp t hut.hasDerivAt).deriv
  simp only [Function.comp_def] at hd
  unfold heatOperator
  dsimp only
  rw [hd,hlap]
  ring
theorem heatOperator_time_exp_nonpos (g : ℝ → SmoothRiemannianMetric I M)
    {C : ℝ} (hC : 0 ≤ C) (a t : ℝ) (x : M) :
    heatOperator g (fun s _ => Real.exp (-C*(s-a))) t x ≤ 0 := by
  have hd : HasDerivAt (fun s => Real.exp (-C*(s-a)))
      (Real.exp (-C*(t-a))*(-C)) t := by
    simpa only [id_eq,mul_one] using
      ((((hasDerivAt_id t).sub_const a).const_mul (-C)).exp)
  unfold heatOperator
  rw [hd.deriv,laplacian_const,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hC)

end DifferentialGeometry.Analysis.Parabolic
