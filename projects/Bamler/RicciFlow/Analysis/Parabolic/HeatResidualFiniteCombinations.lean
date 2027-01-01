/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatResidualDifference
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity

/-! # Heat residuals of finite scalar combinations -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual heat residual is linear in finite, time-independent scalar
combinations. No kernel, flow equation, compactness or connectedness is needed. -/
theorem heat_residual_sum_mul {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (u : ι → ℝ → M → ℝ) {t : ℝ} {x : M}
    (hu : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i t))
    (ht : ∀ i, DifferentiableAt ℝ (fun r => u i r x) t) (a : ι → ℝ) :
    deriv (fun r => ∑ i, a i * u i r x) t -
      laplacian (LeviCivita g) g (fun y => ∑ i, a i * u i t y) x =
        ∑ i, a i * (deriv (fun r => u i r x) t - laplacian (LeviCivita g) g (u i t) x) := by
  classical
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (ht i).hasDerivAt.const_mul (a i))
  have hc (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun y => a i * u i t y) :=
    contMDiff_const.mul (hu i)
  have hl := laplacian_finset_sum_at (LeviCivita g) g Finset.univ
    (fun i _ => Filter.Eventually.of_forall (fun y => (hc i).mdifferentiableAt (by simp)))
    (fun i _ => gradientFun_mdiffAt g (hc i) x)
  have hli (i : ι) : laplacian (LeviCivita g) g (fun y => a i * u i t y) x =
      a i * laplacian (LeviCivita g) g (u i t) x := by
    have hh := laplacian_smul_at (LeviCivita g) g (a i)
      (Filter.Eventually.of_forall (fun y => (hu i).mdifferentiableAt (by simp)))
      (gradientFun_mdiffAt g (hu i) x)
    have he : a i • u i t = (fun y => a i * u i t y) := by
      funext y
      rfl
    rw [he] at hh
    exact hh
  rw [hd.deriv, hl]
  simp_rw [hli]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Absolute coefficients control the heat error of a finite combination,
including signed or zero coefficients and empty families. -/
theorem abs_heat_residual_sum_mul_le {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (u : ι → ℝ → M → ℝ) {t : ℝ} {x : M}
    (hu : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i t))
    (ht : ∀ i, DifferentiableAt ℝ (fun r => u i r x) t) (a : ι → ℝ) :
    |deriv (fun r => ∑ i, a i * u i r x) t -
      laplacian (LeviCivita g) g (fun y => ∑ i, a i * u i t y) x| ≤
        ∑ i, |a i| * |deriv (fun r => u i r x) t - laplacian (LeviCivita g) g (u i t) x| := by
  rw [heat_residual_sum_mul g u hu ht a]
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
    (fun i => a i * (deriv (fun r => u i r x) t - laplacian (LeviCivita g) g (u i t) x))
    Finset.univ

end RicciFlow.Analysis.Parabolic
