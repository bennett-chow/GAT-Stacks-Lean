/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatResidualFiniteCombinations

/-! # Finite combinations of heat residuals within a time domain -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The finite heat-residual identity within the original time domain.
Only within-time differentiability and smooth spatial slices are needed;
the functions need not be regular outside the time domain. -/
theorem heat_residualWithin_sum_mul {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (u : ι → ℝ → M → ℝ) {J : Set ℝ} {t : ℝ} {x : M}
    (hJ : UniqueDiffWithinAt ℝ J t) (hu : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i t))
    (ht : ∀ i, DifferentiableWithinAt ℝ (fun r => u i r x) J t) (a : ι → ℝ) :
    derivWithin (fun r => ∑ i, a i * u i r x) J t -
      laplacian (LeviCivita g) g (fun y => ∑ i, a i * u i t y) x =
        ∑ i, a i * (derivWithin (fun r => u i r x) J t -
          laplacian (LeviCivita g) g (u i t) x) := by
  classical
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => (ht i).hasDerivWithinAt.const_mul (a i))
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
  rw [hd.derivWithin hJ, hl]
  simp_rw [hli]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end RicciFlow.Analysis.Parabolic
