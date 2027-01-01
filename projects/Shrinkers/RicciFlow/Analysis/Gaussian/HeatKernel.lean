/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.EuclideanDensity
import RicciFlow.Analysis.Parabolic.EuclideanHeatKernel

/-! # Gaussian variance and the geometric heat kernel -/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Gaussian
open DifferentialGeometry.Analysis.Parabolic.Euclidean

theorem euclideanGaussianDensity_two_time_eq_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanGaussianDensity (2 * t) x = heatKernel t x := by
  rw [heatKernel_eq_rpow ht x]
  simp only [euclideanGaussianDensity, finrank_euclideanSpace, Fintype.card_fin]
  congr 2 <;> ring
end RicciFlow.Analysis.Gaussian
