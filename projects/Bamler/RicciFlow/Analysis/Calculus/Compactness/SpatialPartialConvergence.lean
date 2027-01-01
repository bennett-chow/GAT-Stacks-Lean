/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.SpatialJetConvergence
import DifferentialGeometry.Tensor.Coordinates.PartialDerivative

/-! # Compact smooth convergence of actual spatial coordinate derivatives -/
set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness

namespace RicciFlow.Analysis.Compactness

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open DifferentialGeometry.Tensor.Coordinates
variable [FiniteDimensional ℝ E]

/-- Actual coordinate partial derivatives preserve joint smoothness on an open
parameter-space domain. -/
theorem contDiffOn_spatial_partialDeriv {U : Set (P × E)} (hU : IsOpen U)
    {f : P × E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun z => partialDeriv i (fun y => f (z.1, y)) z.2) U := by
  exact (contDiffOn_spatial_fderiv hU hf).clm_apply contDiffOn_const

/-- The same jointly smoothly converging functions have jointly smoothly
converging actual coordinate partial derivatives. -/
theorem mapCInfConvergence_spatial_partialDeriv {U : Set (P × E)} (hU : IsOpen U)
    {f : ℕ → P × E → ℝ} {f₀ : P × E → ℝ}
    (h : MapCInfConvergenceOnCompacts U f f₀)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U)
    (i : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts U
      (fun n z => partialDeriv i (fun y => f n (z.1, y)) z.2)
      (fun z => partialDeriv i (fun y => f₀ (z.1, y)) z.2) := by
  exact mapCInfConvergence_clm hU (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E i))
    (mapCInfConvergence_spatial_fderiv hU h hf hf₀)
    (fun n => contDiffOn_spatial_fderiv hU (hf n)) (contDiffOn_spatial_fderiv hU hf₀)

end RicciFlow.Analysis.Compactness
