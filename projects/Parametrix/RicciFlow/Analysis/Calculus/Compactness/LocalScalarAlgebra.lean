/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.FiniteLinearCombination

/-! # Local smooth convergence under finite scalar algebra -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace RicciFlow.Analysis.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Subtraction preserves compact smooth convergence with smoothness only on
the actual open domain. -/
theorem mapCInfConvergence_sub_on {U : Set E} (hU : IsOpen U)
    {f g : ℕ → E → F} {f₀ g₀ : E → F}
    (hf : MapCInfConvergenceOnCompacts U f f₀)
    (hg : MapCInfConvergenceOnCompacts U g g₀)
    (hfs : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀s : ContDiffOn ℝ ∞ f₀ U)
    (hgs : ∀ n, ContDiffOn ℝ ∞ (g n) U) (hg₀s : ContDiffOn ℝ ∞ g₀ U) :
    MapCInfConvergenceOnCompacts U (fun n z => f n z - g n z) (fun z => f₀ z - g₀ z) := by
  let L : (F × F) →L[ℝ] F :=
    ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F
  have hp := mapCInfConvergence_prodMk hU hf hg hfs hf₀s hgs hg₀s
  have hh := mapCInfConvergence_clm hU L hp
    (fun n => (hfs n).prodMk (hgs n)) (hf₀s.prodMk hg₀s)
  exact hh

/-- Addition preserves compact smooth convergence with smoothness only on
the actual open domain. -/
theorem mapCInfConvergence_add_on {U : Set E} (hU : IsOpen U)
    {f g : ℕ → E → F} {f₀ g₀ : E → F}
    (hf : MapCInfConvergenceOnCompacts U f f₀)
    (hg : MapCInfConvergenceOnCompacts U g g₀)
    (hfs : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀s : ContDiffOn ℝ ∞ f₀ U)
    (hgs : ∀ n, ContDiffOn ℝ ∞ (g n) U) (hg₀s : ContDiffOn ℝ ∞ g₀ U) :
    MapCInfConvergenceOnCompacts U (fun n z => f n z + g n z) (fun z => f₀ z + g₀ z) := by
  let L : (F × F) →L[ℝ] F :=
    ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F
  have hp := mapCInfConvergence_prodMk hU hf hg hfs hf₀s hgs hg₀s
  have hh := mapCInfConvergence_clm hU L hp
    (fun n => (hfs n).prodMk (hgs n)) (hf₀s.prodMk hg₀s)
  exact hh

/-- A finite sum of scalar functions preserves compact smooth convergence with
smoothness only on the actual open domain. -/
theorem mapCInfConvergence_sum_on {U : Set E} (hU : IsOpen U)
    {f : ι → ℕ → E → ℝ} {f₀ : ι → E → ℝ}
    (h : ∀ i, MapCInfConvergenceOnCompacts U (f i) (f₀ i))
    (hf : ∀ i n, ContDiffOn ℝ ∞ (f i n) U)
    (hf₀ : ∀ i, ContDiffOn ℝ ∞ (f₀ i) U) :
    MapCInfConvergenceOnCompacts U
      (fun n x => ∑ i, f i n x) (fun x => ∑ i, f₀ i x) := by
  simpa only [smul_eq_mul, mul_one] using mapCInfConvergence_sum_smul hU
    (fun _ : ι => (1 : ℝ)) h hf hf₀

end RicciFlow.Analysis.Compactness
