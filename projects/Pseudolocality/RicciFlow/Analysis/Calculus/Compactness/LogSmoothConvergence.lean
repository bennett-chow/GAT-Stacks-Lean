/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPostcomposition
import RicciFlow.Analysis.Calculus.Compactness.PositiveUniformLimits
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Smooth logarithms of a positive compact smooth limit -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]

/-- Smooth convergence to a positive scalar limit passes through the actual
real logarithm. No positivity assumption on the whole input sequence is needed:
positivity holds eventually on each compact neighborhood. -/
theorem mapCInfConvergenceOnCompacts_log_of_positive_limit
    {U : Set E} (hU : IsOpen U) (f : ℕ → E → ℝ) (g : E → ℝ)
    (hconv : MapCInfConvergenceOnCompacts U f g)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U)
    (hg : ContDiffOn ℝ ∞ g U) (hpos : ∀ x ∈ U, 0 < g x) :
    MapCInfConvergenceOnCompacts U (fun n x => Real.log (f n x)) (fun x => Real.log (g x)) := by
  apply mapCInfConvergenceOnCompacts_postcomp_of_limit_mapsTo hU isOpen_Ioi
    f g Real.log hconv hf hg
  · intro y hy
    exact (Real.contDiffAt_log.mpr (ne_of_gt hy)).contDiffWithinAt
  · exact hpos

omit [LocallyCompactSpace E] in
/-- On each compact set, the same positive smooth limit controls a common
positive lower bound for all sufficiently late inputs. -/
theorem mapCInfConvergenceOnCompacts_eventual_positive_lower_bound
    {U : Set E} (f : ℕ → E → ℝ) (g : E → ℝ)
    (hconv : MapCInfConvergenceOnCompacts U f g)
    (hg : ContinuousOn g U) (hpos : ∀ x ∈ U, 0 < g x)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ K, δ ≤ g x) ∧
      ∀ᶠ n in atTop, ∀ x ∈ K, δ ≤ f n x := by
  exact exists_eventual_positive_lower_bound_of_uniform_limit hK
    (hg.mono hKU) (fun x hx => hpos x (hKU hx))
    (tendstoUniformlyOn_of_cPConvergence (hconv K hK hKU 0))

end RicciFlow.Analysis.Calculus.Compactness
