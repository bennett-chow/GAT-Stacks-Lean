/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Joint powers with a positive base

No extension outside the stated time set is required.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Actual joint powers are smooth wherever the base is positive. -/
theorem contMDiffOn_variable_rpow {U : Set ℝ} {u : ℝ → M → ℝ} {p : ℝ → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p U) (hpos : ∀ r ∈ U, ∀ y, 0 < u r y) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (u z.1 z.2) ^ (p z.1)) (U ×ˢ univ) := by
  have hpM : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => p z.1) (U ×ˢ univ) :=
    (contMDiffOn_iff_contDiffOn.mpr hp).comp contMDiffOn_fst (fun z hz => hz.1)
  have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Real.log (u z.1 z.2)) (U ×ˢ univ) := by
    intro z hz
    exact (Real.contDiffAt_log.mpr (hpos z.1 hz.1 z.2).ne').comp_contMDiffWithinAt
      (f := Function.uncurry u) (hu z hz)
  have he := Real.contDiff_exp.contMDiff.comp_contMDiffOn (hl.mul hpM)
  apply he.congr
  intro z hz
  exact Real.rpow_def_of_pos (hpos z.1 hz.1 z.2) _

end DifferentialGeometry.Analysis
