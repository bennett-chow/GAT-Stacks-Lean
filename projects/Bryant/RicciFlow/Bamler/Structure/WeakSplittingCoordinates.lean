/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplitting

/-! # Selecting coordinates of a weak splitting map -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Any injective selection of coordinates retains the same weak splitting
bounds on the same band. Empty selections and arbitrary parameter values
are included; no additional kernel, flow or regularity assumption is used. -/
theorem IsWeakSplittingMap.reindex
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsWeakSplittingMap g K T ε r p y) (e : Fin m ↪ Fin k) :
    IsWeakSplittingMap g K T ε r p (fun i => y (e i)) := by
  refine ⟨fun i => h.smooth (e i), fun i => h.heat (e i), ?_⟩
  intro i j
  simpa only [splittingGramError, e.injective.eq_iff] using h.gram (e i) (e j)

end RicciFlow.Bamler.Structure
