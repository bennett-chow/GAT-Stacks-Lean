/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting

/-! # Monotonicity of the strong splitting tolerance -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Increasing a positive tolerance preserves a strong splitting map,
including the within-time heat equation and exact means at both new
endpoints. No heat-kernel laws or time-band nondegeneracy are required. -/
theorem IsStrongSplittingMap.mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε ε' r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsStrongSplittingMap g K T ε r p y) (hε : 0 < ε) (hee : ε ≤ ε') :
    IsStrongSplittingMap g K T ε' r p y := by
  have hsub : Icc (splittingStart T ε' r) (splittingEnd T ε' r) ⊆
      Icc (splittingStart T ε r) (splittingEnd T ε r) := by
    apply Icc_subset_Icc
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε hee)
        (sq_nonneg r)) T
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right hee (sq_nonneg r)) T
  refine ⟨fun i => (h.smooth i).mono (prod_mono hsub Subset.rfl), ?_, ?_, ?_⟩
  · intro i t ht x
    exact (h.heat i t (hsub ht) x).mono hsub
  · intro i j
    apply le_trans ?_ ((h.gram i j).trans (ENNReal.ofReal_le_ofReal hee))
    unfold splittingGramError
    exact mul_le_mul_right (lintegral_mono_set hsub) _
  · intro i t ht
    exact h.mean i t (hsub ht)

end RicciFlow.Bamler.Structure
