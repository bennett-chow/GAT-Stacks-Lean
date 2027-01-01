/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingMonotonicity
import RicciFlow.Bamler.Structure.WeakSplittingCoordinates
import Mathlib.Data.Fin.Embedding

/-! # Monotonicity of weak splitting at a point -/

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

/-- Increasing a positive tolerance preserves existence of actual weak
splitting coordinates, including degenerate and empty target bands. -/
theorem IsWeaklySplit.mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε ε' r : ℝ} {p : M} {k : ℤ}
    (h : IsWeaklySplit g K T ε r p k) (hε : 0 < ε) (hee : ε ≤ ε') :
    IsWeaklySplit g K T ε' r p k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy.mono hε hee⟩

/-- Weak splitting in k signed dimensions implies weak splitting in
every smaller signed dimension, including the nonpositive convention. -/
theorem IsWeaklySplit.mono_dimension
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k m : ℤ}
    (h : IsWeaklySplit g K T ε r p k) (hmk : m ≤ k) :
    IsWeaklySplit g K T ε r p m := by
  obtain ⟨y, hy⟩ := h
  have hn : m.toNat ≤ k.toNat := by omega
  exact ⟨_, hy.reindex (Fin.castLEEmb hn)⟩

end RicciFlow.Bamler.Structure
