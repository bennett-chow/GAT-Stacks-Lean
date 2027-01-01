/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplitting
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import Mathlib.Data.Fin.Embedding

/-! # Strong splitting with the source's signed dimension convention

Bamler III, arXiv:2009.03243v2, `Def_strong_splitting_map`.
Nonpositive dimensions use the empty coordinate family, as in the weak
predicate. Coordinate selection supplies the dimension monotonicity
needed for the nested quantitative strata.
-/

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

/-- Existence of actual strong splitting coordinates, with the source
convention that every nonpositive dimension uses no coordinates. -/
def IsStronglySplit (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) (k : ℤ) : Prop :=
  ∃ y : Fin k.toNat → ℝ → M → ℝ, IsStrongSplittingMap g K T ε r p y

/-- The source's nonpositive-dimensional convention is unconditional. -/
theorem isStronglySplit_of_nonpos
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {k : ℤ} (hk : k ≤ 0) :
    IsStronglySplit g K T ε r p k := by
  unfold IsStronglySplit
  rw [Int.toNat_eq_zero.mpr hk]
  exact ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

/-- Injective coordinate selection preserves the strong-map contract
with identical scale and tolerance, without any kernel or flow laws. -/
theorem IsStrongSplittingMap.reindex
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsStrongSplittingMap g K T ε r p y) (e : Fin m ↪ Fin k) :
    IsStrongSplittingMap g K T ε r p (fun i => y (e i)) := by
  refine ⟨fun i => h.smooth (e i), fun i => h.heat (e i), ?_, fun i => h.mean (e i)⟩
  intro i j
  simpa only [splittingGramError, e.injective.eq_iff] using h.gram (e i) (e j)

/-- Strong splitting persists when a positive tolerance is increased. -/
theorem IsStronglySplit.mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε ε' r : ℝ} {p : M} {k : ℤ}
    (h : IsStronglySplit g K T ε r p k) (hε : 0 < ε) (hee : ε ≤ ε') :
    IsStronglySplit g K T ε' r p k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy.mono hε hee⟩

/-- A point split in k signed dimensions is split in every smaller
signed dimension, including the nonpositive conventions. -/
theorem IsStronglySplit.mono_dimension
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k m : ℤ}
    (h : IsStronglySplit g K T ε r p k) (hmk : m ≤ k) :
    IsStronglySplit g K T ε r p m := by
  obtain ⟨y, hy⟩ := h
  have hn : m.toNat ≤ k.toNat := by omega
  exact ⟨_, hy.reindex (Fin.castLEEmb hn)⟩

/-- On a nondegenerate splitting band, every strongly split point is
weakly split with exactly the same dimension, radius and tolerance. -/
theorem IsStronglySplit.isWeaklySplit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℤ}
    (h : IsStronglySplit g K T ε r p k) (hε : 0 < ε) (hεone : ε < 1) (hr : 0 < r) :
    IsWeaklySplit g K T ε r p k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy.isWeakSplittingMap hε hεone hr⟩

end RicciFlow.Bamler.Structure
