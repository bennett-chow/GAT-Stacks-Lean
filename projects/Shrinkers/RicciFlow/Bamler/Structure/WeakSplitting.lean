/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting

/-! # The weak splitting map contract

Bamler III, arXiv:2009.03243v2, `Def_weak_splitting_map`. Nonnegative
extended integrals exclude divergent real-integral artifacts. Within
derivatives make the contract intrinsic to the stated closed time band.
There is no mean-zero condition in the weak definition.
-/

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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scale-normalized heat-residual error on the actual closed band. -/
def splittingHeatError (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) (u : ℝ → M → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r⁻¹ *
    ∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫⁻ x, ENNReal.ofReal |derivWithin (fun s => u s x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t - sliceLaplacian g t (u t) x|
          ∂conjugateKernelMeasure g K T p t

/-- The two errors in the source's weak splitting definition, together
with smoothness of the actual coordinate functions. -/
structure IsWeakSplittingMap (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ) : Prop where
  /-- Smoothness on the stated closed band. -/
  smooth : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
    (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)
  /-- The normalized heat-residual error. -/
  heat : ∀ i, splittingHeatError g K T ε r p (y i) ≤ ENNReal.ofReal ε
  /-- The normalized gradient Gram error. -/
  gram : ∀ i j, splittingGramError g K T ε r p y i j ≤ ENNReal.ofReal ε

/-- Existence of an actual weak splitting map. Signed dimensions are
used because the source's quantitative strata also ask for k-1 factors;
nonpositive dimensions have the empty coordinate family. -/
def IsWeaklySplit (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) (k : ℤ) : Prop :=
  ∃ y : Fin k.toNat → ℝ → M → ℝ, IsWeakSplittingMap g K T ε r p y

/-- The source convention: weak splitting is vacuous in every
nonpositive dimension, without imposing parameter or flow assumptions. -/
theorem isWeaklySplit_of_nonpos
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {k : ℤ} (hk : k ≤ 0) :
    IsWeaklySplit g K T ε r p k := by
  unfold IsWeaklySplit
  rw [Int.toNat_eq_zero.mpr hk]
  exact ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i⟩⟩

/-- A strong splitting map is weak on the same band and at the same scale. -/
theorem IsStrongSplittingMap.isWeakSplittingMap
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsStrongSplittingMap g K T ε r p y)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) :
    IsWeakSplittingMap g K T ε r p y := by
  refine ⟨h.smooth, ?_, h.gram⟩
  intro i
  have hsd := (splitting_time_order (T := T) hε₀ hε₁ hr).1
  have hz : (∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫⁻ x, ENNReal.ofReal |derivWithin (fun s => y i s x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t -
          sliceLaplacian g t (y i t) x| ∂conjugateKernelMeasure g K T p t) = 0 := by
    calc
      _ = ∫⁻ _t in Icc (splittingStart T ε r) (splittingEnd T ε r), (0 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        have he (x : M) := (h.heat i t ht x).derivWithin (uniqueDiffOn_Icc hsd t ht)
        simp only [he, sub_self, abs_zero, ENNReal.ofReal_zero, lintegral_zero]
      _ = 0 := lintegral_zero
  simp only [splittingHeatError, hz, mul_zero]
  exact bot_le

end RicciFlow.Bamler.Structure
