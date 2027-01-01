/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimension
import RicciFlow.Bamler.Structure.WeakSplittingPoint

/-! # A dimension-only tolerance excluding excess weak splitting -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- This positive dimensional tolerance excludes every number of weak
coordinates above n, by first selecting n+1 coordinates. -/
def weakSplittingDimensionThreshold (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 2))

theorem weakSplittingDimensionThreshold_spec (n : ℕ) :
    0 < weakSplittingDimensionThreshold n ∧ weakSplittingDimensionThreshold n < 1 := by
  constructor
  · unfold weakSplittingDimensionThreshold
    positivity
  · apply (div_lt_one (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 2))).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) n]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- At a tolerance depending only on manifold dimension, actual weak
splitting cannot have more coordinates than that dimension. Signed
nonpositive indices, dimension zero and every positive radius are included.
No Ricci-flow equation or entropy bound is required. -/
theorem IsWeaklySplit.dimension_le_of_small_epsilon
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T ε r : ℝ} {p : M} {k : ℤ}
    (h : IsWeaklySplit g K T ε r p k)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T ε r) (hTb : T ≤ b) (hε : 0 < ε) (hr : 0 < r)
    (hsmall : ε ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E)) :
    k ≤ (Module.finrank ℝ E : ℤ) := by
  by_contra hbad
  let n := Module.finrank ℝ E
  have hn : ((n + 1 : ℕ) : ℤ) ≤ k := by omega
  obtain ⟨y, hy⟩ := h.mono_dimension hn
  have hy' : IsWeakSplittingMap g K T ε r p (y : Fin (n + 1) → ℝ → M → ℝ) := by
    simpa only [Int.toNat_natCast] using hy
  have hεone : ε < 1 := hsmall.trans_lt (weakSplittingDimensionThreshold_spec n).2
  have hlower := hy'.epsilon_sq_lower_bound_of_finrank_lt hK hg ha hTb hε hεone hr
    (Nat.lt_succ_self n)
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
  have hcap : ε * (2 * ((n : ℝ) + 2)) ≤ 1 := (le_div_iff₀ hden).mp hsmall
  have hcapsq := pow_le_pow_left₀ (mul_nonneg hε.le hden.le) hcap 2
  have hlow : 1 ≤ ε ^ 2 * (((n : ℝ) + 1) ^ 2 + 1) := by
    have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 + 1)).mp hlower
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hgap : ((n : ℝ) + 1) ^ 2 + 1 < 4 * ((n : ℝ) + 2) ^ 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hstrict := mul_lt_mul_of_pos_left hgap (sq_pos_of_pos hε)
  nlinarith only [hcapsq, hlow, hstrict]

end RicciFlow.Bamler.Structure
