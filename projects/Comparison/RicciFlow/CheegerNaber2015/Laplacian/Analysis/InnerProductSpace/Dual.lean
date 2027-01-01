/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The real Hilbert-space inner product on the continuous dual, preserving
its existing operator norm. -/
noncomputable section
open InnerProductSpace

/-- The real continuous dual inherits its Hilbert inner product through the
Riesz isometry. Its norm remains the canonical operator norm. -/
instance StrongDual.instInnerProductSpaceReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : InnerProductSpace ℝ (StrongDual ℝ E) where
  inner f h := inner ℝ ((toDual ℝ E).symm f) ((toDual ℝ E).symm h)
  norm_sq_eq_re_inner f := by
    change ‖f‖ ^ 2 = inner ℝ ((toDual ℝ E).symm f) ((toDual ℝ E).symm f)
    rw [real_inner_self_eq_norm_sq, (toDual ℝ E).symm.norm_map]
  conj_inner_symm f h := by
    simp only [conj_trivial]
    exact real_inner_comm _ _
  add_left f h j := by rw [map_add, inner_add_left]
  smul_left f h r := by rw [map_smul, real_inner_smul_left]; rfl
