/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Recovering the original normed structure from its inner-product core

The reconstruction is equal to the original normed additive group, including
its metric, topology and bornology. This exact equality lets core-based APIs
be used with the original quantitative norm, without replacing the topology.
-/

noncomputable section
namespace InnerProductSpace
/-- Reconstructing a real inner-product space from its own core recovers the
entire original normed additive group structure. -/
theorem toCore_toNormedAddCommGroup {E : Type*} [n : NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (InnerProductSpace.toCore (𝕜 := ℝ) (E := E)).toNormedAddCommGroup = n := by
  let c := (InnerProductSpace.toCore (𝕜 := ℝ) (E := E)).toNormedAddCommGroup
  let : NormedAddCommGroup E := n
  have hn : c.toNorm = n.toNorm := by
    apply congrArg Norm.mk
    funext x
    exact (norm_eq_sqrt_real_inner x).symm
  have hm : c.toMetricSpace = n.toMetricSpace := by
    apply MetricSpace.ext
    apply congrArg Dist.mk
    funext x y
    change Real.sqrt (inner ℝ (-x + y) (-x + y)) = dist x y
    rw [← norm_eq_sqrt_real_inner, dist_eq_norm_neg_add]
  have ha : c.toAddCommGroup = n.toAddCommGroup := rfl
  have eq_of_fields (a b : NormedAddCommGroup E)
      (hn : a.toNorm = b.toNorm) (ha : a.toAddCommGroup = b.toAddCommGroup)
      (hm : a.toMetricSpace = b.toMetricSpace) : a = b := by
    cases a
    cases b
    cases hn
    cases ha
    cases hm
    rfl
  exact eq_of_fields c n hn ha hm

end InnerProductSpace
