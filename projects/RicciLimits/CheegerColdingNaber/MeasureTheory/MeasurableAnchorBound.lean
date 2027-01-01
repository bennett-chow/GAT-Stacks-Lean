/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteMeasureCover
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Constructing uniform anchor scales outside a small-measure exceptional set. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- The set of points admitting a local anchor slope bound is measurable.
This is the actual quantified metric condition, with no auxiliary slope API. -/
theorem measurableSet_exists_local_anchor_bound
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : X → ℝ} (hF : Continuous F) (K : ℝ) :
    MeasurableSet {x : X | ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K * dist x y} := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hazero : Tendsto a atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  let B (n : ℕ) := {x : X | ∀ y, dist x y < a n → |F x - F y| ≤ K * dist x y}
  have hB (n : ℕ) : IsClosed (B n) := by
    have heq : B n = ⋂ y : X, {x : X | a n ≤ dist x y} ∪
        {x : X | |F x - F y| ≤ K * dist x y} := by
      ext x
      simp only [B, mem_iInter, mem_union, mem_ofPred_eq]
      exact forall_congr' fun y => by
        simpa only [not_lt] using (imp_iff_not_or (a := dist x y < a n)
          (b := |F x - F y| ≤ K * dist x y))
    rw [heq]
    apply isClosed_iInter
    intro y
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).union
      (isClosed_le ((hF.sub continuous_const).abs)
        (continuous_const.mul (continuous_id.dist continuous_const)))
  have heq : {x : X | ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K * dist x y} = ⋃ n, B n := by
    ext x
    constructor
    · rintro ⟨r, hr, hxr⟩
      obtain ⟨n, hn⟩ := (hazero.eventually (gt_mem_nhds hr)).exists
      exact mem_iUnion.mpr ⟨n, fun y hy => hxr y (hy.trans hn)⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨a n, ha n, hn⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun n => (hB n).measurableSet)
end MeasureTheory
