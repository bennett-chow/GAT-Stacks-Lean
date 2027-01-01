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

/-- Pointwise local slope bounds with a fixed constant produce a measurable
large subset with one uniform positive anchor radius. No uniform radius or
large subset is assumed. This is the constant-slope preparation needed before
the density-to-coarse-slope theorem. -/
theorem exists_uniform_anchor_radius_large_subset
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {F : X → ℝ} (hF : Continuous F) {K : ℝ≥0}
    {G : Set X} (hG : MeasurableSet G) (hfin : μ G ≠ ∞)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ (K : ℝ) * dist x y)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G' ⊆ G, MeasurableSet G' ∧ μ (G \ G') < ε ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ G', ∀ y, dist x y ≤ r → |F x - F y| ≤ (K : ℝ) * dist x y := by
  classical
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hazero : Tendsto a atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  let B (n : ℕ) := {x : X | ∀ y, dist x y < a n → |F x - F y| ≤ (K : ℝ) * dist x y}
  have hB (n : ℕ) : IsClosed (B n) := by
    have heq : B n = ⋂ y : X, {x : X | a n ≤ dist x y} ∪
        {x : X | |F x - F y| ≤ (K : ℝ) * dist x y} := by
      ext x
      simp only [B, mem_iInter, mem_union, mem_ofPred_eq]
      exact forall_congr' fun y => by
        simpa only [not_lt] using (imp_iff_not_or (a := dist x y < a n)
          (b := |F x - F y| ≤ (K : ℝ) * dist x y))
    rw [heq]
    apply isClosed_iInter
    intro y
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).union
      (isClosed_le ((hF.sub continuous_const).abs)
        (continuous_const.mul (continuous_id.dist continuous_const)))
  have hmono : Monotone B := by
    intro m n hmn x hx y hy
    apply hx y
    apply hy.trans_le
    dsimp only [a]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hcover : μ (G \ ⋃ n, B n) = 0 := by
    have hsub : G ⊆ ⋃ n, B n := by
      intro x hx
      obtain ⟨r, hr, hxy⟩ := hlocal x hx
      obtain ⟨n, hn⟩ := (hazero.eventually (gt_mem_nhds hr)).exists
      exact mem_iUnion.mpr ⟨n, fun y hy => hxy y (hy.trans hn)⟩
    rw [sdiff_eq_empty.mpr hsub, measure_empty]
  obtain ⟨q, hq⟩ := exists_finset_measure_sdiff_lt μ hG hfin B
    (fun n => (hB n).measurableSet) hcover hε
  let N := q.sup id
  have hqB : (⋃ n ∈ q, B n) ⊆ B N := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx
    exact hmono (Finset.le_sup (f := id) hn) hxn
  refine ⟨G ∩ B N, inter_subset_left, hG.inter (hB N).measurableSet, ?_, a N / 2,
    div_pos (ha N) (by norm_num), ?_⟩
  · apply lt_of_le_of_lt (measure_mono ?_) hq
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxin
    exact hx.2 ⟨hx.1, hqB hxin⟩
  · intro x hx y hxy
    exact hx.2 y (hxy.trans_lt (by linarith [ha N]))
end MeasureTheory
