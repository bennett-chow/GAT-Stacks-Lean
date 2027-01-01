/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteMeasureCover
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecificLimits.Basic

/-! Measurable variable anchor slopes admit a uniform scale on a large subset. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- A measurable variable slope bound and pointwise local anchor radii
produce a large measurable subset with one uniform radius, retaining the
actual slope at each anchor. No continuity of the slope function is needed. -/
theorem exists_uniform_variable_anchor_radius_large_subset
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {F : X → ℝ} (hF : Continuous F) (K : X → ℝ) (hK : Measurable K)
    {G : Set X} (hG : MeasurableSet G) (hfin : μ G ≠ ∞)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K x * dist x y)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G' ⊆ G, MeasurableSet G' ∧ μ (G \ G') < ε ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ G', ∀ y, dist x y ≤ r → |F x - F y| ≤ K x * dist x y := by
  classical
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hazero : Tendsto a atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  let B (n : ℕ) := {x : X | ∀ y, dist x y < a n → |F x - F y| ≤ K x * dist x y}
  have hB (n : ℕ) : MeasurableSet (B n) := by
    let C : Set (X × ℝ) := {p | ∀ y, dist p.1 y < a n →
      |F p.1 - F y| ≤ p.2 * dist p.1 y}
    have hC : IsClosed C := by
      have heq : C = ⋂ y : X, {p : X × ℝ | a n ≤ dist p.1 y} ∪
          {p : X × ℝ | |F p.1 - F y| ≤ p.2 * dist p.1 y} := by
        ext p
        simp only [C, mem_iInter, mem_union, mem_ofPred_eq]
        exact forall_congr' fun y => by
          simpa only [not_lt] using (imp_iff_not_or (a := dist p.1 y < a n)
            (b := |F p.1 - F y| ≤ p.2 * dist p.1 y))
      rw [heq]
      apply isClosed_iInter
      intro y
      exact (isClosed_le continuous_const (continuous_fst.dist continuous_const)).union
        (isClosed_le (((hF.comp continuous_fst).sub continuous_const).abs)
          (continuous_snd.mul (continuous_fst.dist continuous_const)))
    exact (measurable_id.prodMk hK) hC.measurableSet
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
    (fun n => hB n) hcover hε
  let N := q.sup id
  have hqB : (⋃ n ∈ q, B n) ⊆ B N := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx
    exact hmono (Finset.le_sup (f := id) hn) hxn
  refine ⟨G ∩ B N, inter_subset_left, hG.inter (hB N), ?_, a N / 2,
    div_pos (ha N) (by norm_num), ?_⟩
  · apply lt_of_le_of_lt (measure_mono ?_) hq
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxin
    exact hx.2 ⟨hx.1, hqB hxin⟩
  · intro x hx y hxy
    exact hx.2 y (hxy.trans_lt (by linarith [ha N]))
end MeasureTheory
