/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
/-! # Pointwise limits of nonexpansive maps from a dense set
No nonemptiness, separability or finite-diameter assumption is required.
-/
open Set Filter
open scoped ENNReal Topology
namespace LipschitzWith
/-- A sequence of nonexpansive maps that is pointwise Cauchy on a dense set
is pointwise Cauchy everywhere. The target may have infinite distances. -/
theorem cauchySeq_of_dense_one
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {s : Set X} (hs : Dense s) {f : ℕ → X → Y}
    (hf : ∀ n, LipschitzWith 1 (f n))
    (hc : ∀ x ∈ s, CauchySeq (fun n => f n x)) (x : X) :
    CauchySeq (fun n => f n x) := by
  apply EMetric.cauchySeq_iff.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨y, hy, hxy⟩ := EMetric.mem_closure_iff.mp (hs x) (ε / 3) hthird
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp (hc y hy) (ε / 3) hthird
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmxy : edist (f m x) (f m y) < ε / 3 :=
    (by simpa using hf m x y : edist (f m x) (f m y) ≤ edist x y).trans_lt hxy
  have hnyx : edist (f n y) (f n x) < ε / 3 := by
    rw [edist_comm]
    exact (by simpa using hf n x y :
      edist (f n x) (f n y) ≤ edist x y).trans_lt hxy
  calc
    edist (f m x) (f n x) ≤
        edist (f m x) (f m y) + edist (f m y) (f n y) + edist (f n y) (f n x) :=
      edist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := ENNReal.add_lt_add
      (ENNReal.add_lt_add hmxy (hN m hm n hn)) hnyx
    _ = ε := ENNReal.add_thirds ε

/-- In a complete target, dense-set pointwise Cauchy convergence of
nonexpansive maps produces an actual nonexpansive limit on the whole domain. -/
theorem exists_pointwise_limit_of_dense_one
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {s : Set X} (hs : Dense s) {f : ℕ → X → Y}
    (hf : ∀ n, LipschitzWith 1 (f n))
    (hc : ∀ x ∈ s, CauchySeq (fun n => f n x)) :
    ∃ g : X → Y, LipschitzWith 1 g ∧ ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  have hex : ∀ x, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) :=
    fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_dense_one hs hf hc x)
  choose g hg using hex
  refine ⟨g, ?_, hg⟩
  exact (isClosed_setOfPred_lipschitzWith 1).mem_of_tendsto
    (tendsto_pi_nhds.mpr hg) (Eventually.of_forall hf)
end LipschitzWith
