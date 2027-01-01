/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Topology.MetricSpace.LipschitzProduct
import Mathlib.Topology.PartitionOfUnity
import RicciFlow.Analysis.Estimates.MetricTestRecovery

/-! Quantitative finite Lipschitz partitions. The canonical partition of a bump
covering inherits explicit Lipschitz bounds. Finite ball covers on proper
metric spaces give compactly supported weights, and bounded local Lipschitz
functions can be glued with a controlled global constant. -/

noncomputable section
open Set
open scoped NNReal Topology

private theorem lipschitzWith_prod_unit
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) {F : ι → X → ℝ} {C : ι → ℝ≥0}
    (hF : ∀ i ∈ s, LipschitzWith (C i) (F i))
    (hbound : ∀ i ∈ s, ∀ x, |F i x| ≤ 1) :
    LipschitzWith (∑ i ∈ s, C i) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have htail := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hbound j (Finset.mem_insert_of_mem hj))
    have hprod (x : X) : ‖∏ j ∈ s, F j x‖ ≤ (1 : ℝ≥0) := by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j hj =>
        hbound j (Finset.mem_insert_of_mem hj) x
    have hp := lipschitzWith_mul_of_support_bound (A := 1) (B := 1)
      (hF i (Finset.mem_insert_self i s)) htail
      (fun x => by
        simpa only [Real.norm_eq_abs, NNReal.coe_one] using
          hbound i (Finset.mem_insert_self i s) x) (fun x _ => hprod x)
    simpa only [one_mul, Finset.sum_insert hi, Finset.prod_insert hi] using hp

namespace BumpCovering

/-- The canonical finite partition inherits quantitative Lipschitz control from
its bumps. The support of each weight remains inside the corresponding bump. -/
theorem lipschitzWith_toPartitionOfUnity
    {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {S : Set X}
    (b : BumpCovering ι X S) (C : ι → ℝ≥0)
    (hb : ∀ i, LipschitzWith (C i) (b i)) (i : ι) :
    LipschitzWith (2 * ∑ j, C j) (b.toPartitionOfUnity i) := by
  classical
  let t := Finset.univ.filter (fun j => WellOrderingRel j i)
  have hcomp (j : ι) : LipschitzWith (C j) (fun x => 1 - b j x) := by
    simpa only [zero_add] using (LipschitzWith.const (1 : ℝ)).sub (hb j)
  have hcomp01 (j : ι) (x : X) : |1 - b j x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (b.le_one j x))]
    linarith only [b.nonneg j x]
  have ht := lipschitzWith_prod_unit t (fun j _ => hcomp j) (fun j _ => hcomp01 j)
  have hprod (x : X) : ‖∏ j ∈ t, (1 - b j x)‖ ≤ (1 : ℝ≥0) := by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => hcomp01 j x
  have hp := lipschitzWith_mul_of_support_bound (A := 1) (B := 1) (hb i) ht
    (fun x => by
      simpa only [Real.norm_of_nonneg (b.nonneg i x), NNReal.coe_one] using
        b.le_one i x) (fun x _ => hprod x)
  have heq : (b.toPartitionOfUnity i : X → ℝ) =
      fun x => b i x * ∏ j ∈ t, (1 - b j x) := by
    funext x
    exact b.toPartitionOfUnity_eq_mul_prod i x Finset.univ (fun _ _ _ => Finset.mem_univ _)
  rw [heq]
  apply hp.weaken
  simp only [one_mul]
  have hi : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => (show 0 ≤ C j from bot_le)) (Finset.mem_univ i)
  have htC : ∑ j ∈ t, C j ≤ ∑ j, C j := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => bot_le)
  calc
    C i + ∑ j ∈ t, C j ≤ (∑ j, C j) + ∑ j, C j := add_le_add hi htC
    _ = _ := (two_mul _).symm

end BumpCovering

namespace RicciFlow.Analysis.Estimates

/-- A finite sum of real-valued Lipschitz functions has the sum of their
Lipschitz constants. -/
theorem lipschitzWith_finset_sum_real
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι)
    {F : ι → X → ℝ} {C : ι → ℝ≥0} (hF : ∀ i ∈ s, LipschitzWith (C i) (F i)) :
    LipschitzWith (∑ i ∈ s, C i) (fun x => ∑ i ∈ s, F i x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |F i x - F i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (C i : ℝ) * dist x y := Finset.sum_le_sum fun i hi =>
      by simpa only [Real.dist_eq] using (hF i hi).dist_le_mul x y
    _ = _ := by rw [← Finset.sum_mul, NNReal.coe_sum]

/-- Bounded local functions glued by a finite Lipschitz partition remain
Lipschitz, with an explicit global constant. -/
theorem lipschitzWith_partition_sum_mul
    {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {S : Set X}
    (ρ : PartitionOfUnity ι X S) (C L B : ι → ℝ≥0)
    (hρ : ∀ i, LipschitzWith (C i) (ρ i)) {F : ι → X → ℝ}
    (hF : ∀ i, LipschitzWith (L i) (F i)) (hB : ∀ i x, |F i x| ≤ B i) :
    LipschitzWith (∑ i, (B i * C i + L i)) (fun x => ∑ i, ρ i x * F i x) := by
  apply lipschitzWith_finset_sum_real
  intro i _
  have hp := lipschitzWith_mul_of_support_bound (A := 1) (B := B i) (hρ i) (hF i)
    (fun x => by
      simpa only [Real.norm_of_nonneg (ρ.nonneg i x), NNReal.coe_one] using ρ.le_one i x)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hB i x)
  simpa only [one_mul] using hp

/-- A finite cover by inner balls gives a compact Lipschitz partition supported
in the corresponding outer closed balls, with a constant determined by the
radius gaps. -/
theorem exists_lipschitz_partition_of_finite_ball_cover
    {X ι : Type*} [MetricSpace X] [ProperSpace X] [Fintype ι]
    {S : Set X} (o : ι → X) (r R : ι → ℝ) (hgap : ∀ i, r i < R i)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ Metric.ball (o i) (r i)) :
    ∃ ρ : PartitionOfUnity ι X S,
      (∀ i, LipschitzWith (2 * ∑ j, Real.toNNReal (1 / (R j - r j))) (ρ i)) ∧
      (∀ i, HasCompactSupport (ρ i)) ∧
      ∀ i, tsupport (ρ i) ⊆ Metric.closedBall (o i) (R i) := by
  classical
  choose χ hχ hχc hχsupp hχ01 hχone using fun i =>
    exists_lipschitz_radial_cutoff (o i) (hgap i) (isCompact_closedBall (o i) (R i))
  let b : BumpCovering ι X S :=
    { toFun := fun i => ⟨χ i, (hχ i).continuous⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i x => (hχ01 i x).1
      le_one' := fun i x => (hχ01 i x).2
      eventuallyEq_one' := by
        intro x hx
        obtain ⟨i, hi⟩ := hcover x hx
        refine ⟨i, ?_⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds hi] with y hy
        exact hχone i y (Metric.ball_subset_closedBall hy) }
  refine ⟨b.toPartitionOfUnity, fun i => b.lipschitzWith_toPartitionOfUnity _ hχ i, ?_, ?_⟩
  · intro i
    exact (hχc i).mono (b.support_toPartitionOfUnity_subset i)
  · intro i
    exact (closure_mono (b.support_toPartitionOfUnity_subset i)).trans (hχsupp i)

end RicciFlow.Analysis.Estimates
