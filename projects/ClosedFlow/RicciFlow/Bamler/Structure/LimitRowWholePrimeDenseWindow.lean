/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceWindows
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole

/-! # Window tools for the dense determination of the point clause

Three general facts used by `LimitRowWholePrimeDenseProof`:

* `KernelWindowGood.changeSource`: changing the source point of a good window costs the
  transport distance of the two source backward kernels at the upper endpoint of the window
  (the source analogue of `KernelWindowGood.changeLimit`);
* `exists_tendsto_eventually_of_forall_eventually`: countably many eventual properties hold
  eventually along one index sequence tending to infinity (a whole-sequence diagonal);
* `LimitRow.slabConjugate_support_eq_univ_of_lt`: the pole kernel of a limit row has full
  support at every slab time before the pole, including the initial time `shiftStart`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v uE

open Bamler Bamler.SmoothFlow Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence MetricFlow.SmoothConvergence

/-- Changing the source point of a good window adds the transport distance of the two source
backward kernels at the upper endpoint of the window. -/
theorem KernelWindowGood.changeSource
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (z : (P none).flow.SpaceTime) (ys ys' : ∀ k, (P (some k)).flow.SpaceTime)
    {a : ℝ} {k : ℕ} (b : (P (some k)).times) {ε : ℝ≥0∞}
    (h : KernelWindowGood C J (fun o => (extend z ys o).time) (fun o => (extend z ys o).time.2)
      z.point (Icc a (b : ℝ)) ε k (ys k).point)
    (hb : b ≤ (ys k).time) (hb' : (b : ℝ) < (ys' k).time) :
    KernelWindowGood C J (fun o => (extend z ys' o).time) (fun o => (extend z ys' o).time.2)
      z.point (Icc a (b : ℝ))
      (ε + wassersteinOnePrimal
        ((P (some k)).flow.kernelProbability b (ys' k).time hb'.le (ys' k).point)
        ((P (some k)).flow.kernelProbability b (ys k).time hb (ys k).point)) k
      (ys' k).point := by
  obtain ⟨E, hEm, hEA, hvol, _hbefore, hret, hiff, hcom, hcost⟩ := h
  refine ⟨E, hEm, hEA, hvol.trans le_self_add, fun s hs => hs.2.trans_lt hb', hret, hiff,
    hcom, ?_⟩
  intro s hc hsn hs0 hsW hsE
  have hsold : s ≤ ((ys k).time : ℝ) := hsW.2.trans hb
  have htri := wassersteinOnePrimal_map_triangle
    ((P (some k)).flow.kernelProbability ⟨s, C.subset_domain _ hc.1⟩ (ys' k).time hsn
      (ys' k).point)
    ((P (some k)).flow.kernelProbability ⟨s, C.subset_domain _ hc.1⟩ (ys k).time hsold
      (ys k).point)
    ((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩ z.time hs0 z.point)
    (C.isometry_embedding (some k) ⟨s, hc.1⟩)
    (C.isometry_embedding (some k) ⟨s, hc.1⟩)
    (C.isometry_embedding none ⟨s, hc.2⟩)
  refine htri.trans ?_
  rw [add_comm ε]
  refine add_le_add ?_ (hcost s hc hsold hs0 hsW hsE)
  rw [wassersteinOnePrimal_map_eq_of_complete_source _ _
    (C.isometry_embedding (some k) ⟨s, hc.1⟩)]
  exact (P (some k)).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times
    ⟨s, C.subset_domain _ hc.1⟩ b (ys' k).time (ys k).time hsW.2 hb'.le hb
    (ys' k).point (ys k).point

/-- A good window stays good for a larger error. -/
theorem KernelWindowGood.mono_error
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    {t : Option ℕ → ℝ} {ht : ∀ o, t o ∈ (P o).times}
    {x : (P none).flow.Slice ⟨t none, ht none⟩} {W : Set ℝ} {c c' : ℝ≥0∞} {n : ℕ}
    {y : (P (some n)).flow.Slice ⟨t (some n), ht (some n)⟩}
    (h : KernelWindowGood C J t ht x W c n y) (hcc : c ≤ c') :
    KernelWindowGood C J t ht x W c' n y := by
  obtain ⟨E, hEm, hEA, hvol, hbefore, hret, hiff, hcom, hcost⟩ := h
  exact ⟨E, hEm, hEA, hvol.trans hcc, hbefore, hret, hiff, hcom,
    fun s hs hsn hs0 hsW hsE => (hcost s hs hsn hs0 hsW hsE).trans hcc⟩

end Bamler.MetricFlowPair

namespace RicciFlow.Bamler.Structure

/-- **Whole-sequence diagonal.** Countably many eventual properties `Q j` hold eventually
along one index sequence `m k → ∞`. -/
theorem exists_tendsto_eventually_of_forall_eventually {Q : ℕ → ℕ → Prop}
    (hQ : ∀ j, ∀ᶠ k in atTop, Q j k) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ k in atTop, Q (m k) k := by
  classical
  choose N hN using fun j => eventually_atTop.mp (hQ j)
  let G : ℕ → ℕ → Prop := fun k j => ∀ i ≤ j, N i ≤ k
  let m : ℕ → ℕ := fun k => Nat.findGreatest (G k) k
  refine ⟨m, tendsto_atTop.mpr fun J => ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨max J ((Finset.range (J + 1)).sup N), fun k hk => ?_⟩
    refine Nat.le_findGreatest ((le_max_left _ _).trans hk) fun i hi => ?_
    exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      ((le_max_right _ _).trans hk)
  · refine eventually_atTop.mpr ⟨N 0, fun k hk => ?_⟩
    have hG : G k (m k) := Nat.findGreatest_spec (Nat.zero_le k) fun i hi => by
      rw [Nat.le_zero.mp hi]
      exact hk
    exact hN (m k) k (hG (m k) le_rfl)

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The pole kernel of a limit row has full support at every slab time before the pole,
including the initial time `shiftStart`. -/
theorem LimitRow.slabConjugate_support_eq_univ_of_lt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (t : Icc X.shiftStart 0) (ht : (t : ℝ) < 0) :
    (X.slabConjugate.probability t : Measure (X.slabFlow.Slice t)).support = univ := by
  rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ t
    ⟨0, X.isGreatest_slab.1⟩ ht]
  unfold LimitRow.slabFlow metricFlowOfRicciFlowOn
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
    (t := ⟨0, X.isGreatest_slab.1⟩) ht

/-- The space-time point of the slab pair of a limit row at a slab time `t < 0` (as a slab time)
with a given underlying point of the row. -/
def LimitRow.slabPointAt [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{u} E Y)
    (t : Icc X.shiftStart 0) (ht : (t : ℝ) < 0) (y : X.M) : X.slabPair.flow.SpaceTime :=
  ⟨t, ⟨y, by
    change y ∈ (X.slabConjugate.probability t : Measure (X.slabFlow.Slice t)).support
    rw [X.slabConjugate_support_eq_univ_of_lt t ht]
    exact mem_univ _⟩⟩

/-- The space-time point of the slab pair of a limit row at a slab time `t < 0` with a given
underlying point of the row. -/
def LimitRow.slabPoint [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{u} E Y) (t : ℝ)
    (ht : t ∈ Ico X.shiftStart 0) (y : X.M) : X.slabPair.flow.SpaceTime :=
  ⟨⟨t, Ico_subset_Icc_self ht⟩, ⟨y, by
    change y ∈ (X.slabConjugate.probability ⟨t, Ico_subset_Icc_self ht⟩ :
      Measure (X.slabFlow.Slice ⟨t, Ico_subset_Icc_self ht⟩)).support
    rw [X.slabConjugate_support_eq_univ_of_lt ⟨t, Ico_subset_Icc_self ht⟩ ht.2]
    exact mem_univ _⟩⟩

@[simp] theorem LimitRow.slabPoint_time [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (t : ℝ) (ht : t ∈ Ico X.shiftStart 0) (y : X.M) :
    ((X.slabPoint t ht y).time : ℝ) = t :=
  rfl

@[simp] theorem LimitRow.slabPoint_point_val [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (t : ℝ) (ht : t ∈ Ico X.shiftStart 0) (y : X.M) :
    Subtype.val (X.slabPoint t ht y).point = y :=
  rfl

end RicciFlow.Bamler.Structure
