/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRecenter
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealization

/-! # The first closed-source limit in one correspondence on a common Ricci-flow slab -/

noncomputable section
open Set Filter MeasureTheory Bamler TopologicalSpace
open scoped Topology NNReal ENNReal
universe u
namespace BryantBlueprint
open MetricFlow MetricFlowPair SmoothFlow
variable (S : ClosedFlowSource.{u}) (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n))
  (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)]

/-- Actual original-index poles on a fixed regular slab of the finite-time blowups. -/
structure FirstBlowupSlab (a b : ℝ) where
  lower_lt : a < b
  index : ℕ → ℕ
  increasing : StrictMono index
  regular : ∀ n, ∀ r ∈ Icc a b, (t (index n) : ℝ) + r / (l (index n) : ℝ)^2 ∈ Ioo 0 S.endTime
  actual : ∀ n, Icc a b ⊆ (S.flow.rescaledPointedPair (t (index n)) (p (index n))
    (l (index n))).times
  pole : ∀ n, (S.flow.rescaledPointedPair (t (index n)) (p (index n)) (l (index n))).flow.Slice
    ⟨b,actual n (right_mem_Icc.mpr lower_lt.le)⟩

namespace FirstBlowupSlab
variable {S t p l} {a b : ℝ} (B : FirstBlowupSlab S t p l a b)

include B in
theorem greatest : IsGreatest (Ioc a b) b := ⟨⟨B.lower_lt,le_rfl⟩,fun _ hs => hs.2⟩

/-- The measured source carries exactly the recentered Dirac pole and its original rows. -/
abbrev pair (n : ℕ) : MetricFlowPair.{u} (Ioc a b) :=
  (S.flow.rescaledPointedPair (t (B.index n)) (p (B.index n)) (l (B.index n))).closedPointedPast
    ⟨b,B.actual n (right_mem_Icc.mpr B.lower_lt.le)⟩ (B.pole n)
    (Ioc_subset_Icc_self.trans (B.actual n)) B.greatest

end FirstBlowupSlab

/-- For every physical steady pole and every common slab strictly below zero,
the original source admits a single complete, separable measured correspondence
with the recentered, terminally completed steady flow on that whole slab. -/
theorem ClosedFlowSource.exists_firstBlowupSlab {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (hP : P.flow.IsHConcentrated (bamlerHn 4))
    (hdom : Iio (0 : ℝ) ⊆ P.times) (s : P.times) (q : P.flow.Slice s) {a : ℝ} (ha : a < s) :
    ∃ B : FirstBlowupSlab S t p l a s,
      let Q := P.closedPointedPast s q (fun _ (h : _ ∈ Ioc a (s : ℝ)) =>
        hdom (h.2.trans_lt (P.subset s.2))) B.greatest
      ∃ D : Correspondence.{u,u} (fun o => (sequenceFamily B.pair Q o).flow) (Ioc a (s : ℝ)),
        (∀ r, CompleteSpace (D.Space r)) ∧ (∀ r, SeparableSpace (D.Space r)) ∧
          ConvergesWithin (sequenceFamily B.pair Q) D ∅ ∧
          ConvergesWithinOnCompacts (sequenceFamily B.pair Q) D ∅ := by
  obtain ⟨N,hN,x,hx⟩ := S.exists_recentered_first_blowup_windows hc hP hdom s q
  have hreg := ((tendsto_add_atTop_nat N).eventually
    (eventually_preTime_mem_regular_of_FConverges hc (-a)))
  obtain ⟨K,hK⟩ := eventually_atTop.mp hreg
  let k := fun n : ℕ => n+K+N
  have hw (n : ℕ) (r : ℝ) (hr : r ∈ Icc a (s : ℝ)) :
      (t (k n) : ℝ) + r / (l (k n) : ℝ)^2 ∈ Ioo 0 S.endTime :=
    hK (n+K) (Nat.le_add_left K n) r ⟨by simpa only [neg_neg] using hr.1,
      hr.2.trans (P.subset s.2).le⟩
  let B : FirstBlowupSlab S t p l a s := {
    lower_lt := ha
    index := k
    increasing := fun _ _ h => Nat.add_lt_add_right (Nat.add_lt_add_right h K) N
    regular := hw
    actual n r hr := mem_shiftTimes.mpr ⟨⟨(hw n r hr).1.le,(hw n r hr).2⟩,
      add_lt_of_neg_right _ (div_neg_of_neg_of_pos (hr.2.trans_lt (P.subset s.2)) sq_scale_pos)⟩
    pole n := x (n+K) }
  refine ⟨B,?_⟩
  let hW : Icc a (s : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset s.2))
  let Q := P.closedPointedPast s q (Ioc_subset_Icc_self.trans hW) B.greatest
  have hlim : Tendsto (fun n => fDistance (B.pair n) Q ∅) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat K).eventually (hx a ha ε hε)] with n hn
    obtain ⟨hw',hg,hd⟩ := hn
    let R := S.flow.rescaledPointedPair (t (k n)) (p (k n)) (l (k n))
    exact (R.fDistance_closedPointedPast_le_of_subset ⟨s,hN (n+K)⟩ (x (n+K)) hw' hg P s q hW hg
      Ioc_subset_Icc_self measurableSet_Ioc B.greatest B.greatest).trans hd.le
  obtain ⟨D,hDc,hDs,_,hD⟩ := exists_convergesWithin B.pair Q ∅
    (fun _ => empty_subset _) (empty_subset _) hlim
  exact ⟨D,hDc,hDs,hD,hD.convergesWithinOnCompacts (fun _ _ h => Eventually.of_forall fun _ => h)⟩

end BryantBlueprint
