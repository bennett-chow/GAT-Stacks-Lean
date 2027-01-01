/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RecenteredNashScale
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupIsometry

/-! # Recentered first-scale physical Nash profiles on actual Ricci-flow slabs -/
noncomputable section
open Set Filter Function MeasureTheory Topology TopologicalSpace Bamler
open Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal NNReal Topology Manifold
universe u
namespace BryantBlueprint.FirstScaleNashProfile
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    {s : P.times} {q : P.flow.Slice s} {t : ℕ → Ico 0 S.endTime}
    {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {W : ℝ}
    (A : FirstScaleNashProfile S P s q t p l W)

/-- The recentered first-scale entropy profile supplies a genuine marked closed-flow
slab after one tail. In particular its limiting pair is the actual pointed past of q. -/
theorem exists_anchored_firstBlowupSlab
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {a : ℝ} (ha : a < s) :
    ∃ (B : FirstBlowupSlab S t p l a s) (κ : ℕ → ℕ), StrictMono κ ∧
      (∀ n, B.index n = A.index (κ n)) ∧ (∀ n, B.terminal n = A.terminal (κ n)) ∧
      (∀ n, B.physicalPole n = A.sourcePoint (κ n)) ∧
      (∀ n, S.halfTime (B.terminal n) ≤ B.initial n) ∧
      let hW : Ioc a (s : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset s.2))
      Tendsto (fun n => fDistance (B.pair n) (P.closedPointedPast s q hW B.greatest) ∅)
        atTop (𝓝 0) := by
  have hreg := A.strictMono.tendsto_atTop.eventually (eventually_preTime_mem_regular_of_FConverges
    hc (-a))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hreg.and (A.depth.eventually_ge_atTop ((s:ℝ)-a)))
  let κ (n : ℕ) := n + N
  have hκ : StrictMono κ := fun _ _ h => Nat.add_lt_add_right h N
  let k := A.index ∘ κ
  have hw (n : ℕ) (r : ℝ) (hr : r ∈ Icc a (s : ℝ)) :
      (t (k n) : ℝ) + r / (l (k n) : ℝ)^2 ∈ Ioo 0 S.endTime :=
    (hN (κ n) (Nat.le_add_left N n)).1 r ⟨by simpa only [neg_neg] using hr.1,
      hr.2.trans (P.subset s.2).le⟩
  let B : FirstBlowupSlab S t p l a s := {
    lower_lt := ha, index := k, increasing := A.strictMono.comp hκ, regular := hw
    actual n r hr := mem_shiftTimes.mpr ⟨⟨(hw n r hr).1.le,(hw n r hr).2⟩,
      add_lt_of_neg_right _ (div_neg_of_neg_of_pos (hr.2.trans_lt (P.subset s.2)) sq_scale_pos)⟩
    pole n := A.center (κ n) }
  refine ⟨B,κ,hκ,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro n
    have hh := (hN (κ n) (Nat.le_add_left N n)).2
    change (s:ℝ)-a ≤ B.dilation n * ((B.terminal n : ℝ)/2) at hh
    have hΔ : ((s:ℝ)-a)/B.dilation n ≤ (B.terminal n : ℝ)/2 :=
      (div_le_iff₀ (B.dilation_pos n)).mpr (by simpa only [mul_comm] using hh)
    change (B.terminal n : ℝ)/2 ≤ (B.initial n : ℝ)
    change (B.originalTime n _ : ℝ)/2 ≤ (B.originalTime n _ : ℝ)
    rw [B.originalTime_val,B.originalTime_val]
    change ((s:ℝ)-a)/B.dilation n ≤ (B.originalTime n _ : ℝ)/2 at hΔ
    rw [B.originalTime_val] at hΔ
    simp only [sub_div] at hΔ
    linarith only [hΔ]
  · intro hW
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    let V := Icc a (s:ℝ)
    have hV : V ⊆ Iio (0:ℝ) := fun _ h => h.2.trans_lt (P.subset s.2)
    have hVP : V ⊆ P.times := hV.trans hdom
    have hG : IsGreatest V (s:ℝ) := ⟨right_mem_Icc.mpr ha.le,fun _ h => h.2⟩
    filter_upwards [hκ.tendsto_atTop.eventually (A.pointedPast a ha hV ε hε)] with n hn
    obtain ⟨hn,hd⟩ := hn
    let U := B.originalPair n
    let u : U.times := ⟨s,B.actual n (right_mem_Icc.mpr ha.le)⟩
    let e₁ := U.closedPointedPastIsometry u (B.pole n) (B.actual n) hG
    let e₂ := P.closedPointedPastIsometry s q hVP hG
    have hdist := lt_of_eq_of_lt ((e₁.fDistance_eq_left (empty_subset _) _).symm.trans
      (e₂.fDistance_eq_right (empty_subset _) _).symm) hd
    exact (U.fDistance_closedPointedPast_le_of_subset u (B.pole n) (B.actual n) hG P s q hVP hG
      Ioc_subset_Icc_self measurableSet_Ioc B.greatest B.greatest).trans hdist.le

end BryantBlueprint.FirstScaleNashProfile
