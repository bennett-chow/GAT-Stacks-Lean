/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.ClosedFlow

/-! # Time depth and spatial support of the two blow-up limits

In Bamler–Chow–Deng–Ma–Zhang, Definition 1.1, the exhaustion of the negative
half-line by the compact source provides increasingly long backward time intervals.
The pointed past used for the subsequent blow-down includes each whole original
slice because the ambient limit pair carries a full-support conjugate heat flow.
-/

open Set Filter MeasureTheory Bamler
open scoped Topology NNReal ENNReal
noncomputable section
universe u

namespace Bamler.MetricFlowPair

/-- The support construction used in a pointed past retains the entire earlier
slice of a full-support metric flow pair. -/
def pointedPastSliceIsometry {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (t : P.times) (x : P.flow.Slice t) (s : (P.pointedPast t x).times) :
    (P.pointedPast t x).flow.Slice s ≃ᵢ P.flow.Slice ⟨s, s.2.1⟩ := by
  have hall : P.flow.sliceSupport ⟨s, s.2.1⟩ = univ :=
    (P.conjugate.support_eq_sliceSupport P.flow ⟨s, s.2.1⟩ t s.2.2).symm.trans (P.fullSupport _)
  exact IsometryEquiv.mk' Subtype.val (fun y => ⟨y, hall.symm ▸ mem_univ y⟩)
    (fun _ => rfl) (P.isometry_pointedPast_slice t x s)

@[simp] theorem pointedPastSliceIsometry_apply {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (t : P.times) (x : P.flow.Slice t) (s : (P.pointedPast t x).times)
    (y : (P.pointedPast t x).flow.Slice s) : P.pointedPastSliceIsometry t x s y = y.val := rfl

end Bamler.MetricFlowPair

namespace BryantBlueprint

/-- The backward time depth measured in the rescaled variables tends to infinity
for a sequence converging on every compact subinterval of the negative half-line. -/
theorem tendsto_rescaledPastDepth_of_FConverges {T : ℝ} {F : MetricFlow.{u} (Ico 0 T)}
    {t : ℕ → Ico 0 T} {p : ∀ n, F.Slice (t n)} {l : ℕ → ℝ≥0}
    [hl : ∀ n, NeZero (l n)] {Q : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hc : FConvergesOnCompactIntervals (fun n => F.rescaledPointedPair (t n) (p n) (l n)) Q) :
    Tendsto (fun n => (l n : ℝ) ^ 2 * (t n : ℝ)) atTop atTop := by
  obtain ⟨A, C, h⟩ := hc
  rw [tendsto_atTop]
  intro a
  let b := max a 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdom : Icc (-b) (-b) ⊆ Iio (0 : ℝ) := fun r hr => hr.2.trans_lt (neg_neg_of_pos hb)
  filter_upwards [(h (-b) (-b) hdom).2.1] with n hn
  have ht := MetricFlow.mem_shiftTimes.mp (hn.1 (show -b ∈ Icc (-b) (-b) from ⟨le_rfl, le_rfl⟩))
  have htime : 0 ≤ (t n : ℝ) + -b / (l n : ℝ) ^ 2 := ht.1.1
  have hpos := MetricFlow.sq_scale_pos (c := l n)
  have hbnd : b / (l n : ℝ) ^ 2 ≤ (t n : ℝ) := by
    rw [neg_div] at htime
    linarith
  exact (le_max_left a 1).trans (by simpa only [mul_comm] using (div_le_iff₀ hpos).mp hbnd)

/-- Every fixed backward rescaled window, including its terminal time, eventually
comes from the open regular interval of the compact source. In particular one may
use a heat kernel on a compact slab strictly inside the original time domain. -/
theorem eventually_preTime_mem_regular_of_FConverges {T : ℝ} {F : MetricFlow.{u} (Ico 0 T)}
    {t : ℕ → Ico 0 T} {p : ∀ n, F.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {Q : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hc : FConvergesOnCompactIntervals (fun n => F.rescaledPointedPair (t n) (p n) (l n)) Q)
    (K : ℝ) : ∀ᶠ n in atTop, ∀ r ∈ Icc (-K) 0, (t n : ℝ) + r / (l n : ℝ) ^ 2 ∈ Ioo 0 T := by
  have he := (tendsto_rescaledPastDepth_of_FConverges hc).eventually (eventually_gt_atTop K)
  filter_upwards [he] with n hn
  have hpos := MetricFlow.sq_scale_pos (c := l n)
  intro r hr
  have hlow : -(t n : ℝ) < r / (l n : ℝ) ^ 2 := (lt_div_iff₀ hpos).mpr (by
    nlinarith [hr.1])
  have hup : r / (l n : ℝ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr.2 hpos.le
  exact ⟨by linarith, (add_le_of_nonpos_right hup).trans_lt (t n).property.2⟩

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact

/-- A source carrying a chosen basepoint is path connected, since its Riemannian
extended distance agrees with a finite-valued slice metric. This supplies connectedness
for the strictly positive compact heat kernel on interior time slabs. -/
theorem ClosedFlowSource.pathConnectedSpace (S : ClosedFlowSource.{u})
    (t : Ico 0 S.endTime) (p : S.flow.Slice t) : PathConnectedSpace S.Space := by
  refine ⟨⟨(S.coords t).symm p⟩, ?_⟩
  intro x y
  by_contra! h
  have hfin := edist_ne_top (S.coords t x) (S.coords t y)
  rw [S.presentation.distance, DifferentialGeometry.edistOf_iInf] at hfin
  let : IsEmpty (Path x y) := ⟨fun q => h ⟨q⟩⟩
  exact hfin (by simp)

end BryantBlueprint
