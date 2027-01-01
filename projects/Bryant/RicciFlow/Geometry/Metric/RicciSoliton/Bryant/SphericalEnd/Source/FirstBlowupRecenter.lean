/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalTangentSequence
import RicciFlow.Bamler.MetricFlow.ClosedPointedPast

/-! # Recentring the original finite-time blowups at an actual point of the steady limit

Before passing to any tangent at infinity, pick a strictly negative upper time. In the
same original closed-flow blowups one can approximate its specified base point and use
its actual backward kernels. The resulting measured pasts include their terminal point. -/

noncomputable section
open Set Filter MeasureTheory Bamler
open scoped Topology NNReal ENNReal
universe u
namespace BryantBlueprint
open MetricFlow MetricFlowPair SmoothFlow

private theorem eventually_actual_closed_window
    {T : ℝ} {F : MetricFlow.{u} (Ico 0 T)} {t : ℕ → Ico 0 T}
    {p : ∀ n, F.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hc : FConvergesOnCompactIntervals (fun n => F.rescaledPointedPair (t n) (p n) (l n)) P)
    {a b : ℝ} (hb : b < 0) :
    ∀ᶠ n in atTop, Icc a b ⊆ (F.rescaledPointedPair (t n) (p n) (l n)).times := by
  filter_upwards [eventually_preTime_mem_regular_of_FConverges hc (-a)] with n hw
  intro r hr
  have hneg := hr.2.trans_lt hb
  have hm := hw r ⟨by simpa only [neg_neg] using hr.1,hneg.le⟩
  exact mem_shiftTimes.mpr ⟨⟨hm.1.le,hm.2⟩,
    add_lt_of_neg_right _ (div_neg_of_neg_of_pos hneg sq_scale_pos)⟩

/-- In a single tail of the original closed sequence, there are poles at the prescribed
steady time and the terminally completed heat-kernel pairs converge on every past window.
The result uses the actual measured finite-time blowups and no tangent at infinity. -/
theorem ClosedFlowSource.exists_recentered_first_blowup_windows (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
    {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (hP : P.flow.IsHConcentrated (bamlerHn 4))
    (hdom : Iio (0 : ℝ) ⊆ P.times) (s : P.times) (q : P.flow.Slice s) :
    let R := fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)
    ∃ N : ℕ, ∃ hs : ∀ n : ℕ, (s : ℝ) ∈ (R (n+N)).times,
      ∃ x : ∀ n, (R (n+N)).flow.Slice ⟨s,hs n⟩,
        ∀ a < (s : ℝ), ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
          ∃ hW : Icc a (s : ℝ) ⊆ (R (n+N)).times,
            ∃ hT : IsGreatest (Icc a (s : ℝ)) (s : ℝ),
              fDistance ((R (n+N)).closedPointedPast ⟨s,hs n⟩ (x n) hW hT)
                (P.closedPointedPast s q
                  (fun _ h => hdom (h.2.trans_lt (P.subset s.2))) hT) ∅ < ε := by
  let R := fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)
  let b : Iio (0 : ℝ) := ⟨s,P.subset s.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mem_rescaledPointedPair_times hc b)
  let k : ℕ → ℕ := fun n => n+N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right h N
  let B := fun o : Option ℕ => limitFamily R P (o.map k)
  have hs (o : Option ℕ) : (s : ℝ) ∈ (B o).times := by
    cases o with
    | none => exact s.2
    | some n => exact hN _ (Nat.le_add_left N n)
  have hH (o : Option ℕ) : (B o).flow.IsHConcentrated (bamlerHn 4) := by
    cases o with
    | none => exact hP
    | some n => exact S.isHConcentrated.rescaledPointedPair _ _ _
  obtain ⟨A,C,hcC⟩ := hc
  obtain ⟨x,hx,_,hxw⟩ := ConvergesWithinOnCompacts.exists_tendsto_fDistance_pointedPast
    (P := B) (C := C.reindex (Option.map k)) (hcC.comp_strictMono hk) ordConnected_Iio
    hH hs q
  refine ⟨N,fun n => hs (some n),fun n => x (some n),?_⟩
  intro a ha ε hε
  let W := Icc a (s : ℝ)
  have hT : IsGreatest W (s : ℝ) := ⟨right_mem_Icc.mpr ha.le,fun _ h => h.2⟩
  have hWP : W ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset s.2))
  have hw := (hk.tendsto_atTop.eventually
    (eventually_actual_closed_window (P := P) ⟨A,C,hcC⟩ (a := a) (P.subset s.2)))
  filter_upwards [hw,hxw a ha (hWP.trans P.subset) ε hε] with n hn hd
  refine ⟨hn,hT,?_⟩
  obtain ⟨hn',hd⟩ := hd
  let e₁ := (R (k n)).closedPointedPastIsometry ⟨s,hs (some n)⟩ (x (some n)) hn hT
  let e₂ := P.closedPointedPastIsometry s q hWP hT
  exact lt_of_eq_of_lt ((e₁.fDistance_eq_left (empty_subset _) _).symm.trans
    (e₂.fDistance_eq_right (empty_subset _) _).symm) hd

end BryantBlueprint
