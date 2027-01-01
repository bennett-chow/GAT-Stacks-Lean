/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowPoleMassPiece
import RicciFlow.Bamler.Structure.NashNullAe
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodMassNonTimewise
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # `Lem_nu_Pstar_bound` for the limit pole flow, primed rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound` (l.4668–4673), proof
l.4676–4700, in the general setting of Bamler II, Section 9.4, with restriction-branch rows
`NashSupportRow'` of bounded pole times: the frozen `NashRowPoleMassStatement'`
(`NashNullAe.lean`).

## Route

The port of `noncollapsedRFLimitPoleMass_of_row` (`NoncollapsedRFLimitPoleMass.lean`), with the
row estimate of `NashRowPoleMassPiece.lean` in place of the row child.

1. Given the limit time `t`, a later limit time `t'` and a base time `a < t`, the compact
   convergence puts `[a, t']` in the row domains `I^k` for `k ≥ N`, so `t' ≤ top_k ≤ T`.
2. On the band `[t, (t + t') / 2]` the waiting times satisfy `top_k - t ≤ T - t` and
   `top_k - (t + t') / 2 ≥ (t' - t) / 2`; the noncollapsing and the two-scale bound
   (`pointedNashEntropy_ge_of_noncollapsed_on`, `poleNashLoss_le`) give one Nash floor, and the
   row estimate one constant `B` with `ν_{p_k, top_k; τ}(P*(x; 3r, 2r², 3r²)) ≤ B r^n`.
3. Shift the sequence by `N` (`ConvergesWithinOnCompacts.comp_strictMono`), approximate the
   centre `q` by row points (`exists_pointConvergesWithin_of_full_times`), and pass the bound to
   the limit (`conjugate_measure_parabolicNeighborhood_slice_le_of_future_source_bounds`).

Off the window `[t(q) - r², t(q) + r²]`, and for `r = 0`, the slice is empty.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal Manifold
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **`Lem_nu_Pstar_bound` for the limit pole flow, primed rows** (l.4668–4673): the frozen
`NashRowPoleMassStatement' E`, with no remaining children. -/
theorem nashRowPoleMass' : NashRowPoleMassStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop t hlater a ha σ hσ
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨t', ht'mem, htt'⟩ := hlater
  have hord := hS.ordConnected_times none
  have hbmem : ∀ q : (P none).flow.SpaceTime, a + σ ≤ (q.time : ℝ) → ∀ c : ℝ≥0, (c : ℝ) ≤ σ →
      (q.time : ℝ) - c ∈ (P none).times := fun q hq c hc =>
    hord.out ha q.time.2 ⟨by linarith, by linarith [c.coe_nonneg]⟩
  have hr2 : ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 → (((r ^ 2 : ℝ≥0)) : ℝ) ≤ σ := by
    intro r hr
    push_cast
    linarith
  -- the slice at `t` is empty off the window `[t(q) - r², t(q) + r²]`
  have hempty : ∀ (q : (P none).flow.SpaceTime) (r : ℝ≥0) (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈
      (P none).times), ¬ ((q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ t ∧
        (t : ℝ) ≤ (q.time : ℝ) + (r ^ 2 : ℝ≥0)) →
      {y : (P none).flow.Slice t | (⟨t, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} = ∅ := by
    intro q r hb hwin
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨hlo, hhi, -⟩ := hy
    exact hwin ⟨hlo, hhi⟩
  by_cases hat : a < (t : ℝ)
  swap
  · refine ⟨1, one_pos, fun q hq r hr => ⟨hbmem q hq _ (hr2 r hr), ?_⟩⟩
    rw [hempty q r _ fun h => by push_cast at h; nlinarith [h.1], measure_empty]
    exact bot_le
  -- the rows eventually contain `[a, t']`
  have hIcc : Icc a t' ⊆ I none := fun s hs => (P none).subset (hord.out ha ht'mem hs)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hS.converges a t' hIcc).2.1
  have hrow : ∀ k, Icc a t' ⊆ I (some (k + N)) := fun k => (hN (k + N) (Nat.le_add_left N k)).1
  have hat' : a ≤ t' := hat.le.trans htt'.le
  have hD : ∀ k, Icc a t' ⊆ (ρ (k + N)).D := fun k => (hrow k).trans (ρ (k + N)).ambient_subset
  have haD : ∀ k, a ∈ (ρ (k + N)).D := fun k => hD k ⟨le_rfl, hat'⟩
  have htop : ∀ k, t' ≤ (ρ (k + N)).top := fun k =>
    (ρ (k + N)).isGreatest.2 (hD k ⟨hat', le_rfl⟩)
  set n := Module.finrank ℝ E with hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  set Y : ℝ := Y₀ + poleNashLossBound n a t T τ₀ with hY
  have hnash : ∀ k, -Y ≤ pointedNashEntropy (ρ (k + N)).metric (ρ (k + N)).kernel t
      (ρ (k + N)).top (ρ (k + N)).pole := by
    intro k
    have h := pointedNashEntropy_ge_of_noncollapsed_on (ρ (k + N)).isRicciFlowOn
      (ρ (k + N)).isKernel (ρ (k + N)).ordConnected hat (htt'.trans_le (htop k)) hτ₀ (haD k)
      (ρ (k + N)).isGreatest.1 (ρ (k + N)).noncollapsed_mem (ρ (k + N)).pole
      (ρ (k + N)).noncollapsed
    have hl := poleNashLoss_le hn0 hat (htt'.le.trans (htop k)) (hT (k + N)) hτ₀
    linarith
  set v : ℝ := ((t : ℝ) + t') / 2 with hv
  set B : ℝ := transportSliceKernelMassConstant n Y (T - t) (t - a) ((t' - t) / 2) 3 2 3 1
    with hB
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun q hq r hr => ⟨hbmem q hq _ (hr2 r hr), ?_⟩⟩
  have hfin : ENNReal.ofReal (B * (r : ℝ) ^ n) ≤ ENNReal.ofReal (max B 1 * (r : ℝ) ^ n) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rcases eq_zero_or_pos r with rfl | hr0
  · -- radius zero: the neighbourhood is empty
    have he : {y : (P none).flow.Slice t | (⟨t, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood q 0 (0 ^ 2) (0 ^ 2) (hbmem q hq _ (hr2 0 hr))} =
        ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨_, -, hlt⟩ := hy
      simp at hlt
    rw [he, measure_empty]
    exact bot_le
  by_cases hwin : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ t ∧ (t : ℝ) ≤ (q.time : ℝ) + (r ^ 2 : ℝ≥0)
  swap
  · rw [hempty q r _ hwin, measure_empty]
    exact bot_le
  -- shift the sequence by `N`
  let g : ℕ → ℕ := fun k => k + N
  have hg : StrictMono g := fun _ _ h => Nat.add_lt_add_right h N
  have hconv := hS.converges.comp_strictMono hg
  obtain ⟨x, rfl, hx, -⟩ :=
    (hconv.mono (empty_subset W)).exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some (k + N)))
    (fun k => ⟨t', hS.fullyDefined (some (k + N)) (hrow k ⟨hat', le_rfl⟩)⟩)
    (fun o => hS.hConcentrated (o.map g)) q
  have hr2pos : (0 : ℝ≥0) < r ^ 2 := pow_pos hr0 2
  have hpast : a + 3 * (r : ℝ) ^ 2 < ((x none).time : ℝ) := by linarith
  have hev : ∀ᶠ k in atTop, a + 3 * (r : ℝ) ^ 2 < ((x (some k)).time : ℝ) :=
    hx.1.eventually (eventually_gt_nhds hpast)
  let b : ℝ := min v (((x none).time : ℝ) + ((2 * r ^ 2 : ℝ≥0) : ℝ))
  have hsb : (t : ℝ) < b := by
    refine lt_min (by linarith) (hwin.2.trans_lt ?_)
    have : ((r ^ 2 : ℝ≥0) : ℝ) < ((2 * r ^ 2 : ℝ≥0) : ℝ) := by
      exact_mod_cast (lt_two_mul_self hr2pos)
    linarith
  have hvt' : v ≤ t' := by linarith
  have hband : Ioo (t : ℝ) b ⊆ (P none).times := fun τ hτ =>
    hord.out t.2 ht'mem ⟨hτ.1.le, (hτ.2.le.trans (min_le_left _ _)).trans hvt'⟩
  refine (conjugate_measure_parabolicNeighborhood_slice_le_of_future_source_bounds
    (P := fun o => P (o.map g)) (C := C.reindex (Option.map g)) hconv (hS.ordConnected none)
    hord (hS.hConcentrated none) x hx (A₁ := 2 * r) (A₂ := 3 * r) (m₁ := r ^ 2)
    (m₂ := 2 * r ^ 2) (p₁ := 2 * r ^ 2) (p₂ := 3 * r ^ 2) ?_ ?_ le_rfl ?_ ?_ _
    (hbmem _ hq _ (hr2 r hr)) (hbmem _ hq _ ?_) t hwin.1 hsb hband (min_le_right _ _)
    (B := ENNReal.ofReal (B * (r : ℝ) ^ n)) ?_).trans hfin
  · simpa only [one_mul] using mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ≥0) < 2) hr0
  · exact mul_lt_mul_of_pos_right (by norm_num) hr0
  · simpa only [one_mul] using
      mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ≥0) < 2) hr2pos
  · exact mul_lt_mul_of_pos_right (by norm_num) hr2pos
  · push_cast
    linarith
  · intro τ hτ
    have hτv : τ ≤ v := hτ.2.le.trans (min_le_left _ _)
    filter_upwards [hev] with k hk
    have hτk : τ ∈ (P (some (k + N))).times :=
      hS.fullyDefined (some (k + N)) (hrow k ⟨by linarith [hτ.1], hτv.trans hvt'⟩)
    have hak : a ∈ (P (some (k + N))).times :=
      hS.fullyDefined (some (k + N)) (hrow k ⟨le_rfl, hat'⟩)
    have hbk : ((x (some k)).time : ℝ) - (2 * r ^ 2 : ℝ≥0) ∈ (P (some (k + N))).times :=
      (hS.ordConnected_times (some (k + N))).out hak (x (some k)).time.2
        ⟨by push_cast; linarith, by linarith [(2 * r ^ 2 : ℝ≥0).coe_nonneg]⟩
    refine ⟨hτk, hbk, ?_⟩
    exact (ρ (k + N)).probability_parabolicNeighborhood_le_of_eq (ρ (k + N)).realize.1
      (u := t) (v := v) (L := T - t) (δ := t - a) (m := (t' - t) / 2) (α := 1) 3 2 3
      (haD k) (by linarith) (by linarith) le_rfl (by linarith [hT (k + N)]) (by linarith)
      (by linarith [htop k]) one_pos (hnash k) (x (some k)) r hr0
      (by push_cast; linarith) hbk ⟨τ, hτk⟩ ⟨hτ.1.le, hτv⟩

end RicciFlow.Bamler.Structure
