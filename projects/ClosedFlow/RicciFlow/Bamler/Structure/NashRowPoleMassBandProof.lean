/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusNullAeProof
import RicciFlow.Bamler.Structure.NashRowPoleMass

/-! # `Lem_nu_Pstar_bound` on a time band, primed rows (child M)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound` (l.4668–4673), proof
l.4676–4700: the frozen `NashRowPoleMassBandStatement'` (`NashRowRadiusNullAeProof.lean`), with
ONE constant for all times `s ≤ v` below a later limit time `t'`.

## Route

The proof of `nashRowPoleMass'` (`NashRowPoleMass.lean`) with every time-dependent quantity
replaced by a bound uniform on the band. The slice at `s` is empty unless
`s ∈ [t(q) - r², t(q) + r²] ⊆ [a + 3σ/4, ∞)`, so only `s ∈ [a + σ/2, v]` matter. There:

* the Nash floor: `poleNashLossBound n a s T τ₀` is at most
  `n/2 · log max 1 ((T - a)/τ₀ · (1 + (T - a)/(σ/2)))` (`T - s ≤ T - a`, `s - a ≥ σ/2`), so one
  `Y` serves every `s`;
* the row estimate `probability_parabolicNeighborhood_le_of_eq` takes its parameters as bounds:
  span `L = T - a ≥ top_k - s`, waiting time `δ = σ/2 ≤ s - a`, gap
  `m = (t' - v)/2 ≤ top_k - (v + t')/2` on the row band `[s, (v + t')/2]`.

So `C = max 1 (transportSliceKernelMassConstant n Y (T - a) (σ/2) ((t' - v)/2) 3 2 3 1)`.

* `nashRowPoleMassBand'` (**proved**): `NashRowPoleMassBandStatement' E`.
* `nashRowRadiusNullAe'_of_cover`: child 2 `NashRowRadiusNullAeStatement' E` over child K alone.

No `NashRowStarCoverStatement'`, `NashTransferCoreStatement'`, B/B1/B1-ii, Lem_tdrrm (g) or any
file of the hstar sweep is used.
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

/-- **The pole Nash loss bound is uniform on a band** `s ∈ [a + δ, T]`. -/
theorem poleNashLossBound_le_band (n : ℕ) {a s T τ₀ δ : ℝ} (hδ : 0 < δ) (has : a + δ ≤ s)
    (hsT : s ≤ T) (hτ₀ : 0 < τ₀) :
    poleNashLossBound n a s T τ₀ ≤
      (n : ℝ) / 2 * Real.log (max 1 ((T - a) / τ₀ * (1 + (T - a) / δ))) := by
  unfold poleNashLossBound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl ?_)
  have h1 : (T - s) / τ₀ ≤ (T - a) / τ₀ := div_le_div_of_nonneg_right (by linarith) hτ₀.le
  have h2 : (T - s) / (s - a) ≤ (T - a) / δ :=
    div_le_div₀ (by linarith) (by linarith) hδ (by linarith)
  have h0 : 0 ≤ 1 + (T - s) / (s - a) := by
    have : 0 ≤ (T - s) / (s - a) := div_nonneg (by linarith) (by linarith)
    linarith
  exact mul_le_mul h1 (by linarith) h0 (div_nonneg (by linarith) hτ₀.le)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **`Lem_nu_Pstar_bound` on a time band, primed rows** (l.4668–4673): the frozen
`NashRowPoleMassBandStatement' E`, with no remaining children. -/
theorem nashRowPoleMassBand' : NashRowPoleMassBandStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop v t' ht'mem hvt' a ha σ hσ
  obtain ⟨T, hT⟩ := hTop
  have hord := hS.ordConnected_times none
  have hbmem : ∀ q : (P none).flow.SpaceTime, a + σ ≤ (q.time : ℝ) → ∀ c : ℝ≥0, (c : ℝ) ≤ σ →
      (q.time : ℝ) - c ∈ (P none).times := fun q hq c hc =>
    hord.out ha q.time.2 ⟨by linarith, by linarith [c.coe_nonneg]⟩
  have hr2 : ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 → (((r ^ 2 : ℝ≥0)) : ℝ) ≤ σ := by
    intro r hr
    push_cast
    linarith
  -- the slice at `s` is empty off the window `[t(q) - r², t(q) + r²]`
  have hempty : ∀ (s : (P none).times) (q : (P none).flow.SpaceTime) (r : ℝ≥0)
      (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (P none).times),
      ¬ ((q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s ∧ (s : ℝ) ≤ (q.time : ℝ) + (r ^ 2 : ℝ≥0)) →
      {y : (P none).flow.Slice s | (⟨s, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} = ∅ := by
    intro s q r hb hwin
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨hlo, hhi, -⟩ := hy
    exact hwin ⟨hlo, hhi⟩
  by_cases hav : a < v
  swap
  · refine ⟨1, one_pos, fun q hq s hs r hr => ⟨hbmem q hq _ (hr2 r hr), ?_⟩⟩
    rw [hempty s q r _ fun h => by push_cast at h; nlinarith [h.1], measure_empty]
    exact bot_le
  -- the rows eventually contain `[a, t']`
  have hat' : a ≤ t' := (hav.trans hvt').le
  have hIcc : Icc a t' ⊆ I none := fun s hs => (P none).subset (hord.out ha ht'mem hs)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hS.converges a t' hIcc).2.1
  have hrow : ∀ k, Icc a t' ⊆ I (some (k + N)) := fun k => (hN (k + N) (Nat.le_add_left N k)).1
  have hD : ∀ k, Icc a t' ⊆ (ρ (k + N)).D := fun k => (hrow k).trans (ρ (k + N)).ambient_subset
  have haD : ∀ k, a ∈ (ρ (k + N)).D := fun k => hD k ⟨le_rfl, hat'⟩
  have htop : ∀ k, t' ≤ (ρ (k + N)).top := fun k =>
    (ρ (k + N)).isGreatest.2 (hD k ⟨hat', le_rfl⟩)
  set n := Module.finrank ℝ E with hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  -- one Nash floor on the whole band `[a + σ/2, v]`
  set Y : ℝ := Y₀ + (n : ℝ) / 2 * Real.log (max 1 ((T - a) / τ₀ * (1 + (T - a) / (σ / 2))))
    with hY
  have hnash : ∀ s : ℝ, a + σ / 2 ≤ s → s ≤ v → ∀ k, -Y ≤ pointedNashEntropy
      (ρ (k + N)).metric (ρ (k + N)).kernel s (ρ (k + N)).top (ρ (k + N)).pole := by
    intro s has hsv k
    have hat : a < s := by linarith
    have hstop : s ≤ (ρ (k + N)).top := (hsv.trans hvt'.le).trans (htop k)
    have h := pointedNashEntropy_ge_of_noncollapsed_on (ρ (k + N)).isRicciFlowOn
      (ρ (k + N)).isKernel (ρ (k + N)).ordConnected hat ((hsv.trans_lt hvt').trans_le (htop k))
      hτ₀ (haD k) (ρ (k + N)).isGreatest.1 (ρ (k + N)).noncollapsed_mem (ρ (k + N)).pole
      (ρ (k + N)).noncollapsed
    have hl := poleNashLoss_le hn0 hat hstop (hT (k + N)) hτ₀
    have hu := poleNashLossBound_le_band n (by linarith : (0 : ℝ) < σ / 2) has
      (hstop.trans (hT (k + N))) hτ₀
    linarith
  set w : ℝ := (v + t') / 2 with hw
  have hvw : v < w := by rw [hw]; linarith
  have hwt' : w ≤ t' := by rw [hw]; linarith
  set B : ℝ := transportSliceKernelMassConstant n Y (T - a) (σ / 2) ((t' - v) / 2) 3 2 3 1
    with hB
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun q hq s hs r hr =>
    ⟨hbmem q hq _ (hr2 r hr), ?_⟩⟩
  have hfin : ENNReal.ofReal (B * (r : ℝ) ^ n) ≤ ENNReal.ofReal (max B 1 * (r : ℝ) ^ n) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rcases eq_zero_or_pos r with rfl | hr0
  · -- radius zero: the neighbourhood is empty
    have he : {y : (P none).flow.Slice s | (⟨s, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood q 0 (0 ^ 2) (0 ^ 2) (hbmem q hq _ (hr2 0 hr))} =
        ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨_, -, hlt⟩ := hy
      simp at hlt
    rw [he, measure_empty]
    exact bot_le
  by_cases hwin : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s ∧ (s : ℝ) ≤ (q.time : ℝ) + (r ^ 2 : ℝ≥0)
  swap
  · rw [hempty s q r _ hwin, measure_empty]
    exact bot_le
  have has : a + σ / 2 ≤ (s : ℝ) := by
    have h1 := hwin.1
    push_cast at h1
    linarith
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
  let b : ℝ := min w (((x none).time : ℝ) + ((2 * r ^ 2 : ℝ≥0) : ℝ))
  have hsb : (s : ℝ) < b := by
    refine lt_min (by linarith) (hwin.2.trans_lt ?_)
    have : ((r ^ 2 : ℝ≥0) : ℝ) < ((2 * r ^ 2 : ℝ≥0) : ℝ) := by
      exact_mod_cast (lt_two_mul_self hr2pos)
    linarith
  have hband : Ioo (s : ℝ) b ⊆ (P none).times := fun τ hτ =>
    hord.out s.2 ht'mem ⟨hτ.1.le, (hτ.2.le.trans (min_le_left _ _)).trans hwt'⟩
  refine (conjugate_measure_parabolicNeighborhood_slice_le_of_future_source_bounds
    (P := fun o => P (o.map g)) (C := C.reindex (Option.map g)) hconv (hS.ordConnected none)
    hord (hS.hConcentrated none) x hx (A₁ := 2 * r) (A₂ := 3 * r) (m₁ := r ^ 2)
    (m₂ := 2 * r ^ 2) (p₁ := 2 * r ^ 2) (p₂ := 3 * r ^ 2) ?_ ?_ le_rfl ?_ ?_ _
    (hbmem _ hq _ (hr2 r hr)) (hbmem _ hq _ ?_) s hwin.1 hsb hband (min_le_right _ _)
    (B := ENNReal.ofReal (B * (r : ℝ) ^ n)) ?_).trans hfin
  · simpa only [one_mul] using mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ≥0) < 2) hr0
  · exact mul_lt_mul_of_pos_right (by norm_num) hr0
  · simpa only [one_mul] using
      mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ≥0) < 2) hr2pos
  · exact mul_lt_mul_of_pos_right (by norm_num) hr2pos
  · push_cast
    linarith
  · intro τ hτ
    have hτw : τ ≤ w := hτ.2.le.trans (min_le_left _ _)
    filter_upwards [hev] with k hk
    have hτk : τ ∈ (P (some (k + N))).times :=
      hS.fullyDefined (some (k + N)) (hrow k ⟨by linarith [hτ.1], hτw.trans hwt'⟩)
    have hak : a ∈ (P (some (k + N))).times :=
      hS.fullyDefined (some (k + N)) (hrow k ⟨le_rfl, hat'⟩)
    have hbk : ((x (some k)).time : ℝ) - (2 * r ^ 2 : ℝ≥0) ∈ (P (some (k + N))).times :=
      (hS.ordConnected_times (some (k + N))).out hak (x (some k)).time.2
        ⟨by push_cast; linarith, by linarith [(2 * r ^ 2 : ℝ≥0).coe_nonneg]⟩
    refine ⟨hτk, hbk, ?_⟩
    exact (ρ (k + N)).probability_parabolicNeighborhood_le_of_eq (ρ (k + N)).realize.1
      (u := s) (v := w) (L := T - a) (δ := σ / 2) (m := (t' - v) / 2) (α := 1) 3 2 3
      (haD k) (by linarith) (by linarith) (by linarith) (by linarith [hT (k + N)])
      (by linarith) (by linarith [htop k]) one_pos (hnash s has hs k) (x (some k)) r hr0
      (by push_cast; linarith) hbk ⟨τ, hτk⟩ ⟨hτ.1.le, hτw⟩

/-- **Child 2 (`NashRowRadiusNullAeStatement'`) over child K alone**: child M is
`nashRowPoleMassBand'`. -/
theorem nashRowRadiusNullAe'_of_cover (hcov : NashRowRadiusPoleCoverOneStatement'.{u} E) :
    NashRowRadiusNullAeStatement'.{u} E :=
  nashRowRadiusNullAe'_of_children nashRowPoleMassBand' hcov

end RicciFlow.Bamler.Structure
