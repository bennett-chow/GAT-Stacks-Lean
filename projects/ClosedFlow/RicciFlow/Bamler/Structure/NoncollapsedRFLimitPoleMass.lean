/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxThm24b
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodMassNonTimewise
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes

/-! # `Lem_nu_Pstar_bound` for `μ_∞` in the setting of Subsection 2.3, over one row child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound` (l.4668–4673) for
the limit measure `μ_{∞,t} = ν_{x_max;t}` (l.647–648) of a noncollapsed `𝔽`-limit of
Subsection 2.3 (l.640–671): the frozen `NoncollapsedRFLimitPoleMassStatement` (`BoxThm24b`).

## Route

The pole lemmas (`noncollapsedPoleParabolicMass`, `limitRowPoleParabolicMass`) need rows whose
conjugate heat flows are kernels based at a greatest time; the rows here carry arbitrary
conjugate heat flows `μ_i` over open intervals. Only their row estimate is pole-specific: the
limit transfer `conjugate_measure_parabolicNeighborhood_slice_le_of_future_source_bounds` takes
arbitrary source bounds. So:

1. approximate the centre `q` by row points `x_i → q` within `𝔉`
   (`exists_pointConvergesWithin_of_full_times`);
2. the row child `NoncollapsedRFLimitRowMassStatement` bounds `μ_{i,τ}(P*(x_i; 3r, 2r², 3r²))`
   by `B r^n`, `B` independent of `i`, the centre and `r`, for `τ ∈ [t, t/2]`;
3. the transfer gives `μ_{∞,t}(P*(q; r, r², r²) ∩ 𝒳_t) ≤ B r^n`, as in the proof of
   `Lem_nu_Pstar_bound` (l.4676–4700).

Off the window `[t(q) - r², t(q) + r²]`, and for `r = 0`, the slice is empty.

## Child (statement only)

* `NoncollapsedRFLimitRowMassStatement`: `Lem_nu_Pstar_bound` on the rows, for `μ_i`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

/-- **Child: the row form of `Lem_nu_Pstar_bound` for the conjugate heat flows `μ_i`**
(Bamler III l.4668–4673 on the smooth rows, with `μ_i` in place of `ν_{x_i}`). Given times
`a < u ≤ v < 0`, a margin `α > 0` and shape constants `A, T₋, T₊`, one constant `B` bounds, on
every row `i` with `a ∈ (-T_i, 0)`, the `μ_{i,τ}`-mass at every `τ ∈ [u, v]` of every
`P*(x; A r, T₋ r², T₊ r²)` with `a ≤ t(x) - (T₋ + α) r²`, by `B r^n`.

*Why true.* Take `(y_j, t'_j)` with `t'_j ↗ 0` and `d_{W_1}(δ_{y_j}, μ_{i,t'_j}) → 0`; then
`𝒩_{y_j,t'_j}(τ₀ + t'_j) → 𝒩_{(μ_{i,t})}(τ₀) ≥ -Y₀` (l.661–662). Monotonicity in the scale,
or the two-scale bound with `R ≥ -n / (2(s - a))` from the past time `a`, gives
`𝒩_{y_j,t'_j}(t'_j - u) ≥ -Y` with `Y = Y(n, Y₀, τ₀, a, u)`. The proved pole estimate
`kernel_parabolicNeighborhood_le_of_ricciFlowOn` (Bamler I, `HKPstarVolBound` with the
Gaussian upper bound) on the slab `[a, t'_j]`, with `L = -u`, `δ = u - a`, `m = -v / 2`, bounds
`ν_{y_j,t'_j;τ}(P*)` by `B r^n`. The `P*`-slice is open in `M_i`, and
`ν_{y_j,t'_j;τ} → μ_{i,τ}` weakly (`W_1` is non-increasing under the conjugate heat flow), so
the bound passes to `μ_{i,τ}`. -/
def NoncollapsedRFLimitRowMassStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (a u v α : ℝ), a < u → u ≤ v → v < 0 → 0 < α → ∀ A Tm Tp : ℝ≥0, ∃ B : ℝ,
      ∀ i : ℕ, a ∈ limitTimes (L.toSmoothSeq.T i) →
        ∀ (q : (L.pairs (some i)).flow.SpaceTime) (r : ℝ≥0), 0 < r →
          a ≤ (q.time : ℝ) - ((Tm : ℝ) + α) * (r : ℝ) ^ 2 →
          ∀ (hb : (q.time : ℝ) - (Tm * r ^ 2 : ℝ≥0) ∈ (L.pairs (some i)).times)
            (τ : (L.pairs (some i)).times), (τ : ℝ) ∈ Icc u v →
            ((L.pairs (some i)).conjugate.probability τ : Measure _)
              {y | (⟨τ, y⟩ : (L.pairs (some i)).flow.SpaceTime) ∈
                (L.pairs (some i)).flow.parabolicNeighborhood q (A * r) (Tm * r ^ 2)
                  (Tp * r ^ 2) hb} ≤ ENNReal.ofReal (B * (r : ℝ) ^ n)

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- A limit time is eventually a time of the rows. -/
theorem eventually_mem_rowTimes {τ : ℝ} (hτ : τ ∈ limitTimes Tinf) :
    ∀ᶠ i in atTop, τ ∈ limitTimes (L.toSmoothSeq.T i) :=
  (L.T_tendsto.eventually (lt_mem_nhds hτ.2)).mono fun _ hi => ⟨hτ.1, hi⟩

end NoncollapsedRFLimit

/-- **`Lem_nu_Pstar_bound` for `μ_∞` in the Subsection 2.3 setting, over the row child.** -/
theorem noncollapsedRFLimitPoleMass_of_row (hrow : NoncollapsedRFLimitRowMassStatement) :
    NoncollapsedRFLimitPoleMassStatement := by
  intro n _ Y₀ τ₀ Tinf L t a ha σ hσ
  have htL : (t : ℝ) ∈ limitTimes Tinf := L.limit.subset t.2
  have haL : a ∈ limitTimes Tinf := L.limit.subset ha
  have hbmem : ∀ q : L.flow.SpaceTime, a + σ ≤ (q.time : ℝ) → ∀ c : ℝ≥0, (c : ℝ) ≤ σ →
      (q.time : ℝ) - c ∈ L.limit.times := fun q hq c hc =>
    L.ordConnected.out ha q.time.2 ⟨by linarith, by linarith [c.coe_nonneg]⟩
  have hr2 : ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 → (((r ^ 2 : ℝ≥0)) : ℝ) ≤ σ := by
    intro r hr
    push_cast
    linarith
  -- the slice at `t` is empty off the window `[t(q) - r², t(q) + r²]`
  have hempty : ∀ (q : L.flow.SpaceTime) (r : ℝ≥0) (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈
      L.limit.times), ¬ ((q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ t ∧
        (t : ℝ) ≤ (q.time : ℝ) + (r ^ 2 : ℝ≥0)) →
      {y : L.flow.Slice t | (⟨t, y⟩ : L.flow.SpaceTime) ∈
        L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} = ∅ := by
    intro q r hb hwin
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨hlo, hhi, -⟩ := hy
    exact hwin ⟨hlo, hhi⟩
  by_cases hat : a < (t : ℝ)
  swap
  · refine ⟨1, one_pos, fun q hq r hr => ⟨hbmem q hq _ (hr2 r hr), ?_⟩⟩
    rw [hempty q r _ fun h => by push_cast at h; nlinarith [h.1], measure_empty]
    exact bot_le
  obtain ⟨B, hB⟩ := hrow L a t ((t : ℝ) / 2) 1 hat (by linarith [htL.1]) (by linarith [htL.1])
    one_pos 3 2 3
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun q hq r hr => ⟨hbmem q hq _ (hr2 r hr), ?_⟩⟩
  have hfin : ENNReal.ofReal (B * (r : ℝ) ^ n) ≤ ENNReal.ofReal (max B 1 * (r : ℝ) ^ n) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rcases eq_zero_or_pos r with rfl | hr0
  · -- radius zero: the neighbourhood is empty
    have he : {y : L.flow.Slice t | (⟨t, y⟩ : L.flow.SpaceTime) ∈
        L.flow.parabolicNeighborhood q 0 (0 ^ 2) (0 ^ 2) (hbmem q hq _ (hr2 0 hr))} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨_, -, hlt⟩ := hy
      simp at hlt
    rw [he, measure_empty]
    exact bot_le
  by_cases hwin : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ t ∧ (t : ℝ) ≤ (q.time : ℝ) + (r ^ 2 : ℝ≥0)
  swap
  · rw [hempty q r _ hwin, measure_empty]
    exact bot_le
  obtain ⟨x, rfl, hx, -⟩ :=
    (L.converges.mono (empty_subset L.J)).exists_pointConvergesWithin_of_full_times
    (limitTimes_ordConnected Tinf) (fun i => L.pairs_fullyDefined (some i))
    (fun i => (L.pairs_nontrivial (some i)).nonempty) L.pairs_isHConcentrated q
  have hr2pos : (0 : ℝ≥0) < r ^ 2 := pow_pos hr0 2
  have hpast : a + 3 * (r : ℝ) ^ 2 < ((x none).time : ℝ) := by linarith
  have hev : ∀ᶠ k in atTop, a + 3 * (r : ℝ) ^ 2 < ((x (some k)).time : ℝ) :=
    hx.1.eventually (eventually_gt_nhds hpast)
  let b : ℝ := min ((t : ℝ) / 2) (((x none).time : ℝ) + ((2 * r ^ 2 : ℝ≥0) : ℝ))
  have hsb : (t : ℝ) < b := by
    refine lt_min (by linarith [htL.1]) (hwin.2.trans_lt ?_)
    have : ((r ^ 2 : ℝ≥0) : ℝ) < ((2 * r ^ 2 : ℝ≥0) : ℝ) := by
      exact_mod_cast (lt_two_mul_self hr2pos)
    linarith
  have hband : Ioo (t : ℝ) b ⊆ L.limit.times := fun τ hτ =>
    L.fullyDefined ⟨by linarith [hτ.2.trans_le (min_le_left _ _), htL.1],
      (ENNReal.ofReal_le_ofReal (by linarith [hτ.1])).trans_lt htL.2⟩
  refine (conjugate_measure_parabolicNeighborhood_slice_le_of_future_source_bounds
    (P := L.pairs) (C := L.C) L.converges (limitTimes_ordConnected Tinf) L.ordConnected
    L.hConcentrated x hx (A₁ := 2 * r) (A₂ := 3 * r) (m₁ := r ^ 2) (m₂ := 2 * r ^ 2)
    (p₁ := 2 * r ^ 2) (p₂ := 3 * r ^ 2) ?_ ?_ le_rfl ?_ ?_ _ (hbmem _ hq _ (hr2 r hr))
    (hbmem _ hq _ ?_) t hwin.1 hsb hband (min_le_right _ _)
    (B := ENNReal.ofReal (B * (r : ℝ) ^ n)) ?_).trans hfin
  · simpa only [one_mul] using mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ≥0) < 2) hr0
  · exact mul_lt_mul_of_pos_right (by norm_num) hr0
  · simpa only [one_mul] using
      mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ≥0) < 2) hr2pos
  · exact mul_lt_mul_of_pos_right (by norm_num) hr2pos
  · push_cast
    linarith
  · intro τ hτ
    have hτL : τ ∈ limitTimes Tinf := L.limit.subset (hband hτ)
    filter_upwards [hev, L.eventually_mem_rowTimes hτL, L.eventually_mem_rowTimes haL]
      with k hk hτk hak
    have hτk' : τ ∈ (L.pairs (some k)).times := L.pairs_fullyDefined (some k) hτk
    have hbk : ((x (some k)).time : ℝ) - (2 * r ^ 2 : ℝ≥0) ∈ (L.pairs (some k)).times :=
      (L.pairs_ordConnected (some k)).out (L.pairs_fullyDefined (some k) hak)
        (x (some k)).time.2 ⟨by push_cast; linarith, by linarith [(2 * r ^ 2 : ℝ≥0).coe_nonneg]⟩
    refine ⟨hτk', hbk, ?_⟩
    exact hB k hak (x (some k)) r hr0 (by push_cast; linarith) hbk ⟨τ, hτk'⟩
      ⟨hτ.1.le, hτ.2.le.trans (min_le_left _ _)⟩

end RicciFlow.Bamler.Structure
