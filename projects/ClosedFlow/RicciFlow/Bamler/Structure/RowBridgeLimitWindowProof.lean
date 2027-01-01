/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeEntropyWindowProof
import RicciFlow.Bamler.Structure.RowBridgeShiftRouteProved

/-! # The shared finite-window bridge along the row points of Lemma 19.1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391), the reduction paragraph after it (l.7393), the extension `𝒳_0 = {x_max}` of
Subsection 2.3 (l.647–648), and the limit over `I_∞ = (-T_∞, 0]` of Section 15 (l.4484;
Theorems 15.60 / 15.69 at l.5454, l.5582).

## Child (b′) has the defect of the off-route frozen (b)

`RowBridgeLimitWindowStatement` (b′) quantifies over **every** `(t', x')` with
`L.ConvergesToFinal t' x'`, as the frozen (b) `RowBridgeLimitStatement` does. For (b) this is
recorded as OFF-ROUTE (`RowBridgeClosed.lean`): the slab pair of row `i` is the time shift by
`t'ᵢ` of the kernel pair, and for arbitrary `t'ᵢ → 0` its `𝔽`-closeness to the row pair needs
`𝔽`-continuity of the limit under small time translations, which neither the source nor the
library provides (no counterexample known). Choosing the subsequence `σ` inside (b′) does not
help: the defect is per row. The proved `T_∞ = ∞` bridge (`noncollapsedRFLimitRowBridge`)
avoids it by using the row points of Lemma 19.1 (`exists_shiftedKernelClose`). This file does
the same for every `T_∞`, so the shared bridge does not need (b′):

* `exists_shiftedKernelCloseWindow` (proved): the row points of Lemma 19.1 for every `T_∞`,
  with `𝔽`-closeness of the shifted kernel pairs on windows `[a, b]`, `-a < T_∞`
  (`ShiftedKernelCloseWindow`), from the proved one-row child `rowBridgeShiftKernel`.
* `exists_bridge_selection_window` (proved): the selection of `σ` and of windows of length
  `ε_k⁻¹ ∈ (S', T_{σk} + t'_{σk})` with `liminf ε_k⁻¹ ≥ S`.
* `RowBridgeShiftWindowLimitStatement` (the remaining child): the limit over `(-S, 0]` along
  such rows, identified with `L` on `(-S, 0)`.
* `boxFiniteWindowShared_of_shiftWindowLimit`, `noncollapsedRFLimitRowBridgeFinite_of_
  shiftWindowLimit`: the shared bridge and `hFinBridge` over that child alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The shifted kernel pairs are `𝔽`-close to the row pairs on windows of `(-T_∞, 0)`**
(sibling of `ShiftedKernelClose`, which asks it for every `a`; Bamler III, Lem 19.1, last
display, along the row points of l.7393). For `[a, b]` with `-a < T_∞`, `b < 0`, and `δ > 0`,
eventually in `i`: every admissible bridge row of row `i` with pole `(x'ᵢ, t'ᵢ)` whose slab
covers `[a, b]` has slab pair within `δ` of `(g_i, μ_i)` over `[a, b]`. -/
def ShiftedKernelCloseWindow (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) : Prop :=
  ∀ a b : ℝ, ENNReal.ofReal (-a) < Tinf → b < 0 → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
    ∀ (Y ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
      (hwin : Icc ((t' i : ℝ) - ε⁻¹) (t' i) ⊆ limitTimes (L.toSmoothSeq.T i))
      (hent : -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val),
      -ε⁻¹ ≤ a →
      fDistanceOn (L.bridgeRow Y i (t' i) ε hε hwin (x' i).val hent).slabPair
        (L.toSmoothSeq.pair i) (Icc a b) ∅ ≤ ENNReal.ofReal δ

/-- Lifespans `T_i → T_∞` admit real scales `0 < rᵢ`, `rᵢ < T_i`, with `rᵢ ≥ c` eventually for
every `c < T_∞`. -/
theorem exists_scales_lt_T_window :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ (∀ i, ENNReal.ofReal (r i) < L.toSmoothSeq.T i) ∧
      ∀ c : ℝ, ENNReal.ofReal c < Tinf → ∀ᶠ i in atTop, c ≤ r i := by
  let s : ℕ → ℝ≥0∞ := fun i => min (L.toSmoothSeq.T i) (ENNReal.ofReal ((i : ℝ) + 2))
  have hs0 : ∀ i, 0 < s i := fun i =>
    lt_min (L.toSmoothSeq.T_pos i) (ENNReal.ofReal_pos.2 (by positivity))
  have hstop : ∀ i, s i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (min_le_right _ _)
  have hpos : ∀ i, 0 < (s i).toReal := fun i => ENNReal.toReal_pos (hs0 i).ne' (hstop i)
  have hm : ∀ i : ℕ, 0 < min ((s i).toReal / 2) ((i : ℝ) + 2)⁻¹ := fun i =>
    lt_min (by linarith [hpos i]) (by positivity)
  have hml : ∀ i : ℕ, min ((s i).toReal / 2) ((i : ℝ) + 2)⁻¹ ≤ (s i).toReal / 2 := fun i =>
    min_le_left _ _
  have hmr : ∀ i : ℕ, min ((s i).toReal / 2) ((i : ℝ) + 2)⁻¹ ≤ ((i : ℝ) + 2)⁻¹ := fun i =>
    min_le_right _ _
  have hsT : ∀ i, s i ≤ L.toSmoothSeq.T i := fun i => min_le_left _ _
  refine ⟨fun i => (s i).toReal - min ((s i).toReal / 2) ((i : ℝ) + 2)⁻¹, fun i => ?_,
    fun i => ?_, fun c hc => ?_⟩
  · linarith [hml i, hpos i]
  · refine lt_of_lt_of_le ?_ (hsT i)
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hml i, hpos i]) (hstop i)]
    linarith [hm i]
  · obtain ⟨c', -, hcc', hc'T⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
    have h1 : ∀ᶠ i in atTop, ENNReal.ofReal c' < L.toSmoothSeq.T i :=
      L.T_tendsto.eventually (lt_mem_nhds hc'T)
    have h2 : ∀ᶠ i : ℕ in atTop, c' < (i : ℝ) + 2 :=
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually_gt_atTop _
    rcases le_or_gt c 0 with hc0 | hc0
    · refine Eventually.of_forall fun i => ?_
      change c ≤ (s i).toReal - min ((s i).toReal / 2) ((i : ℝ) + 2)⁻¹
      linarith [hml i, hpos i]
    · have hcc : c < c' := (ENNReal.ofReal_lt_ofReal_iff'.mp hcc').1
      have hκt : Tendsto (fun i : ℕ => ((i : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      filter_upwards [h1, h2, hκt.eventually (gt_mem_nhds (sub_pos.2 hcc))] with i hi1 hi2 hi3
      have hlt : ENNReal.ofReal c' < s i :=
        lt_min hi1 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hi2)
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (hstop i)).1 hlt
      change c ≤ (s i).toReal - min ((s i).toReal / 2) ((i : ℝ) + 2)⁻¹
      linarith [hmr i]

/-- **The row points of Lemma 19.1, every `T_∞`** (Bamler III, Lem 19.1 with the diagonal
argument of l.7393; sibling of `exists_shiftedKernelClose`, `T_∞ = ∞`). Row `i` gets the
window `[-rᵢ, -(i + 1)⁻¹]` with `rᵢ < T_i` and `liminf rᵢ ≥ T_∞`, the tolerance `(i + 1)⁻¹`,
`ηᵢ` from the one-row child `rowBridgeShiftKernel`, and a pole at precision
`min ηᵢ (i + 1)⁻¹`. -/
theorem exists_shiftedKernelCloseWindow :
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧ L.ShiftedKernelCloseWindow t' x' := by
  obtain ⟨r, hr0, hrT, hr⟩ := L.exists_scales_lt_T_window
  have hκ : ∀ i : ℕ, (0 : ℝ) < ((i : ℝ) + 1)⁻¹ := fun i => by positivity
  have hsub : ∀ i, Icc (-r i) (-((i : ℝ) + 1)⁻¹) ⊆ limitTimes (L.toSmoothSeq.T i) := fun i =>
    Icc_subset_limitTimes (by rw [neg_neg]; exact hrT i) (neg_lt_zero.2 (hκ i))
  choose η hη hηP using fun i =>
    rowBridgeShiftKernel L i (-r i) (-((i : ℝ) + 1)⁻¹) (((i : ℝ) + 1)⁻¹) (hsub i)
      (neg_lt_zero.2 (hκ i)) (hκ i)
  have hρ0 : ∀ i, 0 < min (η i) ((i : ℝ) + 1)⁻¹ := fun i => lt_min (hη i) (hκ i)
  choose t y hty hW using fun i => L.toSmoothSeq.exists_pole i (hρ0 i)
  have hsupp : ∀ i, (show (L.toSmoothSeq.rowFlow i).Slice (t i) from y i) ∈
      ((L.toSmoothSeq.μ i).probability (t i) :
        Measure ((L.toSmoothSeq.rowFlow i).Slice (t i))).support := fun i => by
    rw [L.row_support_eq_univ]
    exact mem_univ _
  let x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t i) := fun i => ⟨y i, hsupp i⟩
  have hκt : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hρt : Tendsto (fun i => min (η i) ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hρ0 i).le) (fun i => min_le_right _ _) hκt
  have ht' : Tendsto (fun i => (t i : ℝ)) atTop (𝓝 0) := by
    have hlo : Tendsto (fun i => -min (η i) ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hρt.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun i => (hty i).le) (fun i => (t i).2.1.le)
  refine ⟨t, x', ?_, fun a b ha hb δ hδ => ?_⟩
  · refine L.convergesToFinal_of_wasserstein t x' ht'
      (fun i => ENNReal.ofReal (min (η i) ((i : ℝ) + 1)⁻¹)) ?_ fun i s hs => ?_
    · simpa using ENNReal.tendsto_ofReal hρt
    · rw [wassersteinOnePrimal_comm,
        wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ i) s (t i) hs (x' i)]
      exact wassersteinOnePrimal_conjugate_kernel_le_of_dirac (L.toSmoothSeq.rowFlow i)
        (L.toSmoothSeq.μ i) s (t i) hs _ (hW i)
  · filter_upwards [hr (-a) ha, hκt.eventually (gt_mem_nhds (neg_pos.2 hb)),
      hκt.eventually (gt_mem_nhds hδ)] with i hia hib hiδ
    intro Y ε hε hwin hent hεa
    refine (hηP i (t i) (y i) ((neg_le_neg (min_le_left _ _)).trans_lt (hty i))
      ((hW i).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) a b Y ε hε hwin hent
      (by linarith) (by linarith) hεa).trans ?_
    exact ENNReal.ofReal_le_ofReal hiδ.le

/-- **The selection over a window**: for `t'ᵢ → 0`, an eventual entropy bound, `1 < S'`,
`S' < T_∞` and `S ≤ T_∞`, a subsequence `σ`, tolerances with `S' < ε_k⁻¹`, admissible windows
`[t'_{σk} - ε_k⁻¹, t'_{σk}]` and `liminf ε_k⁻¹ ≥ S` (`ε_k⁻¹ = max(m, S - (k + 1)⁻¹)` with
`S' < m < T_∞`). -/
theorem exists_bridge_selection_window (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i))
    (ht' : Tendsto (fun i => (t' i : ℝ)) atTop (𝓝 0)) {Y : ℝ}
    (hY : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val)
    {S S' : ℝ} (hS' : 1 < S') (hS'T : ENNReal.ofReal S' < Tinf)
    (hST : ENNReal.ofReal S ≤ Tinf) :
    ∃ (σ : ℕ → ℕ) (ε : ℕ → ℝ) (_ : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
      (_ : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
        limitTimes (L.toSmoothSeq.T (σ k)))
      (_ : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
        (t' (σ k)) (x' (σ k)).val),
      StrictMono σ ∧ (∀ k, S' < (ε k)⁻¹) ∧ ∀ c : ℝ, c < S → ∀ᶠ k in atTop, c ≤ (ε k)⁻¹ := by
  obtain ⟨m, -, hS'm, hmT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hS'T
  have hSm' : S' < m := (ENNReal.ofReal_lt_ofReal_iff'.mp hS'm).1
  let u : ℕ → ℝ := fun k => max m (S - ((k : ℝ) + 1)⁻¹)
  have hu1 : ∀ k, S' < u k := fun k => hSm'.trans_le (le_max_left _ _)
  have huT : ∀ k, ENNReal.ofReal (u k) < Tinf := fun k => by
    rcases le_total m (S - ((k : ℝ) + 1)⁻¹) with h | h
    · have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hS0 : 0 < S := by
        have := (ENNReal.ofReal_lt_ofReal_iff'.mp hS'm).2
        linarith
      rw [show u k = S - ((k : ℝ) + 1)⁻¹ from max_eq_right h]
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hS0).2 (by linarith)) hST
    · rw [show u k = m from max_eq_left h]
      exact hmT
  have hev : ∀ k : ℕ, ∀ᶠ i in atTop, ENNReal.ofReal (u k - (t' i : ℝ)) < L.toSmoothSeq.T i ∧
      -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val := fun k => by
    obtain ⟨v, -, huv, hvT⟩ := ENNReal.lt_iff_exists_real_btwn.mp (huT k)
    have huv' : u k < v := (ENNReal.ofReal_lt_ofReal_iff'.mp huv).1
    have h1 : ∀ᶠ i in atTop, ENNReal.ofReal v < L.toSmoothSeq.T i :=
      L.T_tendsto.eventually (lt_mem_nhds hvT)
    have h2 : ∀ᶠ i in atTop, u k - v < (t' i : ℝ) :=
      ht'.eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1, h2, hY] with i hi1 hi2 hi3
    exact ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hi1, hi3⟩
  obtain ⟨σ, hσ, hP⟩ := extraction_forall_of_eventually hev
  have hu0 : ∀ k, 0 < u k := fun k => by linarith [hu1 k]
  refine ⟨σ, fun k => (u k)⁻¹, fun k => ⟨inv_pos.2 (hu0 k), ?_⟩, fun k => ?_,
    fun k => (hP k).2, hσ, fun k => by simpa using hu1 k, fun c hc => ?_⟩
  · exact inv_lt_one_of_one_lt₀ (by linarith [hu1 k])
  · rw [inv_inv]
    refine Icc_subset_limitTimes ?_ (t' (σ k)).2.1
    simpa [neg_sub] using (hP k).1
  · have hκt : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    filter_upwards [hκt.eventually (gt_mem_nhds (sub_pos.2 hc))] with k hk
    rw [inv_inv]
    exact (by linarith : c ≤ S - ((k : ℝ) + 1)⁻¹).trans (le_max_right _ _)

end NoncollapsedRFLimit

/-! ## The remaining child -/

/-- **Child: the limit over `(-S, 0]` along the row points of Lemma 19.1** (window sibling of
`rowBridgeShiftConvergence` with `exists_rowBridgeLimitExtension`; Bamler III, l.7393 with the
limit over `I_∞ = (-S, 0]`, l.4484; Bamler II, Thm 6.6). For row points `(x'ᵢ, t'ᵢ) → x_∞`
within `L.C` whose shifted kernel pairs are `𝔽`-close to the row pairs on windows of
`(-T_∞, 0)`, and admissible bridge rows along `σ` with `liminf ε_k⁻¹ ≥ S`, there are `φ`, `R`
over `(-S, 0]` and `C` with `IsLimitRowSlabLimitOn` on `(-S, 0]` and `R` identified with `L` on
`(-S, 0)`.
*Why true:* as in the proved `T_∞ = ∞` case (`RowBridgeShiftRouteLimit.lean`): `R` is
`L.limit` restricted to `(-S, 0)` (`S ≤ T_∞`) extended by `𝒳_0 = {x_max}`,
`ν_{x_max;t} = μ_{∞,t}` (l.647–648); it is future continuous (`singletonExtension…`), and
`H_n`-concentrated with `Var(μ_{∞,s}) ≤ H_n |s|` (`rowBridgeLimitVariance` is stated for
`T_∞ = ∞`, but its proof uses `⊤` only to place `[s, s/2]` in `(-T_∞, 0)`, true for every
`T_∞`), so the bounds of Def 7.1 hold with a Dirac terminal slice; the identification is the
identity. On a compact `[a, b] ⊂ (-S, 0]`, `-a < S ≤ T_∞`, so eventually `-ε_k⁻¹ ≤ a`
(`liminf ε_k⁻¹ ≥ S`) and the slab pairs are `𝔽`-close to the row pairs on `[a, -η]`
(`ShiftedKernelCloseWindow`), which converge to `L.limit` within `L.C` (Bamler II, Lem 6.4);
the strip `(-η, 0]` costs `√η`. One complete separable correspondence realizes the convergence
(Bamler II, Thm 6.6, `exists_convergesWithinOnCompacts`), `φ = id`.
*Estimate:* 250–400 lines, mostly the window copy of `eventually_fDistanceOn_bridgeRows_le`
and of the extension over `Ioc (-S) 0`. -/
def RowBridgeShiftWindowLimitStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (S : ℝ), 0 < S →
    ENNReal.ofReal S ≤ Tinf →
    ∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' → L.ShiftedKernelCloseWindow t' x' →
      ∀ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ → (∀ c : ℝ, c < S → ∀ᶠ k in atTop, c ≤ (ε k)⁻¹) →
        ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (varyingFamily
              (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).shiftStart 0)
              (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).slabPair) R o).flow)
            (Ioc (-S) 0)),
          IsLimitRowSlabLimitOn (L.bridgeRows Y σ t' x' ε hε hwin hent) φ (Ioc (-S) 0) R C ∧
            Nonempty (RowBridgeIdentificationOn L R S)

/-! ## Closers -/

/-- **The shared finite-window bridge over the window limit child alone**: row points from
`exists_shiftedKernelCloseWindow`, the entropy bound from (e′) `rowBridgeEntropyWindow`, the
selection `exists_bridge_selection_window`. It does not use (b′). -/
theorem boxFiniteWindowShared_of_shiftWindowLimit {n : ℕ} [NeZero n]
    (hlim : RowBridgeShiftWindowLimitStatement n) : BoxFiniteWindowSharedStatement n := by
  intro Y₀ τ₀ Tinf L S S' hS' hSS' hS'T hST
  obtain ⟨t', x', hconv, hclose⟩ := L.exists_shiftedKernelCloseWindow
  have h1 : ENNReal.ofReal 1 < Tinf :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hS'.le) hS'T
  obtain ⟨Y, hY⟩ := rowBridgeEntropyWindow Y₀ τ₀ Tinf L h1 t' x' hconv
  obtain ⟨σ, ε, hε, hwin, hent, hσ, hεS, hlimε⟩ :=
    L.exists_bridge_selection_window t' x' hconv.1 hY hS' hS'T hST
  obtain ⟨φ, R, C, hZ, hι⟩ := hlim Y₀ τ₀ Tinf L S (by linarith) hST t' x' hconv hclose Y σ ε hε
    hwin hent hσ hlimε
  exact ⟨t', x', hconv, Y, σ, ε, hε, hwin, hent, hσ, hεS, φ, R, C, hZ, hι⟩

/-- **`hFinBridge` over the window limit child alone.** -/
theorem noncollapsedRFLimitRowBridgeFinite_of_shiftWindowLimit {n : ℕ} [NeZero n]
    (hlim : RowBridgeShiftWindowLimitStatement n) :
    NoncollapsedRFLimitRowBridgeFiniteStatement n :=
  noncollapsedRFLimitRowBridgeFinite_of_shared (boxFiniteWindowShared_of_shiftWindowLimit hlim)

end RicciFlow.Bamler.Structure
