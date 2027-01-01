/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27

/-! # Tangent flows are Subsection 2.3 limits, closed over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 2.3 (l.640–681): the rows
`(M_i, (g_{i,t})_{t ∈ (-T_i, 0)}, (μ_{i,t}))` of l.643, the compactness sentence l.645–646
(`eq_F_conv_intro_open_t_i`), and the standing remark l.681 ("every tangent flow has this
property"); Bamler II, Theorem 6.24 / Section 7 (compactness), and the unnumbered theorem
`SYNThmTangenFlowasLimit` (`synthflow31-arxiv-2.tex`, l.4120–4163: tangent flows are
`𝔽`-limits of rescalings of the rows along a diagonal sequence).

`Box27TangentLimitStatement` (`Box27.lean`) is closed here by `box27TangentLimit_of_children`
over two new statement-only children:

* `Box27TangentDiagonalRowsStatement` (**the diagonal of rescaled rows**): smooth rows `S` with
  `T'_k → ∞`, noncollapsing (2.13) at some `τ'_0`, `Y'_0`, whose `k`-th row pair is, on every
  compact window `[a, b] ⊂ (-∞, 0)`, eventually `𝔽`-close to the rescaled pair of the past of
  `x` at the scale `λ_k` (no subsequence of the scales).
* `Box27TangentCompactnessStatement` (**`𝔽`-compactness of Subsection 2.3 sequences with
  `T_∞ = ∞`**): every such row sequence has a subsequence that is, on every compact window,
  eventually `𝔽`-close to the limit of some `NoncollapsedRFLimit n Y'_0 τ'_0 ∞`.

Proved glue: the rescaled windows eventually lie in the rescaled past
(`eventually_Icc_subset_rescaled_past`, since `t + a/λ_k² → t > -T_∞`), the row windows
eventually lie in `(-T'_k, 0)` (`T'_k → ∞`), and the triangle inequality along the subsequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: a diagonal of rescaled rows** (Bamler II, `synthflow31-arxiv-2.tex`, l.4143–4163;
Bamler III, l.559, l.681). For `x ∈ 𝒳_t` and scales `λ_k → ∞` there are smooth rows `S` (in the
sense of Subsection 2.3, l.643) with `T'_k → ∞`, noncollapsed (2.13) at some `τ'_0 > 0` with
`τ'_0 < T'_k` for all `k`, such that on every compact window `[a, b] ⊂ (-∞, 0)` the `k`-th row
pair is eventually `𝔽`-close to the rescaled pair of the past of `x` at the scale `λ_k`.

*Why true.* Choose `x_i ∈ M_i` at times `t_i` converging to `x` within `L.C`
(`exists_pointConvergesWithin_of_full_times`). For fixed `k`, the pairs of the past of
`(x_i, t_i)` converge to the pair of the past of `x` (Bamler II, change of basepoints), and
parabolic rescaling by `λ_k` multiplies `𝔽`-distances by `λ_k` (`fDistance_shiftRescale`); so
there is `i_k` with error `< 1/k` on `[-k, -1/k]`. Row `k` is
`(M_{i_k}, λ_k² g_{i_k, t_{i_k} + λ_k^{-2} s})` on `(-λ_k²(T_{i_k} + t_{i_k}), 0)` with the
rescaled conjugate heat kernel of `(x_{i_k}, t_{i_k})` (positive, so of full support; its
variance tends to `0` as `s ↗ 0`). `T'_k → ∞` since `T_{i_k} + t_{i_k} → T_∞ + t > 0`.
Noncollapsing: `𝒩^{λ_k}_{x_{i_k}}(τ'_0) = 𝒩_{x_{i_k}}(τ'_0/λ_k²)` (`pointedNashEntropy_rescaled`)
is non-increasing in the scale, and bounded below uniformly at a fixed small scale by (2.13) for
`L` and Theorem 2.10; the finitely many remaining rows are finite. -/
def Box27TangentDiagonalRowsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (x : L.flow.Slice t) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)],
    Tendsto (fun k => (scale k : ℝ)) atTop atTop →
    ∃ (S : SmoothSeq n) (Y₀' τ₀' : ℝ), Tendsto S.T atTop (𝓝 ⊤) ∧ 0 < τ₀' ∧
      (∀ i, ENNReal.ofReal τ₀' < S.T i) ∧ (∀ i, -Y₀' ≤ S.rowNash i τ₀') ∧
      ∀ a b : ℝ, a < b → b < 0 → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
        ∀ (h : Icc a b ⊆
            parabolicTimes (L.limit.times ∩ Iic (t : ℝ)) (scale k) (-((scale k : ℝ) ^ 2 * t)))
          (h' : Icc a b ⊆ limitTimes (S.T k)),
          fDistance ((S.pair k).restrict h')
            ((L.flow.rescaledPointedPair t x (scale k)).restrict h) ∅ < ε

/-- **Child: `𝔽`-compactness of Subsection 2.3 row sequences with `T_∞ = ∞`** (Bamler III,
l.643–662; Bamler II, Theorem 6.24 / Section 7, with future continuity). Smooth rows with
`T_i → ∞` and noncollapsing (2.13) at `τ'_0`, `Y'_0` have a subsequence `h` and a
`NoncollapsedRFLimit n Y'_0 τ'_0 ∞` whose limit is, on every compact window `[a, b] ⊂ (-∞, 0)`,
eventually `𝔽`-close to the row pairs `h k`.

*Why true.* The row pairs are `H_n`-concentrated (smooth Ricci flows on compact manifolds;
pinned `RicciFlowConcentration`) with `Var(μ_{i,t}) ≤ H_n |t|` (variance monotonicity and
`Var → 0` at `0`), so they lie in the compactness class of Bamler II, Section 7, on every
`[-T, 0)`. A diagonal over `T → ∞` gives a
subsequence `h` converging within a correspondence `𝔉` on compact time-intervals to a future
continuous, `H_n`-concentrated pair of full support over `(-∞, 0)` (l.645–646). `L'` has rows
`S ∘ h` (still `T → ∞`, `τ'_0 < T`, (2.13)), this limit and `𝔉`; the window distances are
bounded by the within-distances (`fDistance_restrict_le_fDistanceWithin`). -/
def Box27TangentCompactnessStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (Y₀' τ₀' : ℝ), Tendsto S.T atTop (𝓝 ⊤) → 0 < τ₀' →
    (∀ i, ENNReal.ofReal τ₀' < S.T i) → (∀ i, -Y₀' ≤ S.rowNash i τ₀') →
    ∃ (L' : NoncollapsedRFLimit n Y₀' τ₀' ⊤) (h : ℕ → ℕ), StrictMono h ∧
      ∀ a b : ℝ, a < b → ∀ hb : b < 0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
        ∀ h' : Icc a b ⊆ limitTimes (S.T (h k)),
          fDistance (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
            ((S.pair (h k)).restrict h') ∅ < ε

/-- Eventually the window `[a, b] ⊂ (-∞, 0)` lies in the rescaled closed past of `t`, for
scales `λ_k → ∞`. -/
theorem NoncollapsedRFLimit.eventually_Icc_subset_rescaled_past {n : ℕ} [NeZero n]
    {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (t : L.limit.times)
    (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)]
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop)
    {a b : ℝ} (hb : b < 0) :
    ∀ᶠ k in atTop, Icc a b ⊆
      parabolicTimes (L.limit.times ∩ Iic (t : ℝ)) (scale k) (-((scale k : ℝ) ^ 2 * t)) := by
  have ht : (t : ℝ) ∈ limitTimes Tinf := L.limit.subset t.2
  have hsq : Tendsto (fun k => (scale k : ℝ) ^ 2) atTop atTop :=
    (hscale.atTop_mul_atTop₀ hscale).congr fun k => (sq _).symm
  have hlim : Tendsto (fun k => ENNReal.ofReal (|a| / (scale k : ℝ) ^ 2 - t)) atTop
      (𝓝 (ENNReal.ofReal (-(t : ℝ)))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (hsq.const_div_atTop |a|).sub_const (t : ℝ)
  filter_upwards [hlim.eventually (gt_mem_nhds ht.2)] with k hk s hs
  have hc : 0 < (scale k : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.2 (NeZero.pos (scale k))) 2
  change (s - -((scale k : ℝ) ^ 2 * t)) / (scale k : ℝ) ^ 2 ∈ L.limit.times ∩ Iic (t : ℝ)
  have he : (s - -((scale k : ℝ) ^ 2 * t)) / (scale k : ℝ) ^ 2 = s / (scale k : ℝ) ^ 2 + t := by
    rw [sub_neg_eq_add, add_div, mul_div_cancel_left₀ _ hc.ne']
  have hs0 : s / (scale k : ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos (hs.2.trans_lt hb) hc
  have hsa : -(s / (scale k : ℝ) ^ 2) ≤ |a| / (scale k : ℝ) ^ 2 := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [neg_le_abs a, hs.1]) hc.le
  rw [he]
  refine ⟨L.fullyDefined ⟨by linarith [ht.1], ?_⟩, by simp only [mem_Iic]; linarith⟩
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hk
  linarith

/-- **Tangent flows are Subsection 2.3 limits** (`Box27TangentLimitStatement`), closed over the
diagonal-rows child and the compactness child. -/
theorem box27TangentLimit_of_children (hrows : Box27TangentDiagonalRowsStatement)
    (hcpt : Box27TangentCompactnessStatement) : Box27TangentLimitStatement := by
  intro n _ Y₀ τ₀ Tinf L t x scale _ hscale
  obtain ⟨S, Y₀', τ₀', hT, hτ, hτT, hnc, hclose⟩ := hrows L t x scale hscale
  obtain ⟨L', g, hg, hlim⟩ := hcpt S Y₀' τ₀' hT hτ hτT hnc
  refine ⟨Y₀', τ₀', L', g, hg, fun a b hab hb ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by simp⟩
  have hTa : ∀ᶠ k in atTop, Icc a b ⊆ limitTimes (S.T k) := by
    filter_upwards [hT.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := -a)))] with k hk
    exact fun s hs => ⟨hs.2.trans_lt hb,
      (ENNReal.ofReal_le_ofReal (by linarith [hs.1])).trans_lt hk⟩
  have hW := L.eventually_Icc_subset_rescaled_past t scale hscale (a := a) hb
  filter_upwards [hlim a b hab hb _ hε2, hg.tendsto_atTop.eventually ((hclose a b hab hb _ hε2).and
    (hTa.and hW))] with k h1 ⟨h2, hTk, hWk⟩
  refine ⟨hWk, ?_⟩
  calc fDistance (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
        ((L.flow.rescaledPointedPair t x (scale (g k))).restrict hWk) ∅
      ≤ fDistance (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
          ((S.pair (g k)).restrict hTk) ∅ +
        fDistance ((S.pair (g k)).restrict hTk)
          ((L.flow.rescaledPointedPair t x (scale (g k))).restrict hWk) ∅ :=
        fDistance_triangle _ _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (h1 hTk) (h2 hWk hTk)
    _ = ε := ENNReal.add_halves ε

end RicciFlow.Bamler.Structure
