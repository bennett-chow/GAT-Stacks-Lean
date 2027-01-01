/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeClosed
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow

/-! # The row points that Lemma 19.1 chooses (Bamler III, Lemma 19.1 and l.7393)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391) and the reduction paragraph after it (l.7393).

`RowBridgeLimitStatement` and `RowBridgeLimitConvergenceStatement` quantify over arbitrary row
points `(x'ᵢ, t'ᵢ) → x_∞`; the last display of Lemma 19.1 controls only the times that the
diagonal argument of l.7393 chooses. This file records those times.

* `NoncollapsedRFLimit.ShiftedKernelClose L t' x'`: on every compact window `[a, b]`, `b < 0`,
  the slab pair of the `i`-th row with pole `(x'ᵢ, t'ᵢ)` (the flow `g_{i, · + t'ᵢ}` with the
  kernel `ν_{x'ᵢ,t'ᵢ; · + t'ᵢ}`) is eventually `𝔽`-close to the unshifted pair `(g_i, μ_i)`,
  uniformly over the admissible bridge windows covering `[a, b]`.
* `RowBridgeShiftKernelStatement` (child, open): Lemma 19.1, last display, for one row.
* `NoncollapsedRFLimit.exists_shiftedKernelClose` (proved, over the child): the diagonal
  argument of l.7393 gives row points with `L.ConvergesToFinal` and `L.ShiftedKernelClose`.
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

/-- **The shifted kernel pairs are `𝔽`-close to the unshifted pairs** (Bamler III, Lem 19.1,
last display, l.7388–7390, along the row points of l.7393). For every compact window `[a, b]`
with `b < 0` and every `δ > 0`, eventually in `i`: for every admissible bridge row of row `i`
with pole `(x'ᵢ, t'ᵢ)` whose slab `[-ε⁻¹, 0]` covers `[a, b]`, the `𝔽`-distance over `[a, b]`
(`fDistanceOn`, retained set `∅`) between its slab pair
`(M_i, (g_{i,s + t'ᵢ}), (ν_{x'ᵢ,t'ᵢ; s + t'ᵢ}))` and the row pair `(M_i, (g_{i,s}), (μ_{i,s}))`
is at most `δ`. The entropy constant `Y` and the window length do not change the slab pair on
`[a, b]`. -/
def ShiftedKernelClose (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) : Prop :=
  ∀ a b : ℝ, b < 0 → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
    ∀ (Y ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
      (hwin : Icc ((t' i : ℝ) - ε⁻¹) (t' i) ⊆ limitTimes (L.toSmoothSeq.T i))
      (hent : -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val),
      -ε⁻¹ ≤ a →
      fDistanceOn (L.bridgeRow Y i (t' i) ε hε hwin (x' i).val hent).slabPair
        (L.toSmoothSeq.pair i) (Icc a b) ∅ ≤ ENNReal.ofReal δ

end NoncollapsedRFLimit

/-- **Child: Lemma 19.1, last display, for one row** (Bamler III, arXiv:2009.03243v2,
`Lem_slight_timeshift`, l.7380–7391). Let `[a, b] ⊂ (-T_i, 0)` be a compact window of the
`i`-th row and `δ > 0`. There is `η > 0` such that for every row point `(y, t)` with `t > -η`
and `d_{W_1}^{g_t}(μ_{i,t}, δ_y) ≤ η`, and every admissible bridge row with pole `(y, t)` whose
slab covers a subwindow `[a', b'] ⊆ [a, b]`, the `𝔽`-distance over `[a', b']` of its slab pair
`(M_i, (g_{i,s + t}), (ν_{y,t; s + t}))` and the row pair `(M_i, (g_{i,s}), (μ_{i,s}))` is at
most `δ`.
*Why true:* this is the contrapositive of the last display of Lem 19.1 for the single smooth
flow `(M_i, g_i)` on the compact `M_i` with `Var(μ_{i,t}) → 0` (`SmoothSeq.variance_tendsto`):
for `t_j ↗ 0` and `d_{W_1}(μ_{i,t_j}, δ_{y_j}) → 0`, `d_𝔽` over `I' = [a, b]` tends to `0`.
The proof in the source is continuity of the smooth flow: `g_{s + t_j} → g_s` uniformly for
`s ∈ I'`, so the identity of `M_i` glues the slices into ambient spaces with distortion
`→ 0`, and `sup_{s ∈ I'} d_{W_1}(ν_{y_j,t_j; s + t_j}, μ_{i,s}) → 0` (first display, by the
reproduction formula and monotonicity of `d_{W_1}` under the kernels). On a subwindow the slab
pair is the restriction of the shifted pair on `I'` (its slices and kernels do not depend on
the slab length or on `Y`), and restricting the window does not increase `d_𝔽`
(`fDistanceOn_restrict_le`). An empty subwindow has distance `0`.
*Estimate:* 400–700 lines (the ambient gluing of the two metrics and the kernel transport
cost are the bulk); to be split further. -/
def RowBridgeShiftKernelStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (a b δ : ℝ), Icc a b ⊆ limitTimes (L.toSmoothSeq.T i) → b < 0 → 0 < δ →
    ∃ η : ℝ, 0 < η ∧ ∀ (t : limitTimes (L.toSmoothSeq.T i)) (y : L.toSmoothSeq.M i),
      -η < (t : ℝ) →
      wassersteinOnePrimal ((L.toSmoothSeq.μ i).probability t)
          (Measure.dirac (show (L.toSmoothSeq.rowFlow i).Slice t from y)).toProbabilityMeasure ≤
        ENNReal.ofReal η →
      ∀ (a' b' Y ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
        (hwin : Icc ((t : ℝ) - ε⁻¹) t ⊆ limitTimes (L.toSmoothSeq.T i))
        (hent : -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t : ℝ) - 1) t y),
        a ≤ a' → b' ≤ b → -ε⁻¹ ≤ a' →
        fDistanceOn (L.bridgeRow Y i t ε hε hwin y hent).slabPair (L.toSmoothSeq.pair i)
          (Icc a' b') ∅ ≤ ENNReal.ofReal δ

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}

/-- Lifespans `T_i → ∞` admit real scales `rᵢ → ∞` with `rᵢ > 0` and `rᵢ < T_i`. -/
theorem exists_scales_lt_T (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ (∀ i, ENNReal.ofReal (r i) < L.toSmoothSeq.T i) ∧
      Tendsto r atTop atTop := by
  let s : ℕ → ℝ≥0∞ := fun i => min (L.toSmoothSeq.T i) (ENNReal.ofReal ((i : ℝ) + 2))
  have hs0 : ∀ i, 0 < s i := fun i =>
    lt_min (L.toSmoothSeq.T_pos i) (ENNReal.ofReal_pos.2 (by positivity))
  have hstop : ∀ i, s i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (min_le_right _ _)
  have hpos : ∀ i, 0 < (s i).toReal := fun i => ENNReal.toReal_pos (hs0 i).ne' (hstop i)
  refine ⟨fun i => (s i).toReal / 2, fun i => by have := hpos i; positivity, fun i => ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (min_le_left _ (ENNReal.ofReal ((i : ℝ) + 2)))
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by have := hpos i; positivity) (hstop i)]
    linarith [hpos i]
  · refine tendsto_atTop.2 fun M => ?_
    have h1 : ∀ᶠ i in atTop, ENNReal.ofReal (2 * M) < L.toSmoothSeq.T i :=
      L.T_tendsto.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)
    have h2 : ∀ᶠ i : ℕ in atTop, 2 * M < (i : ℝ) + 2 :=
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually_gt_atTop _
    filter_upwards [h1, h2] with i hi1 hi2
    have hlt : ENNReal.ofReal (2 * M) < s i :=
      lt_min hi1 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hi2)
    by_cases hM : 0 ≤ M
    · have := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hstop i)).1 hlt
      linarith
    · linarith [hpos i]

/-- **The row points of Lemma 19.1** (Bamler III, Lem 19.1 with the diagonal argument of
l.7393), over the child `RowBridgeShiftKernelStatement`. Row `i` gets the window
`[-rᵢ, -(i + 1)⁻¹]` with `rᵢ → ∞`, `rᵢ < T_i`, the tolerance `(i + 1)⁻¹`, `ηᵢ` from the child,
and a pole `(x'ᵢ, t'ᵢ)` at precision `min ηᵢ (i + 1)⁻¹` (`SmoothSeq.exists_pole`). The poles
converge to `x_∞` (`convergesToFinal_of_wasserstein`, as in `rowBridgeTimeShift`), and the
shifted kernel pairs are `𝔽`-close to the row pairs. -/
theorem exists_shiftedKernelClose (h19 : RowBridgeShiftKernelStatement)
    (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) :
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧ L.ShiftedKernelClose t' x' := by
  obtain ⟨r, hr0, hrT, hr⟩ := L.exists_scales_lt_T
  have hκ : ∀ i : ℕ, (0 : ℝ) < ((i : ℝ) + 1)⁻¹ := fun i => by positivity
  have hsub : ∀ i, Icc (-r i) (-((i : ℝ) + 1)⁻¹) ⊆ limitTimes (L.toSmoothSeq.T i) := fun i =>
    Icc_subset_limitTimes (by rw [neg_neg]; exact hrT i) (neg_lt_zero.2 (hκ i))
  choose η hη hηP using fun i =>
    h19 L i (-r i) (-((i : ℝ) + 1)⁻¹) (((i : ℝ) + 1)⁻¹) (hsub i) (neg_lt_zero.2 (hκ i)) (hκ i)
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
  refine ⟨t, x', ?_, fun a b hb δ hδ => ?_⟩
  · refine L.convergesToFinal_of_wasserstein t x' ht'
      (fun i => ENNReal.ofReal (min (η i) ((i : ℝ) + 1)⁻¹)) ?_ fun i s hs => ?_
    · simpa using ENNReal.tendsto_ofReal hρt
    · rw [wassersteinOnePrimal_comm,
        wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ i) s (t i) hs (x' i)]
      exact wassersteinOnePrimal_conjugate_kernel_le_of_dirac (L.toSmoothSeq.rowFlow i)
        (L.toSmoothSeq.μ i) s (t i) hs _ (hW i)
  · filter_upwards [hr.eventually_ge_atTop (-a), hκt.eventually (gt_mem_nhds (neg_pos.2 hb)),
      hκt.eventually (gt_mem_nhds hδ)] with i hia hib hiδ
    intro Y ε hε hwin hent hεa
    refine (hηP i (t i) (y i) ((neg_le_neg (min_le_left _ _)).trans_lt (hty i))
      ((hW i).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) a b Y ε hε hwin hent
      (by linarith) (by linarith) hεa).trans ?_
    exact ENNReal.ofReal_le_ofReal hiδ.le

end NoncollapsedRFLimit

end RicciFlow.Bamler.Structure
