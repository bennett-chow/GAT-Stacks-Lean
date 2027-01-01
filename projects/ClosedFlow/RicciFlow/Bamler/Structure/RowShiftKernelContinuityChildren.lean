/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowShiftContinuityChildren
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # The split of child (B3) of Lemma 19.1: row kernels under small backward shifts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift` (l.7379 and
l.7385–7387). `RowShiftKernelContinuityStatement` (`RowShiftContinuityChildren.lean`) bounds
`d_{W_1}^{g_s}(ν_{x,τ+t;s+t}, ν_{x,τ;s})` uniformly for small `t ≤ 0`. We split it into:

* `RowDiagonalConcentrationStatement` (D): on a compact window `[a, b]` of a row,
  `d_{W_1}^{g_s}(ν_{x,τ;s}, δ_x) ≤ C √(τ - s)` for `s ≤ τ` in `[a, b]` and every `x`. It is the
  common core of (B3) and (B4) (`RowShiftMeasureContinuityStatement`).
* `KernelMapMixtureStatement` (M), generic: if, through a measurable map
  `f : 𝒳_r → 𝒳_s`, every `ν_{y,s;r}` is read within `c` of `δ_y`, then `ν_{x,t;r}` is read within
  `c` of `ν_{x,t;s}` (reproduction and the convexity of `W_1`).

`rowShiftKernelContinuity_of_children` proves (B3) over (D), (M) and the distance child (B2)
`RowShiftDistanceContinuityStatement`. With `s' = s + t`, `τ' = τ + t`: if `s ≤ τ'`, then (M) and
(D) at the shifted times (read through (B2)) give `d^{g_s}(ν_{x,τ';s'}, ν_{x,τ';s}) ≤ C √|t| + ε'`,
and kernel contraction to the time `τ'` with (D) gives `d^{g_s}(ν_{x,τ';s}, ν_{x,τ;s}) ≤ C √|t|`.
If `s > τ'`, then `τ - s < |t|` and both kernels are within `C √|t| + ε'` of `δ_x` by (D)
and (B2).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

universe u

namespace RicciFlow.Bamler.Structure

open RowShiftContinuity

/-- **Child (D) of (B3): diagonal concentration of the row kernels on a compact window**
(Bamler II, Lemma 9.19(a), on a smooth row; Bamler III, l.7379). For a compact window
`[a, b] ⊆ (-T_i, 0)` there is `C ≥ 0` such that for `s ≤ τ` in `[a, b]` and every `x ∈ M_i`,
`d_{W_1}^{g_s}(ν_{x,τ;s}, δ_x) = ∫ d_{g_s}(x, y) dν_{x,τ;s}(y) ≤ C √(τ - s)`.
*Why true:* vacuous if `a > b`. On the compact `M_i × [a, b]` the flow is smooth, so
`|Rm| ≤ r⁻²` there for some `r > 0`. The row on `(-T_i, 0)` is an `H_n`-concentrated
(`isHConcentrated_metricFlowOfRicciFlowOn`), intrinsic metric flow with the identity regular
chart (`regularChartOfRicciFlowOn`, after the model change), and `M_i` is compact, so
Lemma 9.19(a) (`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`, `A = 1`,
used exactly so in `LimitRow.exists_edist_center_le`) gives `≤ C₀ √(τ - s)` when
`τ - s ≤ r²`. For `τ - s > r²`, chain `N = ⌈(τ - s)/r²⌉` steps `σ_k` of length `≤ r²`:
kernel contraction (`wassersteinOnePrimal_kernel_mono_of_terminal_times`) gives
`d^{g_s}(ν_{x,τ;s}, δ_x) ≤ ∑_k d^{g_{σ_k}}(ν_{x,σ_{k+1};σ_k}, δ_x) ≤ N C₀ r ≤ C √(τ - s)` with
`C = 2 C₀ √(b - a) / r + C₀`. At `s = τ` both sides vanish (`kernel_refl`). Junk: none.
*Route:* the alternative of the docstring of (B3) (Whitney embedding, conjugate heat equation for
`|ι - ι x|²`, Cauchy–Schwarz) is not needed. *Estimate:* 200–300 lines (curvature bound on the
compact window ~80, the Lemma 9.19(a) application ~80, copied from
`LimitRow.exists_edist_center_le`, the chaining ~80). -/
def RowDiagonalConcentrationStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) (a b : ℝ),
    Icc a b ⊆ limitTimes (S.T i) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s τ : limitTimes (S.T i)) (hsτ : s ≤ τ),
      (s : ℝ) ∈ Icc a b → (τ : ℝ) ∈ Icc a b → ∀ x : (S.rowFlow i).Slice τ,
        wassersteinOnePrimal ((S.rowFlow i).kernelProbability s τ hsτ x)
            (Measure.dirac (sliceId S i τ s x)).toProbabilityMeasure ≤
          ENNReal.ofReal (C * Real.sqrt ((τ : ℝ) - s))

/-- **Child (M) of (B3): reading a reproduced kernel through a map** (generic metric flows;
Bamler III, l.7385–7387, the reproduction step). Let `r ≤ s ≤ t` and `f : 𝒳_r → 𝒳_s` be
measurable. If `d_{W_1}(f_* ν_{y,s;r}, δ_y) ≤ c` for every `y ∈ 𝒳_s`, then
`d_{W_1}(f_* ν_{x,t;r}, ν_{x,t;s}) ≤ c` for every `x ∈ 𝒳_t`.
*Why true:* by `kernel_comp`, `ν_{x,t;r} = ∫ ν_{y,s;r} dν_{x,t;s}(y)`, so
`f_* ν_{x,t;r} = (Kernel.map (kernel r s) f) ∘ₘ ν_{x,t;s}`, while
`ν_{x,t;s} = Kernel.id ∘ₘ ν_{x,t;s}`. The slices are complete and separable, hence second
countable, so `wassersteinOnePrimal_mixtures_le_lintegral` gives
`≤ ∫⁻ d_{W_1}(f_* ν_{y,s;r}, δ_y) dν_{x,t;s}(y) ≤ c`. Junk: none (`c = ∞` is allowed).
*Estimate:* 40–80 lines. -/
def KernelMapMixtureStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (r s t : I) (hrs : r ≤ s) (hst : s ≤ t)
    (f : F.Slice r → F.Slice s), Measurable f → ∀ c : ℝ≥0∞,
    (∀ y : F.Slice s, wassersteinOnePrimal ((F.kernelProbability r s hrs y).map f)
        (Measure.dirac y).toProbabilityMeasure ≤ c) →
    ∀ x : F.Slice t, wassersteinOnePrimal ((F.kernelProbability r t (hrs.trans hst) x).map f)
        (F.kernelProbability s t hst x) ≤ c

/-- `(-T, 0)` is open. -/
private theorem isOpen_limitTimes_kc (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- The equal-time kernel is the point mass. -/
private theorem kernelProbability_self_kc {I : Set ℝ} (F : MetricFlow.{u} I) (r : I)
    (h : r ≤ r) (x : F.Slice r) :
    F.kernelProbability r r h x = (Measure.dirac x).toProbabilityMeasure := by
  apply Subtype.ext
  change F.kernel r r h x = Measure.dirac x
  rw [F.kernel_refl r, ProbabilityTheory.Kernel.id_apply]

/-- Reading a probability at the row time `σ'` in the row slice at `σ`, through the identity of
`M_i`, moves its transport distance to a point mass by at most the distance distortion. -/
private theorem wassersteinOnePrimal_map_sliceId_dirac_le {n : ℕ} [NeZero n] (S : SmoothSeq n)
    (i : ℕ) (σ σ' : limitTimes (S.T i)) {ε' : ℝ}
    (hd : ∀ x y : (S.rowFlow i).Slice σ',
      |dist (sliceId S i σ' σ x) (sliceId S i σ' σ y) - dist x y| ≤ ε')
    (μ : ProbabilityMeasure ((S.rowFlow i).Slice σ')) (y : (S.rowFlow i).Slice σ') :
    wassersteinOnePrimal (μ.map (sliceId S i σ' σ))
        (Measure.dirac (sliceId S i σ' σ y)).toProbabilityMeasure ≤
      wassersteinOnePrimal μ (Measure.dirac y).toProbabilityMeasure + ENNReal.ofReal ε' := by
  rw [wassersteinOnePrimal_comm (μ.map _), wassersteinOnePrimal_comm μ,
    wassersteinOnePrimal_dirac, wassersteinOnePrimal_dirac, toMeasure_map]
  have hpt : ∀ z : (S.rowFlow i).Slice σ',
      edist (sliceId S i σ' σ y) (sliceId S i σ' σ z) ≤ edist y z + ENNReal.ofReal ε' := by
    intro z
    rw [edist_dist, edist_dist]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [(abs_le.mp (hd y z)).2]
  calc ∫⁻ z, edist (sliceId S i σ' σ y) z ∂(Measure.map (sliceId S i σ' σ) (μ : Measure _))
      = ∫⁻ z, edist (sliceId S i σ' σ y) (sliceId S i σ' σ z) ∂(μ : Measure _) :=
        lintegral_map (continuous_const.edist continuous_id).measurable
          (measurable_sliceId S i σ' σ)
    _ ≤ ∫⁻ z, (edist y z + ENNReal.ofReal ε') ∂(μ : Measure _) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Child (B3) of Lemma 19.1 over (D), (M) and (B2)** (Bamler III, `Lem_slight_timeshift`,
l.7379 and l.7385–7387). Take the window `[a - ρ/2, b]` with room below `[a, b]`, the constant
`C` of (D) on it, `η₂` of (B2) at `ε/3`, and `η ≤ ρ/2, η₂` with `C √η ≤ ε/3`. See the module
docstring for the two cases. -/
theorem rowShiftKernelContinuity_of_children (hD : RowDiagonalConcentrationStatement)
    (hM : KernelMapMixtureStatement.{0}) (hB2 : RowShiftDistanceContinuityStatement) :
    RowShiftKernelContinuityStatement := by
  intro n _ S i a b ε hab hε
  by_cases hab' : a ≤ b
  swap
  · exact ⟨1, one_pos, fun t _ _ s _ _ _ _ _ hs => (hab' (hs.1.trans hs.2)).elim⟩
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_limitTimes_kc (S.T i)) a (hab ⟨le_rfl, hab'⟩)
  have hwin : Icc (a - ρ / 2) b ⊆ limitTimes (S.T i) := by
    intro σ hσ
    rcases le_or_gt a σ with h | h
    · exact hab ⟨h, hσ.2⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hσ.1]
  obtain ⟨C, hC, hDC⟩ := hD S i (a - ρ / 2) b hwin
  obtain ⟨η₂, hη₂, hd⟩ := hB2 S i a b (ε / 3) hab (by positivity)
  have hC1 : 0 < C + 1 := by linarith
  have hC1' : C + 1 ≠ 0 := hC1.ne'
  have hq : 0 < ε / (3 * (C + 1)) := div_pos hε (by linarith)
  set δ : ℝ := (ε / (3 * (C + 1))) ^ 2
  have hδpos : 0 < δ := pow_pos hq 2
  refine ⟨min (min (ρ / 2) η₂) δ, lt_min (lt_min (by positivity) hη₂) hδpos, ?_⟩
  intro t ht ht0 s τ s' τ' hsτ hsτ' hs hτ hs' hτ' x
  have htρ : -(ρ / 2) < t :=
    lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) ht
  have ht₂ : -η₂ < t :=
    lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) ht
  have htδ : -t ≤ δ := by
    have := lt_of_le_of_lt (neg_le_neg (min_le_right (min (ρ / 2) η₂) δ)) ht
    linarith
  have hsq : Real.sqrt (-t) ≤ ε / (3 * (C + 1)) :=
    calc Real.sqrt (-t) ≤ Real.sqrt δ := Real.sqrt_le_sqrt htδ
      _ = ε / (3 * (C + 1)) := Real.sqrt_sq hq.le
  have hCs : C * Real.sqrt (-t) ≤ ε / 3 :=
    calc C * Real.sqrt (-t) ≤ (C + 1) * Real.sqrt (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ (C + 1) * (ε / (3 * (C + 1))) := mul_le_mul_of_nonneg_left hsq hC1.le
      _ = ε / 3 := by field_simp
  have hCt : 0 ≤ C * Real.sqrt (-t) := mul_nonneg hC (Real.sqrt_nonneg _)
  have hε3 : 0 ≤ ε / 3 := by positivity
  have hs'w : (s' : ℝ) ∈ Icc (a - ρ / 2) b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hτ'w : (τ' : ℝ) ∈ Icc (a - ρ / 2) b := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsw : (s : ℝ) ∈ Icc (a - ρ / 2) b := ⟨by linarith [hs.1], hs.2⟩
  have hτw : (τ : ℝ) ∈ Icc (a - ρ / 2) b := ⟨by linarith [hτ.1], hτ.2⟩
  have hs's : s' ≤ s := by
    change (s' : ℝ) ≤ s
    linarith
  have hsh := wassersteinOnePrimal_map_sliceId_dirac_le S i s s' (hd t ht₂ ht0 s s' hs hs')
  let G := S.rowFlow i
  by_cases hc : s ≤ τ'
  · have hτ'τ : τ' ≤ τ := by
      change (τ' : ℝ) ≤ τ
      linarith
    -- the shifted base time, through (M), (B2) and (D)
    have h1 : wassersteinOnePrimal ((G.kernelProbability s' τ' hsτ' x).map (sliceId S i s' s))
        (G.kernelProbability s τ' hc x) ≤
        ENNReal.ofReal (C * Real.sqrt (-t)) + ENNReal.ofReal (ε / 3) := by
      refine hM G s' s τ' hs's hc (sliceId S i s' s) (measurable_sliceId S i s' s) _
        (fun y => ?_) x
      refine (hsh (G.kernelProbability s' s hs's y) (sliceId S i s s' y)).trans ?_
      refine add_le_add ((hDC s' s hs's hs'w hsw y).trans (ENNReal.ofReal_le_ofReal ?_)) le_rfl
      rw [hs', sub_add_cancel_left]
    -- the terminal time, through kernel contraction and (D)
    have h2 : wassersteinOnePrimal (G.kernelProbability s τ' hc x)
        (G.kernelProbability s τ hsτ (sliceId S i τ' τ x)) ≤
        ENNReal.ofReal (C * Real.sqrt (-t)) := by
      refine (G.wassersteinOnePrimal_kernel_mono_of_terminal_times s τ' τ' τ hc le_rfl hτ'τ x
        (sliceId S i τ' τ x)).trans ?_
      rw [kernelProbability_self_kc, wassersteinOnePrimal_comm]
      refine (hDC τ' τ hτ'τ hτ'w hτw (sliceId S i τ' τ x)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hτ', sub_add_cancel_left]
    calc _ ≤ _ := wassersteinOnePrimal_triangle _ (G.kernelProbability s τ' hc x) _
      _ ≤ _ := add_le_add h1 h2
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hCt hε3, ← ENNReal.ofReal_add (add_nonneg hCt hε3) hCt]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hlt : (τ' : ℝ) < s := Subtype.coe_lt_coe.mpr (not_le.mp hc)
    have hgap : C * Real.sqrt ((τ : ℝ) - s) ≤ C * Real.sqrt (-t) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC
    have h1 : wassersteinOnePrimal ((G.kernelProbability s' τ' hsτ' x).map (sliceId S i s' s))
        (Measure.dirac (sliceId S i s' s (sliceId S i τ' s' x))).toProbabilityMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (-t)) + ENNReal.ofReal (ε / 3) := by
      refine (hsh (G.kernelProbability s' τ' hsτ' x) (sliceId S i τ' s' x)).trans ?_
      refine add_le_add ((hDC s' τ' hsτ' hs'w hτ'w x).trans (ENNReal.ofReal_le_ofReal ?_)) le_rfl
      refine Eq.trans_le ?_ hgap
      rw [hs', hτ', add_sub_add_right_eq_sub]
    have h2 : wassersteinOnePrimal
        (Measure.dirac (sliceId S i s' s (sliceId S i τ' s' x))).toProbabilityMeasure
        (G.kernelProbability s τ hsτ (sliceId S i τ' τ x)) ≤
        ENNReal.ofReal (C * Real.sqrt (-t)) := by
      rw [wassersteinOnePrimal_comm]
      exact (hDC s τ hsτ hsw hτw (sliceId S i τ' τ x)).trans (ENNReal.ofReal_le_ofReal hgap)
    calc _ ≤ _ := wassersteinOnePrimal_triangle _
          (Measure.dirac (sliceId S i s' s (sliceId S i τ' s' x))).toProbabilityMeasure _
      _ ≤ _ := add_le_add h1 h2
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hCt hε3, ← ENNReal.ofReal_add (add_nonneg hCt hε3) hCt]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure
