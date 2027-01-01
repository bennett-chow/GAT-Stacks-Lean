/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeShiftKernelChildren
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # Child (B) of Lemma 19.1: the split of `RowShiftContinuityStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift` (l.7379
"by the continuity of a smooth Ricci flow", and the last display l.7385–7387).

`RowShiftContinuityStatement` (`RowBridgeShiftKernelChildren.lean`) bounds, for `t` near `0`,
the `𝔽`-distance over `[a, b]` between the shifted row pair `P = R^{-t, 1}`
(`(M_i, (g_{i,s+t}), (μ_{i,s+t}))`) and the row pair `Q = R = (M_i, (g_{i,s}), (μ_{i,s}))`.
At a time `τ ∈ [a, b]` the slices of `P` and `Q` sit isometrically in the row slices
`A_τ = (M_i, d_{g_{τ+t}})` and `B_τ = (M_i, d_{g_τ})`, which are related by the identity of `M_i`
(`RowShiftContinuity.sliceId`). We split into four children:

* `SliceAmbientComparisonStatement` (generic): if measurable maps `A_τ → B_τ`
  distort distances by at most `ε`, and, read in `B`, the kernels and the distinguished
  probabilities are close, then `d_𝔽 ≤ e + c + 2ε` (glue `A_τ ⊔ B_τ`).
* `RowShiftDistanceContinuityStatement`: `|d_{σ+t} - d_σ| → 0` uniformly on `[a, b]`.
* `RowShiftKernelContinuityStatement`: `d_{W_1}^{g_s}(ν_{x,τ+t;s+t}, ν_{x,τ;s}) → 0` uniformly
  for `s ≤ τ` in `[a, b]` and `x ∈ M_i`.
* `RowShiftMeasureContinuityStatement`: `d_{W_1}^{g_σ}(μ_{σ+t}, μ_σ) → 0` uniformly on `[a, b]`.

`rowShiftContinuity_of_children` proves the frozen statement over the four children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

namespace RowShiftContinuity

/-- The identity of `M_i`, read from the row slice `(M_i, d_{g_σ})` to the row slice
`(M_i, d_{g_{σ'}})`. -/
def sliceId {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) (σ σ' : limitTimes (S.T i)) :
    (S.rowFlow i).Slice σ → (S.rowFlow i).Slice σ' :=
  fun x => x

/-- Both slices carry the Borel structure of `M_i`, so the identity is measurable. -/
theorem measurable_sliceId {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ)
    (σ σ' : limitTimes (S.T i)) : Measurable (sliceId S i σ σ') :=
  fun _ hA => hA

end RowShiftContinuity

open RowShiftContinuity

/-- **Child (B1): comparison through slice-wise almost isometries** (journal Lemma 5.14 with
errors; Bamler III, `Lem_slight_timeshift`, l.7385–7387, the Kuratowski step of l.7379).
Let both pairs be defined on `W`. At every `τ ∈ W` embed the slices of `P` and `Q` isometrically
into complete separable metric spaces `A_τ` and `B_τ`, and let `f_τ : A_τ → B_τ` distort
distances by at most `ε > 0` and be measurable (not necessarily continuous). Assume that,
read in `B` through `f`, the backward kernels are at transport distance at most the distance
of the read points plus `c`, and the distinguished probabilities are at transport distance at
most `e`. Then `d_𝔽(P, Q) ≤ e + c + 2ε` over `W`.
*Why true:* glue `A_τ ⊔ B_τ` along `f_τ` with gap `ε / 2` (Mathlib `Metric.glueMetricApprox`
with `Φ = id`, `Ψ = f_τ`); it is complete and separable, `inl` and `inr` are isometries,
`dist (inl a) (inr (f_τ a)) = ε / 2` (the diagonal coupling `(inl a, inr (f_τ a))` is
measurable since `f_τ` is), and
`dist_B (f_τ a) b ≤ dist (inl a) (inr b) + ε / 2` (since `f_τ` distorts by `≤ ε`). Pushing a
probability by `inl` and by `inr ∘ f_τ` costs `≤ ε / 2` (diagonal coupling), `inr` preserves
transport distance, so the kernel cost is `≤ edist + c + ε` and the probability distance is
`≤ e + ε / 2`; then run the proof of `fDistanceOn_le_of_slice_embeddings`
(`RowShiftKernelSameFlowGeneric.lean`) with additive kernel error: an optimal coupling at each
terminal time has cost `≤ e + ε / 2`, and the kernel transport cost under it is bounded by the
coupling cost plus `c + ε`, with no exceptional time. `A_τ` is nonempty because the slice of `P`
carries a probability measure. Nothing depends on `W` being measurable; `W = ∅` gives `0`.
*Estimate:* 150–250 lines (gluing ~60, pushforward and isometry transport estimates ~60, the
admissible comparison ~60, copied from `fDistanceOn_le_of_slice_embeddings`). -/
def SliceAmbientComparisonStatement : Prop :=
  ∀ {K₁ K₂ W : Set ℝ} (P : MetricFlowPair.{0} K₁) (Q : MetricFlowPair.{0} K₂)
    (h₁ : W ⊆ P.times) (h₂ : W ⊆ Q.times) (A B : W → Type)
    [∀ τ, MetricSpace (A τ)] [∀ τ, MeasurableSpace (A τ)] [∀ τ, BorelSpace (A τ)]
    [∀ τ, CompleteSpace (A τ)] [∀ τ, TopologicalSpace.SeparableSpace (A τ)]
    [∀ τ, MetricSpace (B τ)] [∀ τ, MeasurableSpace (B τ)] [∀ τ, BorelSpace (B τ)]
    [∀ τ, CompleteSpace (B τ)] [∀ τ, TopologicalSpace.SeparableSpace (B τ)]
    (ιP : ∀ τ : W, P.flow.Slice ⟨τ, h₁ τ.2⟩ → A τ)
    (ιQ : ∀ τ : W, Q.flow.Slice ⟨τ, h₂ τ.2⟩ → B τ),
    (∀ τ, Isometry (ιP τ)) → (∀ τ, Isometry (ιQ τ)) →
    ∀ (f : ∀ τ, A τ → B τ), (∀ τ, Measurable (f τ)) → ∀ ε : ℝ, 0 < ε →
    (∀ τ (x y : A τ), |dist (f τ x) (f τ y) - dist x y| ≤ ε) →
    ∀ c e : ℝ≥0∞,
    (∀ (s τ : W) (hst : s ≤ τ) (x : P.flow.Slice ⟨τ, h₁ τ.2⟩)
        (z : Q.flow.Slice ⟨τ, h₂ τ.2⟩),
      wassersteinOnePrimal
          (((P.flow.kernelProbability ⟨s, h₁ s.2⟩ ⟨τ, h₁ τ.2⟩ hst x).map (ιP s)).map (f s))
          ((Q.flow.kernelProbability ⟨s, h₂ s.2⟩ ⟨τ, h₂ τ.2⟩ hst z).map (ιQ s)) ≤
        edist (f τ (ιP τ x)) (ιQ τ z) + c) →
    (∀ τ : W, wassersteinOnePrimal
        (((P.conjugate.probability ⟨τ, h₁ τ.2⟩).map (ιP τ)).map (f τ))
        ((Q.conjugate.probability ⟨τ, h₂ τ.2⟩).map (ιQ τ)) ≤ e) →
    fDistanceOn P Q W ∅ ≤ e + c + ENNReal.ofReal (2 * ε)

/-- **Child (B2): uniform continuity of the row distances under small backward shifts**
(Bamler III, l.7379, "by the continuity of a smooth Ricci flow"). For a compact window
`[a, b] ⊆ (-T_i, 0)` and `ε > 0` there is `η > 0` such that for `t ∈ (-η, 0]`, every
`σ ∈ [a, b]` with `σ + t ∈ (-T_i, 0)` and all `x, y ∈ M_i`,
`|d_{g_σ}(x, y) - d_{g_{σ+t}}(x, y)| ≤ ε`.
*Why true:* if `a > b` it is vacuous. Otherwise `a > -T_i`; take `η ≤ η₀` with
`[a - η₀, b] ⊆ (-T_i, 0)` (any `η₀` if `T_i = ∞`). On the compact `M_i × [a - η₀, b]` the flow
is smooth, so `|∂_t g| = 2|Rc| ≤ C g` there and `e^{-C|t|} g_σ ≤ g_{σ+t} ≤ e^{C|t|} g_σ`; hence
`|d_{σ+t} - d_σ| ≤ (e^{C η} - 1) · diam_{g_σ}(M_i)`, and the diameters are bounded on the
window (compare with `g_a`). Junk: none, the distances are the real length distances of the
compact connected slices.
*Estimate:* 150–300 lines (metric comparison from a time-derivative bound, length comparison
`riemannianEDistOf` under `g ≤ λ g'`, diameter bound). -/
def RowShiftDistanceContinuityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) (a b ε : ℝ),
    Icc a b ⊆ limitTimes (S.T i) → 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, -η < t → t ≤ 0 → ∀ σ σ' : limitTimes (S.T i),
      (σ : ℝ) ∈ Icc a b → (σ' : ℝ) = σ + t → ∀ x y : (S.rowFlow i).Slice σ',
        |dist (sliceId S i σ' σ x) (sliceId S i σ' σ y) - dist x y| ≤ ε

/-- **Child (B3): uniform `W_1`-continuity of the row kernels under small backward shifts**
(Bamler III, l.7379 and l.7385–7387). For a compact window `[a, b] ⊆ (-T_i, 0)` and `ε > 0`
there is `η > 0` such that for `t ∈ (-η, 0]`, all `s ≤ τ` in `[a, b]` with `s + t, τ + t` in
`(-T_i, 0)`, and all `x ∈ M_i`, `d_{W_1}^{g_s}(ν_{x,τ+t;s+t}, ν_{x,τ;s}) ≤ ε`.
*Why true:* vacuous if `a > b`; otherwise work on the compact `M_i × [a - η₀, b]` as in (B2),
where `d_{g_{s+t}} ≤ L d_{g_s}` and `d_{g_s} ≤ L d_{g_{s+t}}` with `L` near `1`. The core is
**diagonal concentration**: `∫ d_{g_s}(x, y) dν_{x,τ;s}(y) ≤ C √(τ - s)` uniformly for
`a - η₀ ≤ s ≤ τ ≤ b` and `x` (embed `M_i` smoothly into `ℝ^N`, Mathlib's compact Whitney
embedding, so `d_{g_s}(x, y) ≤ C |ι x - ι y|`; for the smooth `φ = |ι - ι x|²`,
`|∫ φ dν_{x,τ;s} - φ(x)| ≤ (τ - s) sup |Δ_{g_σ} φ|` from the conjugate heat equation
`∂_σ ∫ φ dν_σ = -∫ Δ φ dν_σ`; Cauchy–Schwarz). Then, if `s ≤ τ + t`, reproduction
`ν_{x,τ;s} = ∫ ν_{y,τ+t;s} dν_{x,τ;τ+t}(y)` and kernel contraction give
`d_{W_1}^{g_s}(ν_{x,τ;s}, ν_{x,τ+t;s}) ≤ ∫ d_{g_{τ+t}}(x, y) dν_{x,τ;τ+t} ≤ C √|t|`, and
reproduction `ν_{x,τ+t;s+t} = ∫ ν_{y,s;s+t} dν_{x,τ+t;s}(y)` gives
`d_{W_1}^{g_s}(ν_{x,τ+t;s+t}, ν_{x,τ+t;s}) ≤ L · sup_y ∫ d_{g_{s+t}}(y, ·) dν_{y,s;s+t} ≤ LC √|t|`.
If `s > τ + t` then `τ - s < |t|` and both kernels are within `LC √|t|` of `δ_x`. At `s = τ`
both kernels are `δ_x` (`kernel_refl`). Junk: none.
*Estimate:* 300–400 lines (diagonal concentration ~200, the two reproduction estimates ~100,
case split ~50); the diagonal concentration may be split off as its own child. -/
def RowShiftKernelContinuityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) (a b ε : ℝ),
    Icc a b ⊆ limitTimes (S.T i) → 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, -η < t → t ≤ 0 → ∀ (s τ s' τ' : limitTimes (S.T i))
      (hsτ : s ≤ τ) (hsτ' : s' ≤ τ'), (s : ℝ) ∈ Icc a b → (τ : ℝ) ∈ Icc a b →
      (s' : ℝ) = s + t → (τ' : ℝ) = τ + t → ∀ x : (S.rowFlow i).Slice τ',
        wassersteinOnePrimal
            (((S.rowFlow i).kernelProbability s' τ' hsτ' x).map (sliceId S i s' s))
            ((S.rowFlow i).kernelProbability s τ hsτ (sliceId S i τ' τ x)) ≤
          ENNReal.ofReal ε

/-- **Child (B4): uniform `W_1`-continuity of `μ_i` under small backward shifts** (Bamler III,
l.7385–7387, with the shifted kernel replaced by the shifted `μ`). For a compact window
`[a, b] ⊆ (-T_i, 0)` and `ε > 0` there is `η > 0` such that for `t ∈ (-η, 0]` and every
`σ ∈ [a, b]` with `σ + t ∈ (-T_i, 0)`, `d_{W_1}^{g_σ}(μ_{i,σ+t}, μ_{i,σ}) ≤ ε`.
*Why true:* vacuous if `a > b`. Otherwise, by reproduction
`μ_{σ+t} = ∫ ν_{x,σ;σ+t} dμ_σ(x)` (the conjugate heat flow property of `S.μ i`), coupling
`ν_{x,σ;σ+t}` with `δ_x` gives
`d_{W_1}^{g_σ}(μ_{σ+t}, μ_σ) ≤ ∫ ∫ d_{g_σ}(x, y) dν_{x,σ;σ+t}(y) dμ_σ(x)
  ≤ L · sup_x ∫ d_{g_{σ+t}}(x, y) dν_{x,σ;σ+t}(y) ≤ L C √|t|`,
with `L` and the diagonal concentration constant `C` from (B2) and (B3) on the window
`[a - η₀, b]`. Junk: none.
*Estimate:* 80–150 lines given the diagonal concentration lemma of (B3)
(`AmbientMixture`-style mixture estimate for `W_1`). -/
def RowShiftMeasureContinuityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) (a b ε : ℝ),
    Icc a b ⊆ limitTimes (S.T i) → 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, -η < t → t ≤ 0 → ∀ σ σ' : limitTimes (S.T i),
      (σ : ℝ) ∈ Icc a b → (σ' : ℝ) = σ + t →
        wassersteinOnePrimal (((S.μ i).probability σ').map (sliceId S i σ' σ))
            ((S.μ i).probability σ) ≤ ENNReal.ofReal ε

/-- `(-T, 0)` is open. -/
private theorem isOpen_limitTimes' (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- For a window `[a, b] ⊆ (-T, 0)` there is room below: small backward shifts stay inside. -/
private theorem exists_shift_room {T : ℝ≥0∞} {a b : ℝ} (hab : Icc a b ⊆ limitTimes T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, -ρ < t → t ≤ 0 → ∀ τ ∈ Icc a b, τ + t ∈ limitTimes T := by
  by_cases hab' : a ≤ b
  · obtain ⟨ρ, hρ, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_limitTimes' T) a (hab ⟨le_rfl, hab'⟩)
    refine ⟨ρ, hρ, fun t ht ht0 τ hτ => ?_⟩
    have ha : a + t ∈ limitTimes T := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact ⟨ht, by linarith⟩)
    exact (limitTimes_ordConnected T).out ha (hab ⟨hab', le_rfl⟩)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · exact ⟨1, one_pos, fun t _ _ τ hτ => absurd (hτ.1.trans hτ.2) hab'⟩

/-- **Lemma 19.1, last display, continuity part, over the children (B1)–(B4)** (Bamler III,
`Lem_slight_timeshift`, l.7379 and l.7385–7387). Take `η` below the room `ρ` of the window and
below the `η`'s of (B2) at `δ / 8`, (B3) at `δ / 4` and (B4) at `δ / 4`. Embed the slices of the
shifted pair at `τ` into the row slice at `τ + t`, and those of the row pair into the row slice
at `τ`; both kernels and probabilities are those of the row flow. The kernel error is
(B3) plus kernel contraction, the probability error is (B4), and (B1) gives
`δ / 4 + δ / 4 + 2 · δ / 8 = δ`. -/
theorem rowShiftContinuity_of_children (hB1 : SliceAmbientComparisonStatement)
    (hB2 : RowShiftDistanceContinuityStatement) (hB3 : RowShiftKernelContinuityStatement)
    (hB4 : RowShiftMeasureContinuityStatement) : RowShiftContinuityStatement := by
  intro n _ S i a b δ hab _ hδ
  obtain ⟨ρ, hρ, hroom⟩ := exists_shift_room hab
  obtain ⟨η₂, hη₂, hd⟩ := hB2 S i a b (δ / 8) hab (by positivity)
  obtain ⟨η₃, hη₃, hk⟩ := hB3 S i a b (δ / 4) hab (by positivity)
  obtain ⟨η₄, hη₄, hm⟩ := hB4 S i a b (δ / 4) hab (by positivity)
  refine ⟨min (min ρ η₂) (min η₃ η₄), lt_min (lt_min hρ hη₂) (lt_min hη₃ hη₄), ?_⟩
  intro t ht
  have ht0 : (t : ℝ) ≤ 0 := t.2.1.le
  have htρ : -ρ < t := (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))).trans_lt ht
  have ht₂ : -η₂ < t := (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))).trans_lt ht
  have ht₃ : -η₃ < t := (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans_lt ht
  have ht₄ : -η₄ < t := (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans_lt ht
  let G := S.rowFlow i
  let μ := S.μ i
  let P := (S.pair i).shiftRescale (t : ℝ) 1
  have h₁ : Icc a b ⊆ P.times := fun τ hτ => by
    change (τ - -(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ limitTimes (S.T i)
    rw [NNReal.coe_one, one_pow, one_mul, div_one, sub_neg_eq_add]
    exact hroom t htρ ht0 τ hτ
  have h₂ : Icc a b ⊆ (S.pair i).times := hab
  -- the row times `τ + t` and `τ`
  let T : Icc a b → limitTimes (S.T i) := fun τ =>
    parabolicPreTime (I := limitTimes (S.T i)) (c := 1)
      (t₀ := -(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) ⟨τ, h₁ τ.2⟩
  have hT : ∀ τ : Icc a b, (T τ : ℝ) = τ + t := fun τ => by
    change ((τ : ℝ) - -(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) / ((1 : ℝ≥0) : ℝ) ^ 2 = τ + t
    rw [NNReal.coe_one, one_pow, one_mul, div_one, sub_neg_eq_add]
  let O : Icc a b → limitTimes (S.T i) := fun τ => ⟨τ, h₂ τ.2⟩
  have hle : ∀ s τ : Icc a b, s ≤ τ → T s ≤ T τ := fun s τ hst => by
    change (T s : ℝ) ≤ T τ
    rw [hT s, hT τ]
    linarith [show (s : ℝ) ≤ τ from hst]
  have hleO : ∀ s τ : Icc a b, s ≤ τ → O s ≤ O τ := fun _ _ hst => hst
  let ιP : ∀ τ : Icc a b, P.flow.Slice ⟨τ, h₁ τ.2⟩ → G.Slice (T τ) := fun τ z =>
    ((ScaledMetric.val z : ↥((μ.probability (T τ) : Measure (G.Slice (T τ)))).support) :
      G.Slice (T τ))
  let ιQ : ∀ τ : Icc a b, (S.pair i).flow.Slice ⟨τ, h₂ τ.2⟩ → G.Slice (O τ) := fun τ z =>
    ((show ↥((μ.probability (O τ) : Measure (G.Slice (O τ)))).support from z) :
      G.Slice (O τ))
  have hιP : ∀ τ, Isometry (ιP τ) := by
    intro τ z z'
    change _ = ((1 : ℝ≥0) : ℝ≥0∞) * edist (ScaledMetric.val z) (ScaledMetric.val z')
    rw [ENNReal.coe_one, one_mul]
    rfl
  have hιQ : ∀ τ, Isometry (ιQ τ) := fun _ => isometry_subtype_coe
  -- both kernels and probabilities are those of the row flow
  have hPk : ∀ (s τ : Icc a b) (hst : s ≤ τ) (z : P.flow.Slice ⟨τ, h₁ τ.2⟩),
      (P.flow.kernelProbability ⟨s, h₁ s.2⟩ ⟨τ, h₁ τ.2⟩ hst z).map (ιP s) =
        G.kernelProbability (T s) (T τ) (hle s τ hst) (ιP τ z) := by
    intro s τ hst z
    apply Subtype.ext
    let e := (S.pair i).flow.parabolicRescaleEquiv 1 (-(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ)))
      ⟨s, h₁ s.2⟩
    refine ((Measure.map_map measurable_subtype_coe e.symm.measurable).symm.trans ?_).trans
      (ofConjugateHeatFlowSupport_map_kernel μ _ _ _ _)
    exact congrArg _ (map_symm_parabolicRescale_kernel (S.pair i).flow 1
      (-(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) (s' := ⟨s, h₁ s.2⟩) (t' := ⟨τ, h₁ τ.2⟩) hst z)
  have hQk : ∀ (s τ : Icc a b) (hst : s ≤ τ) (z : (S.pair i).flow.Slice ⟨τ, h₂ τ.2⟩),
      ((S.pair i).flow.kernelProbability ⟨s, h₂ s.2⟩ ⟨τ, h₂ τ.2⟩ hst z).map (ιQ s) =
        G.kernelProbability (O s) (O τ) (hleO s τ hst) (ιQ τ z) := by
    intro s τ hst z
    apply Subtype.ext
    exact ofConjugateHeatFlowSupport_map_kernel μ _ _ hst z
  have hPp : ∀ τ : Icc a b,
      (P.conjugate.probability ⟨τ, h₁ τ.2⟩).map (ιP τ) = μ.probability (T τ) := by
    intro τ
    apply Subtype.ext
    refine Eq.trans ?_ (ofConjugateHeatFlowSupport_map_probability μ (T τ))
    change Measure.map (ιP τ) (Measure.map ((S.pair i).flow.parabolicRescaleEquiv 1
      (-(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) ⟨τ, h₁ τ.2⟩)
        ((S.pair i).conjugate.probability (T τ) : Measure _)) = _
    exact Measure.map_map (hιP τ).continuous.measurable (MeasurableEquiv.measurable _)
  have hQp : ∀ τ : Icc a b,
      ((S.pair i).conjugate.probability ⟨τ, h₂ τ.2⟩).map (ιQ τ) = μ.probability (O τ) := by
    intro τ
    apply Subtype.ext
    exact ofConjugateHeatFlowSupport_map_probability μ (O τ)
  have key := hB1 P (S.pair i) h₁ h₂ (fun τ => G.Slice (T τ)) (fun τ => G.Slice (O τ)) ιP ιQ
    hιP hιQ (fun τ => sliceId S i (T τ) (O τ)) (fun τ => measurable_sliceId S i (T τ) (O τ))
    (δ / 8) (by positivity)
    (fun τ x y => hd t ht₂ ht0 (O τ) (T τ) τ.2 (hT τ) x y)
    (ENNReal.ofReal (δ / 4)) (ENNReal.ofReal (δ / 4)) (fun s τ hst x z => ?_) (fun τ => ?_)
  · refine key.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [hPk s τ hst x, hQk s τ hst z]
    calc _ ≤ wassersteinOnePrimal
            ((G.kernelProbability (T s) (T τ) (hle s τ hst) (ιP τ x)).map
              (sliceId S i (T s) (O s)))
            (G.kernelProbability (O s) (O τ) (hleO s τ hst)
              (sliceId S i (T τ) (O τ) (ιP τ x))) +
          wassersteinOnePrimal
            (G.kernelProbability (O s) (O τ) (hleO s τ hst)
              (sliceId S i (T τ) (O τ) (ιP τ x)))
            (G.kernelProbability (O s) (O τ) (hleO s τ hst) (ιQ τ z)) :=
          wassersteinOnePrimal_triangle _ _ _
      _ ≤ ENNReal.ofReal (δ / 4) + edist (sliceId S i (T τ) (O τ) (ιP τ x)) (ιQ τ z) :=
          add_le_add (hk t ht₃ ht0 (O s) (O τ) (T s) (T τ) (hleO s τ hst) (hle s τ hst)
            s.2 τ.2 (hT s) (hT τ) (ιP τ x)) (G.wassersteinOnePrimal_kernel_le_edist _ _ _ _ _)
      _ = _ := add_comm _ _
  · rw [hPp τ, hQp τ]
    exact hm t ht₄ ht0 (O τ) (T τ) τ.2 (hT τ)

end RicciFlow.Bamler.Structure
