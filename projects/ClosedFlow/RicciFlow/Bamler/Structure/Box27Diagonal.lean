/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27DiagonalRows
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes

/-! # The diagonal of rescaled rows, closed over three children

Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, Subsection "Tangent flows of the
limit" (l.4120–4163); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 2.3
(l.640–681).

`Box27TangentDiagonalRowsStatement` (`Box27Tangent.lean`) is closed here by
`box27TangentDiagonalRows_of_children` over three statement-only children:

* `Box27DiagonalRowCloseStatement` (**change of basepoints at a fixed scale**): for row points
  `x_j → x` within `𝔉` at the time of `x`, and a fixed scale `λ`, the `λ`-rescaled rows about
  `(x_j, t)` are eventually `𝔽`-close to the `λ`-rescaled pair of the past of `x`, uniformly on
  the subwindows of a compact window `[a, b] ⊂ (-∞, 0)`.
* `Box27DiagonalRowNashStatement` (**the Nash entropy of a rescaled row**): `𝒩_{(μ'_{k,t})}(τ)`
  of the `k`-th rescaled row is the pointed Nash entropy `𝒩_{y, t₀}(τ / c)` of the original row.
* `Box27DiagonalNashLowerStatement` (**a uniform lower bound at small scales**): for row points
  `x_j → x` within `𝔉`, `𝒩_{x_j}(σ) ≥ -Y` for all `σ ∈ (0, σ₁]` and all large `j`.

Proved glue: the rows (`SmoothSeq.rows`, `Box27DiagonalRows.lean`) along the diagonal
`i_k = max N (M_k)`, with a fixed depth `δ` (so `T'_k = λ_k² δ → ∞`) and
`τ'_0 = m · min(σ₁, δ) / 2`, where `m = inf_k λ_k² > 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The rescaled row at a row point** `X_j = (x_j, t_j)`: row `j`, rescaled by `λ` about
`(x_j, t_j)`, with depth `d`. -/
def rowAt (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (j : ℕ) (c : ℝ≥0) [NeZero c] (d : ℝ) (hd : 0 < d)
    (hdT : ENNReal.ofReal (d - (X (some j)).time) ≤ L.toSmoothSeq.T j) :
    L.toSmoothSeq.RowChoice where
  j := j
  t₀ := (X (some j)).time
  t₀_mem := (L.pairs (some j)).subset (X (some j)).time.2
  y := (X (some j)).point.val
  c := (c : ℝ) ^ 2
  c_pos := pow_pos (NNReal.coe_pos.2 (NeZero.pos c)) 2
  d := d
  d_pos := hd
  d_le := hdT

end NoncollapsedRFLimit

/-- **Child: change of basepoints at a fixed scale** (Bamler II, `synthflow31-arxiv-2.tex`,
l.4147–4156, with `Thm_change_basepoints` and the scaling law of `d_𝔽`). Let `x_j → x` within
`𝔉` be row points with `t_j = t` eventually. For a fixed scale `λ` and a window `[a, b]` with
`b < 0`, eventually in `j` every rescaled row about `(x_j, t_j)` (any admissible depth) is
`ε`-close, on every subwindow `[a', b'] ⊆ [a, b]`, to the `λ`-rescaled pair of the past of `x`.

*Why true.* By `Thm_change_basepoints` the pairs `(𝒳^j_{≤ t}, ν_{x_j})` `𝔽`-converge within `𝔉`
on compact time-intervals to `(𝒳_{≤ t}, ν_x)`; restricted to `[t + a/λ², t + b/λ²]` (compact in
the past of `t`) their `d_𝔽` tends to `0` (`fDistance_restrict_le_fDistanceWithin`), and so does
it on every subwindow (restriction to a subinterval keeps the correspondence and does not
increase the exceptional time set). Parabolic rescaling by `λ` about `t` multiplies `d_𝔽` by `λ`
(`fDistance_shiftRescale_restrict_Icc`); the rescaled row about `(x_j, t)` is that rescaling of
the pair of the past of `x_j` (its kernel is positive, so the support pairs are the full rows,
and the depth only changes the time domain outside the window). -/
def Box27DiagonalRowCloseStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime),
    L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
    (∀ᶠ j in atTop, ((X (some j)).time : ℝ) = (X none).time) →
    ∀ (c : ℝ≥0) [NeZero c] (a b : ℝ), b < 0 → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop,
      ∀ (d : ℝ) (hd : 0 < d) (hdT : ENNReal.ofReal (d - (X (some j)).time) ≤ L.toSmoothSeq.T j)
        (a' b' : ℝ), a ≤ a' → a' < b' → b' ≤ b →
        ∀ (h : Icc a' b' ⊆ parabolicTimes (L.limit.times ∩ Iic ((X none).time : ℝ)) c
            (-((c : ℝ) ^ 2 * (X none).time)))
          (h' : Icc a' b' ⊆ limitTimes (L.rowAt X j c d hd hdT).T),
          fDistance ((L.rowAt X j c d hd hdT).pair.restrict h')
            ((L.flow.rescaledPointedPair (X none).time (X none).point c).restrict h) ∅ < ε

/-- **Child: the Nash entropy of a rescaled row** (Bamler III, l.657–659; Bamler I, parabolic
invariance of `𝒩`). For `τ ∈ (0, c d)`, the Nash entropy `𝒩_{(μ'_{k,t})}(τ)` of the `k`-th row of
`S.rows r` is the pointed Nash entropy of the original row `j` at `(y, t₀)` and scale `τ / c`.

*Why true.* `μ'_{k,·}` is the kernel flow of `(y, 0)` for the rescaled kernel `K'`, so the
reproduction formula of `rowNash` gives `∫ K'(y', -τ/2; z, -τ) dν_{y,0;-τ/2}(y') = K'(y, 0; z, -τ)`
(semigroup property of the kernel), and `rowNash = -∫ K' log K' dg' - (n/2) log(4πτ) - n/2` is
`pointedNashEntropy g' K' (-τ) 0 y`; `pointedNashEntropy_rescaled` identifies it with
`pointedNashEntropy g K (t₀ - τ/c) t₀ y`. -/
def Box27DiagonalRowNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (r : ℕ → S.RowChoice) (k : ℕ) (τ : ℝ), 0 < τ →
    τ < (r k).c * (r k).d →
    (S.rows r).rowNash k τ =
      pointedNashEntropy (S.g (r k).j) (S.K (r k).j) ((r k).t₀ - τ / (r k).c) (r k).t₀ (r k).y

/-- **Child: a uniform lower bound of the row entropies at small scales** (Bamler III,
Theorem 2.10, l.616–620, and the monotonicity of `τ ↦ 𝒩_x(τ)`, Bamler I). For row points
`x_j → x` within `𝔉` there are `σ₁ > 0` and `Y` with `𝒩_{x_j, t_j}(σ) ≥ -Y` for all
`σ ∈ (0, σ₁]`, for all large `j`.

*Why true.* Choose `σ₁ > 0` with `t - σ₁ ∈ (-T_∞, t)`. By Theorem 2.10 (with
`ν_{x;t-σ₁}(𝒮*) = 0`; `Box210IntrinsicConvergenceStatement`, `Box210NullEveryStatement`),
`𝒩_{x_j}(σ₁) → 𝒩_x(σ₁)`, so `𝒩_{x_j}(σ₁) ≥ 𝒩_x(σ₁) - 1` for large `j`; and `t_j - σ₁` is a row time
for large `j`. `σ ↦ 𝒩_{x_j}(σ)` is non-increasing (`pointedNashEntropy_antitoneOn_scale`), so
`Y = 1 - 𝒩_x(σ₁)` works for every `σ ≤ σ₁`. -/
def Box27DiagonalNashLowerStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime),
    L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∃ Y : ℝ, ∀ᶠ j in atTop, ∀ σ ∈ Ioc 0 σ₁,
      -Y ≤ pointedNashEntropy (L.g j) (L.K j) (((X (some j)).time : ℝ) - σ) (X (some j)).time
        (X (some j)).point.val

/-- A positive sequence tending to `∞` has a positive lower bound. -/
theorem exists_pos_forall_le_of_tendsto_atTop {f : ℕ → ℝ} (hpos : ∀ k, 0 < f k)
    (hf : Tendsto f atTop atTop) : ∃ m : ℝ, 0 < m ∧ ∀ k, m ≤ f k := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hf.eventually_ge_atTop 1)
  have hfin : ∀ N : ℕ, ∃ m : ℝ, 0 < m ∧ ∀ k < N, m ≤ f k := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ N ih =>
      obtain ⟨m, hm, hmk⟩ := ih
      refine ⟨min m (f N), lt_min hm (hpos N), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact (min_le_left _ _).trans (hmk k hk)
      · exact min_le_right _ _
  obtain ⟨m, hm, hmk⟩ := hfin K
  refine ⟨min m 1, lt_min hm one_pos, fun k => ?_⟩
  rcases lt_or_ge k K with hk | hk
  · exact (min_le_left _ _).trans (hmk k hk)
  · exact (min_le_right _ _).trans (hK k hk)

/-- **The diagonal of rescaled rows** (`Box27TangentDiagonalRowsStatement`), closed over the
change-of-basepoints child, the row-Nash child and the lower-bound child. -/
theorem box27TangentDiagonalRows_of_children (hclose : Box27DiagonalRowCloseStatement)
    (hnash : Box27DiagonalRowNashStatement) (hlow : Box27DiagonalNashLowerStatement) :
    Box27TangentDiagonalRowsStatement := by
  intro n _ Y₀ τ₀ Tinf L t x scale _ hscale
  have hS := box210Setting L
  suffices key : ∀ z : L.flow.SpaceTime, ∃ (S : SmoothSeq n) (Y₀' τ₀' : ℝ),
      Tendsto S.T atTop (𝓝 ⊤) ∧ 0 < τ₀' ∧ (∀ i, ENNReal.ofReal τ₀' < S.T i) ∧
      (∀ i, -Y₀' ≤ S.rowNash i τ₀') ∧
      ∀ a b : ℝ, a < b → b < 0 → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
        ∀ (h : Icc a b ⊆ parabolicTimes (L.limit.times ∩ Iic (z.time : ℝ)) (scale k)
            (-((scale k : ℝ) ^ 2 * z.time)))
          (h' : Icc a b ⊆ limitTimes (S.T k)),
          fDistance ((S.pair k).restrict h')
            ((L.flow.rescaledPointedPair z.time z.point (scale k)).restrict h) ∅ < ε from
    key ⟨t, x⟩
  intro z
  obtain ⟨X, rfl, hconv, htime⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
  obtain ⟨σ₁, hσ₁, Y, hY⟩ := hlow L X hconv
  -- A fixed depth `δ` with `-T_∞ < t - δ`.
  have ht : ((X none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X none).time.2
  obtain ⟨R, -, htR, hRT⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht.2
  have htR' : -((X none).time : ℝ) < R :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [ht.1])).1 htR
  set δ : ℝ := R + (X none).time with hδdef
  have hδ : 0 < δ := by linarith
  have hG : ∀ᶠ j in atTop, ((X (some j)).time : ℝ) = (X none).time ∧
      ENNReal.ofReal R < L.toSmoothSeq.T j ∧
      ∀ σ ∈ Ioc 0 σ₁, -Y ≤ pointedNashEntropy (L.g j) (L.K j) (((X (some j)).time : ℝ) - σ)
        (X (some j)).time (X (some j)).point.val :=
    htime.and ((L.T_tendsto.eventually (lt_mem_nhds hRT)).and hY)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hG
  have hdT : ∀ j, N ≤ j → ENNReal.ofReal (δ - (X (some j)).time) ≤ L.toSmoothSeq.T j := by
    intro j hj
    obtain ⟨h1, h2, -⟩ := hN j hj
    rw [h1, hδdef, add_sub_cancel_right]
    exact h2.le
  -- The thresholds of the change of basepoints at the scales `λ_k`.
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ j, M ≤ j →
      ∀ (d : ℝ) (hd : 0 < d) (hdT : ENNReal.ofReal (d - (X (some j)).time) ≤ L.toSmoothSeq.T j)
        (a' b' : ℝ), -((k : ℝ) + 1) ≤ a' → a' < b' → b' ≤ -(1 / ((k : ℝ) + 1)) →
        ∀ (h : Icc a' b' ⊆ parabolicTimes (L.limit.times ∩ Iic ((X none).time : ℝ)) (scale k)
            (-((scale k : ℝ) ^ 2 * (X none).time)))
          (h' : Icc a' b' ⊆ limitTimes (L.rowAt X j (scale k) d hd hdT).T),
          fDistance ((L.rowAt X j (scale k) d hd hdT).pair.restrict h')
            ((L.flow.rescaledPointedPair (X none).time (X none).point (scale k)).restrict h) ∅ <
            (k : ℝ≥0∞)⁻¹ := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact eventually_atTop.1 (hclose L X hconv htime (scale k) _ _ (by linarith) _
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)))
  choose M hM using hM
  -- The diagonal.
  let i : ℕ → ℕ := fun k => max N (M k)
  let r : ℕ → L.toSmoothSeq.RowChoice := fun k =>
    L.rowAt X (i k) (scale k) δ hδ (hdT _ (le_max_left _ _))
  have hsq : Tendsto (fun k => (scale k : ℝ) ^ 2) atTop atTop :=
    (hscale.atTop_mul_atTop₀ hscale).congr fun k => (sq _).symm
  have hsqpos : ∀ k, 0 < (scale k : ℝ) ^ 2 := fun k =>
    pow_pos (NNReal.coe_pos.2 (NeZero.pos (scale k))) 2
  obtain ⟨m, hm, hmk⟩ := exists_pos_forall_le_of_tendsto_atTop hsqpos hsq
  have hmin : 0 < min σ₁ δ := lt_min hσ₁ hδ
  set τ' : ℝ := m * min σ₁ δ / 2 with hτ'def
  have hτ' : 0 < τ' := by positivity
  have hτ'T : ∀ k, τ' < (scale k : ℝ) ^ 2 * δ := by
    intro k
    have h1 : m * min σ₁ δ ≤ m * δ := mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
    have h2 : m * δ ≤ (scale k : ℝ) ^ 2 * δ := mul_le_mul_of_nonneg_right (hmk k) hδ.le
    have h3 : 0 < m * min σ₁ δ := mul_pos hm hmin
    linarith
  refine ⟨L.toSmoothSeq.rows r, Y, τ', ?_, hτ', fun k => ?_, fun k => ?_, ?_⟩
  · exact ENNReal.tendsto_ofReal_atTop.comp (hsq.atTop_mul_const hδ)
  · change ENNReal.ofReal τ' < ENNReal.ofReal ((scale k : ℝ) ^ 2 * δ)
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hsqpos k) hδ)).2 (hτ'T k)
  · rw [hnash L.toSmoothSeq r k τ' hτ' (hτ'T k)]
    have hσ : τ' / (scale k : ℝ) ^ 2 ∈ Ioc 0 σ₁ := by
      refine ⟨div_pos hτ' (hsqpos k), ?_⟩
      calc τ' / (scale k : ℝ) ^ 2 ≤ τ' / m := div_le_div_of_nonneg_left hτ'.le hm (hmk k)
        _ = min σ₁ δ / 2 := by rw [hτ'def]; field_simp
        _ ≤ σ₁ := by linarith [min_le_left σ₁ δ]
    exact (hN (i k) (le_max_left _ _)).2.2 _ hσ
  · intro a b hab hb ε hε
    have h1 : ∀ᶠ k : ℕ in atTop, -((k : ℝ) + 1) ≤ a := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-a)] with k hk
      linarith
    have h2 : ∀ᶠ k : ℕ in atTop, b ≤ -(1 / ((k : ℝ) + 1)) := by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (neg_pos.2 hb))] with k hk
      linarith
    have h3 : ∀ᶠ k : ℕ in atTop, (k : ℝ≥0∞)⁻¹ < ε :=
      ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds hε)
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3 h h'
    exact (hM k (i k) (le_max_right _ _) δ hδ (hdT _ (le_max_left _ _)) a b hk1 hab hk2 h
      h').trans hk3

end RicciFlow.Bamler.Structure
