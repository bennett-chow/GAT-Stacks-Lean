/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211NashLower

/-! # Bamler III, Theorem 2.11 in the setting of Subsection 2.3, closed over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem `Thm_Nash_on_tangent_cones`
(l.627–633, with `𝒩_x(0) := lim_{τ → 0} 𝒩_x(τ)` at l.624), extended to the setting of
Subsection 2.3 by `Thm_more_general_F_limit` (l.666–671). Its proof (l.7371): "follows from
Theorem 2.10, using [Bamler II, tangent flows as limits], [Bamler I, ε-regularity] and
Lemma 15.16", that is Theorem 15.45 (a)–(c) (l.5245–5256) along the given sequence by
`Cor_RRstar_RR` (l.5264).

The box `BamStructBoxes.bamStruct_thm_2_11_Statement` is closed by
`bamStruct_thm_2_11_of_children` over five statement-only children:

* `Box210RowNashStatement`, `Box210IntrinsicConvergenceStatement` (Theorem 15.45(a) in the
  Subsection 2.3 setting) and `Box210NullEveryStatement` (the null condition at every earlier
  time), reused from box #3;
* Lane C's `RFLimitNashTransferStatement n` (`BoxThm25.lean`, Theorem 15.45(a), (c) for the
  rows at a regular point), reused from box #6;
* `Box211TangentNashStatement` (**tangent-flow Nash convergence with its scaling**: Bamler II,
  tangent flows as limits, with Theorem 2.10 for the tangent flow).

The setting is not a child (`box210Setting`, Lane C). Proved over these children in sibling
files: Theorem 15.45(b), intrinsic, Subsection 2.3 form (`box211EpsRegularity_of_children`,
`Box211EpsRegularity.lean`, with `ε₀` depending on `n` only); `𝒩_x(τ) ≤ 0`
(`NoncollapsedRFLimit.nash_nonpos_of_children`, `Box211NashNonpos.lean`); and Theorem 15.45(c),
lower half (`box211NashLower_of_children`, `Box211NashLower.lean`).

## Glue (proved here)

* **The `ε_n`-gap.** `ε_n := ε₀ / 2` is chosen before `L` (the quantifier order of the box).
  If `𝒩_x(0) = N0 ≥ -ε₀/2 > -ε₀`, then `𝒩_x(τ) > -ε₀` for some small `τ > 0` with `t - τ` a
  limit time; at `r = √τ` the null condition holds by `Box210NullEveryStatement` (every earlier
  time), so `x ∈ ℛ` by ε-regularity. At a regular point `𝒩_x(τ) → 0` as `τ → 0⁺` (upper bound
  `≤ 0`, lower bound from 15.45(c) at good scales, which are all scales here), so `N0 = 0`.
* **The first assertion.** For a tangent flow along `λ_k → ∞`, `τ / λ_k² → 0⁺`, so
  `𝒩_x(τ / λ_k²) → N0`; the child says the same sequence tends to `𝒩_{x'_∞}(τ)`; uniqueness of
  limits gives `𝒩_{x'_∞}(τ) = N0` for every `τ > 0`, and hence also the limit at `0⁺`.

No subsequence is taken in any statement about `L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: Nash convergence to a tangent flow, with scaling** (Bamler III, proof of
`Thm_Nash_on_tangent_cones`, l.7371: Theorem 2.10 with Bamler II's tangent flows as limits,
`SYNThmTangenFlowasLimit` = arXiv Thm 6.58; in the Subsection 2.3 setting by
`Thm_more_general_F_limit`). Let `Q` be a tangent flow of `𝒳` at `x ∈ 𝒳_t` along scales
`λ_k → ∞`, in Bamler's representative (fully defined on `(-∞, 0]`, future continuous,
`H_n`-concentrated). Then for every `τ > 0`, `𝒩_x(τ / λ_k²) → 𝒩_{x'_∞}(τ)`, where `x'_∞` is
the point of `Q_0`.

*Why true.* The rescalings `(𝒳^{-t,λ_k}, ν_x)` converge to `Q`, and each is the limit of the
correspondingly rescaled rows; a diagonal sequence of rescaled smooth rows converges to `Q`
(Bamler II), so `Q` is a noncollapsed `𝔽`-limit of smooth flows with basepoints converging to
`x'_∞`, and Theorem 2.10 for it and for `𝒳` (with the parabolic scale invariance
`𝒩^{λ}(τ) = 𝒩(τ/λ²)` of the smooth entropies) identifies both limits along the whole sequence:
`𝒩_x(σ)` is monotone and bounded as `σ → 0⁺`, so `𝒩_x(τ/λ_k²)` converges along every sequence
`λ_k → ∞`. The representative hypotheses make `basedNash` read Bamler's `𝒩_{x'_∞}`, not a junk
value (Bamler II: the representative is unique up to isometry, and `𝒩` is isometry
invariant). Splitting off the scaling identity would need a Nash entropy of the rescaled
pointed past pair at its basepoint, which is not a time of that pair (`pointedPastPair` is
defined at every time except `t₀`); so the scaling is part of this child. -/
def Box211TangentNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (x : L.flow.Slice t) (Q : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (hQ : Q.HasSingletonSlice 0) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)],
    Tendsto (fun k => (scale k : ℝ)) atTop atTop → L.flow.IsTangentFlowAlong t x Q scale →
    Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
    Q.flow.IsHConcentrated (bamlerHn n) →
    ∀ τ : ℝ, 0 < τ →
      Tendsto (fun k => L.nash t x (τ / (scale k : ℝ) ^ 2)) atTop (𝓝 (Q.basedNash n hQ τ))

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- Near `τ = 0⁺`, `t - τ` is a limit time. -/
theorem NoncollapsedRFLimit.eventually_sub_mem_times (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (t : ℝ) - τ ∈ L.limit.times := by
  have ht : (t : ℝ) ∈ limitTimes Tinf := L.limit.subset t.2
  have hc : Tendsto (fun τ : ℝ => ENNReal.ofReal (τ - t)) (𝓝 0) (𝓝 (ENNReal.ofReal (-t))) := by
    have : Tendsto (fun τ : ℝ => τ - t) (𝓝 0) (𝓝 (0 - t)) := tendsto_id.sub_const _
    rw [zero_sub] at this
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds ht.2))]
    with τ hτ hτT
  exact L.sub_mem_times t.2 hτ hτT

/-- **At a regular point `𝒩_x(τ) → 0` as `τ → 0⁺`** (Theorem 15.45(c)), from the upper bound
`𝒩 ≤ 0`, the lower bound at good scales, and the null condition at every earlier time. -/
theorem NoncollapsedRFLimit.tendsto_nash_zero_of_regular (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement)
    (hlow : Box211NashLowerStatement) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (x : L.flow.Slice t)
    (hx : (⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart) :
    Tendsto (fun τ => L.nash t x τ) (𝓝[>] 0) (𝓝 0) := by
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨δ, hδ, hB⟩ := hlow L hS hIn t x hx (-a / 2) (by linarith)
    have hδ2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < δ ^ 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (pow_pos hδ 2))
    filter_upwards [self_mem_nhdsWithin, hδ2, L.eventually_sub_mem_times t]
      with τ hτ hτδ hb
    have hτ0 : (0 : ℝ) < τ := hτ
    have hr2 : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ0.le
    have hb' : (t : ℝ) - Real.sqrt τ ^ 2 ∈ L.limit.times := by rw [hr2]; exact hb
    have hlt : (t : ℝ) - Real.sqrt τ ^ 2 < t := by rw [hr2]; linarith
    have h := hB (Real.sqrt τ) (Real.sqrt_pos.2 hτ0) ((Real.sqrt_lt' hδ).2 hτδ) hb'
      (hnull L hS hIn t x _ hb' hlt)
    rw [hr2] at h
    linarith
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (L.nash_nonpos_of_children hrow hlim hnull t x hτ).trans_lt ha

/-- **Bamler III, Theorem 2.11 in the Subsection 2.3 setting, closed over its children.** -/
theorem bamStruct_thm_2_11_of_children (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement)
    (htr : ∀ (n : ℕ) [NeZero n], RFLimitNashTransferStatement n)
    (htan : Box211TangentNashStatement) : BamStructBoxes.bamStruct_thm_2_11_Statement := by
  have hlow : Box211NashLowerStatement := box211NashLower_of_children htr hrow hlim
  intro n _
  obtain ⟨ε₀, hε₀, hreg⟩ := box211EpsRegularity_of_children hrow hlim n
  refine ⟨ε₀ / 2, half_pos hε₀, ?_⟩
  intro Y₀ τ₀ Tinf L t x N0 hN0
  refine ⟨?_, fun hle => ?_⟩
  · intro Q hQ hQt _ _ _
    obtain ⟨scale, hsc, hlam, hTF⟩ := hQt
    have hval : ∀ τ > (0 : ℝ), Q.basedNash n hQ τ = N0 := by
      intro τ hτ
      have h1 := @htan n _ Y₀ τ₀ Tinf L t x Q hQ scale hsc hlam hTF ‹_› ‹_› ‹_› τ hτ
      have hsq : Tendsto (fun k => (scale k : ℝ) ^ 2) atTop atTop :=
        hlam.atTop_mul_atTop₀ hlam |>.congr fun k => (sq _).symm
      have h0 : Tendsto (fun k => τ / (scale k : ℝ) ^ 2) atTop (𝓝 0) :=
        hsq.const_div_atTop τ
      have hpos : ∀ k, 0 < τ / (scale k : ℝ) ^ 2 := fun k =>
        div_pos hτ (pow_pos (by
          have := (hsc k).ne
          exact lt_of_le_of_ne (scale k).2 (by exact_mod_cast this.symm)) 2)
      have h0' : Tendsto (fun k => τ / (scale k : ℝ) ^ 2) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩
      exact tendsto_nhds_unique h1 (hN0.comp h0')
    refine ⟨hval, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hval τ hτ).symm
  · have hS := box210Setting L
    have hIn := L.pairFamily_nontrivial
    have hlt : -ε₀ < N0 := by linarith
    obtain ⟨τ, ⟨hτN, hτ⟩, hb⟩ :=
      ((hN0.eventually (lt_mem_nhds hlt)).and self_mem_nhdsWithin |>.and
        (L.eventually_sub_mem_times t)).exists
    have hτ0 : (0 : ℝ) < τ := hτ
    have hr2 : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ0.le
    have hb' : (t : ℝ) - Real.sqrt τ ^ 2 ∈ L.limit.times := by rw [hr2]; exact hb
    have hlt' : (t : ℝ) - Real.sqrt τ ^ 2 < t := by rw [hr2]; linarith
    have hN : -ε₀ ≤ L.nash t x (Real.sqrt τ ^ 2) := by rw [hr2]; exact hτN.le
    have hx := (hreg L hS hIn t x (Real.sqrt τ) (Real.sqrt_pos.2 hτ0) hb'
      (hnull L hS hIn t x _ hb' hlt') hN).2
    exact ⟨tendsto_nhds_unique hN0
      (L.tendsto_nash_zero_of_regular hrow hlim hnull hlow t x hx), hx⟩

end RicciFlow.Bamler.Structure
