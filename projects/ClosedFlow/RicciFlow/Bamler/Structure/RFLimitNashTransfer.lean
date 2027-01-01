/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxThm25
import RicciFlow.Bamler.Structure.NashEntropyConvergence

/-! # The Nash-entropy transfer in the setting of Bamler III, §2.3, over Theorem 15.45(a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_NN_in_limit` (a), (c)
(l.5245–5302) with `Cor_RRstar_RR` (l.5264), in the setting of Subsection 2.3 by
`Thm_more_general_F_limit` (l.666–671).

`rfLimitNashTransfer_of_children` proves `RFLimitNashTransferStatement n` (`BoxThm25.lean`,
the only open input of `bamStruct_thm_2_5_of_nashTransfer`) over:

* `Box210RowNashStatement` (Lane B, `Box210.lean`): on the row pairs, the intrinsic
  `limitPointedNash` is the smooth `pointedNashEntropy`;
* `Box210IntrinsicConvergenceStatement` (Lane B, `Box210.lean`): Theorem 15.45(a), intrinsic
  convergence of the pointed Nash entropies under the null condition;
* `Box210NullEveryStatement` (Lane B's def, `Box210.lean`): `ν_{x;s}(𝒮*) = 0` for `s < t`;
* `LimitNashSmallScaleRegularStatement n` (new, here): at a regular point `x` of the limit,
  `𝒩_x(τ)` comes arbitrarily close to `0` from below at arbitrarily small scales (l.624).

The glue is proved: choose `τ = r²` with `𝒩_x(r²) ≥ -ε/2` and `t - r²` a limit time; Theorem
15.45(a) gives `𝒩_{x_k}(r²) → 𝒩_x(r²)`, so eventually `𝒩_{x_k}(r²) > -ε`, and the backward
window `[t_k - r², t_k]` lies in `(-T_k, 0)` by `eventually_sub_sq_mem_times`. No subsequence
is taken; the setting is `NoncollapsedRFLimit.toSetting` with `W = ∅`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: small-scale Nash entropy at a regular limit point** (Bamler III, l.624: for
`x ∈ ℛ`, `𝒩_x(τ) → 0` as `τ ↘ 0`; `Thm_NN_in_limit` (c), l.5245). For every `ε > 0` and
`δ > 0` there is a scale `τ ∈ (0, δ)` with `𝒩_x(τ) ≥ -ε`. This is implied by `𝒩_x(τ) → 0`.

*Why true.* `ℛ` is open and carries a smooth Ricci flow spacetime structure (Bamler II,
Theorem 9.12), so `x` has a backward parabolic neighbourhood isometric to a smooth Ricci flow.
On it the conjugate heat kernel `K(x; ·)` has the Euclidean short-time asymptotics
`(4πτ)^{-n/2} e^{-|·|²/4τ}(1 + o(1))`, and the Gaussian bounds of Bamler II, Theorem 9.12,
make the mass of `ν_{x; t - τ}` outside the neighbourhood, and its entropy contribution,
`o(1)`. Hence `∫ f_x dν_{x;t-τ} → n/2`, i.e. `𝒩_x(τ) → 0`. -/
def LimitNashSmallScaleRegularStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ -ε ≤ L.nash x.time x.point τ

/-- **The Nash-entropy transfer in the setting of §2.3, over Theorem 15.45(a)** and the
small-scale child. -/
theorem rfLimitNashTransfer_of_children (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement)
    {n : ℕ} [NeZero n] (hsmall : LimitNashSmallScaleRegularStatement n) :
    RFLimitNashTransferStatement n := by
  intro Y₀ τ₀ Tinf L X hx hconv ε hε
  have hS := L.toSetting (empty_subset L.J)
  have hIn := L.pairs_nontrivial
  have htL : ((X none).time : ℝ) ∈ L.limit.times := (X none).time.2
  obtain ⟨s, hs, hst⟩ := L.pairs_index_leftOpen none _ (L.limit.subset htL)
  have hs' : s ∈ L.limit.times := L.fullyDefined hs
  obtain ⟨τ, hτ, hτδ, hτN⟩ := hsmall L (X none) hx (ε / 2) (half_pos hε) _ (sub_pos.2 hst)
  let r : ℝ := Real.sqrt τ
  have hr : 0 < r := Real.sqrt_pos.2 hτ
  have hr2 : r ^ 2 = τ := Real.sq_sqrt hτ.le
  have hbase : ((X none).time : ℝ) - r ^ 2 ∈ L.limit.times :=
    L.ordConnected.out hs' htL ⟨by rw [hr2]; linarith, by rw [hr2]; linarith⟩
  have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv (r ^ 2)
    (pow_pos hr 2) hbase
    (hnull L hS hIn (X none).time (X none).point _ hbase (sub_lt_self _ (pow_pos hr 2)))
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hlt : -ε < L.nash (X none).time (X none).point (r ^ 2) := by
    rw [hr2]
    linarith
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r),
    hlimk.eventually (lt_mem_nhds hlt)] with k hk hkN
  have hrowk := hrow L k (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2
  have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset hk.1
  have htk : ((X (some k)).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset (X (some k)).time.2
  refine ⟨(limitTimes_ordConnected _).out hlow htk, ?_⟩
  have h := hkN.le
  rw [hrowk] at h
  exact h

/-- **ConeALE box #6 (`bamStruct_thm_2_5`) over Theorem 15.45(a) and the small-scale child**
(`bamStruct_thm_2_5_of_nashTransfer` with `rfLimitNashTransfer_of_children`). -/
theorem bamStruct_thm_2_5_of_box210Children (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement)
    (hsmall : ∀ n [NeZero n], LimitNashSmallScaleRegularStatement n) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_nashTransfer fun n _ =>
    rfLimitNashTransfer_of_children hrow hlim hnull (hsmall n)

end RicciFlow.Bamler.Structure
