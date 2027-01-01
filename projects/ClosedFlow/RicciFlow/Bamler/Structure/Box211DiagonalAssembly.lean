/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211Diagonal
import RicciFlow.Bamler.Structure.Box210Closed

/-! # The diagonal child of box #4, closed over the change of basepoints and Theorem 2.14

Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, l.4143–4163 (`SYNThmTangenFlowasLimit`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.616–620 (Theorem 2.10), l.666–671
(Theorem 2.14).

`Box211TangentDiagonalNashStatement` (`Box211Tangent.lean`) is closed here by
`box211TangentDiagonalNash_of_children` over the box #2 child `Box27DiagonalRowCloseStatement`
(change of basepoints at a fixed scale), the box #3 children `Box210IntrinsicConvergenceStatement`
(proved, `box210IntrinsicConvergence`) and `Box210NullEveryStatement`, and the new child
`Box211DiagonalLimitNashStatement` (Theorem 2.14 (N2) for the known limit `Q`).

1. The given row points `x_j` may have times `t_j ≠ t`. Choose a second sequence `x'_j → x`
   within `𝔉` at the time `t` eventually (`exists_pointConvergesWithin_of_full_times`). By
   Theorem 2.10 for `𝒳` at each fixed scale `σ_k = τ / λ_k²`, `𝒩_{x_j}(σ_k)` and `𝒩_{x'_j}(σ_k)`
   both tend to `𝒩_x(σ_k)`; this gives thresholds `M k` past which they are `1/(k+1)`-close.
2. The thresholds of box #2 for `x'_j` (lower bound `N₀`, change of basepoints `M₂ k`).
3. For every diagonal `i k ≥ max (max N₀ (M₂ k)) (M k)`: the rescaled rows about `x'_{i_k}`
   (`L.rowAt`, `SmoothSeq.rows`) are noncollapsed and, on every compact window, eventually close
   to `Q` (triangle inequality with `box211_tangent_close`); the child gives
   `𝒩^{λ_k}_{x'_{i_k}}(τ) → 𝒩_{x'_∞}(τ)`. The row identity `box27DiagonalRowNash`, step 1 and the
   scaling identity `pointedNashEntropy_rescaled` carry this to the rescaled rows about `x_{i_k}`.

With it, box #4 is `bamStruct_thm_2_11_of_diagonal_children`, over the null child, the Nash
transfer, the change of basepoints and the limit-Nash child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Nash convergence along every fast diagonal of rescaled rows**
(`Box211TangentDiagonalNashStatement`), closed over the change of basepoints, the box #3
children and Theorem 2.14 (N2) for the tangent flow. -/
theorem box211TangentDiagonalNash_of_children (hclose : Box27DiagonalRowCloseStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement)
    (hdl : Box211DiagonalLimitNashStatement) : Box211TangentDiagonalNashStatement := by
  intro n _ Y₀ τ₀ Tinf L X hconv Q hQ scale _ hlam hTF hfull hfc hH τ hτ
  have hS := box210Setting L
  obtain ⟨X', hX0, hconv', htime'⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated (X none)
  have htime : ∀ᶠ j in atTop, ((X' (some j)).time : ℝ) = (X' none).time := by
    rw [hX0]
    exact htime'
  have hTF' : L.flow.IsTangentFlowAlong (X' none).time (X' none).point Q scale := by
    rw [hX0]
    exact hTF
  have htX' : ((X' none).time : ℝ) = (X none).time := by rw [hX0]
  have hnashX' : ∀ σ, L.nash (X' none).time (X' none).point σ =
      L.nash (X none).time (X none).point σ := fun σ => by rw [hX0]
  have hσpos : ∀ k, 0 < τ / (scale k : ℝ) ^ 2 := fun k => div_pos hτ (box211_scale_sq_pos scale k)
  -- Step 1: the two sequences of row points have close entropies at each fixed scale.
  have hA : ∀ k, ∃ M : ℕ, ∀ j, M ≤ j →
      ((X none).time : ℝ) - τ / (scale k : ℝ) ^ 2 ∈ L.limit.times →
      ((X (some j)).time : ℝ) - τ / (scale k : ℝ) ^ 2 ∈ limitTimes (L.toSmoothSeq.T j) ∧
      dist (pointedNashEntropy (L.g j) (L.K j)
          (((X (some j)).time : ℝ) - τ / (scale k : ℝ) ^ 2) (X (some j)).time
          (X (some j)).point.val)
        (pointedNashEntropy (L.g j) (L.K j)
          (((X' (some j)).time : ℝ) - τ / (scale k : ℝ) ^ 2) (X' (some j)).time
          (X' (some j)).point.val) < 1 / ((k : ℝ) + 1) := by
    intro k
    by_cases hb : ((X none).time : ℝ) - τ / (scale k : ℝ) ^ 2 ∈ L.limit.times
    · have hb' : ((X' none).time : ℝ) - τ / (scale k : ℝ) ^ 2 ∈ L.limit.times := by
        rw [htX']
        exact hb
      obtain ⟨h1, h2⟩ := box211_rowNash_tendsto hlim hnull L X hconv (hσpos k) hb
      obtain ⟨-, h3⟩ := box211_rowNash_tendsto hlim hnull L X' hconv' (hσpos k) hb'
      rw [hnashX'] at h3
      have h4 := h2.dist h3
      rw [dist_self] at h4
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.and (h4.eventually (gt_mem_nhds hε)))
      exact ⟨M, fun j hj _ => hM j hj⟩
    · exact ⟨0, fun j _ h => absurd h hb⟩
  choose M hM using hA
  -- Step 2: the thresholds of box #2 for `x'_j`.
  obtain ⟨σ₁, hσ₁, Y, hY⟩ := box27DiagonalNashLower_of_children hlim hnull L X' hconv'
  have ht : ((X' none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X' none).time.2
  obtain ⟨R, -, htR, hRT⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht.2
  have htR' : -((X' none).time : ℝ) < R :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [ht.1])).1 htR
  set δ : ℝ := R + (X' none).time with hδdef
  have hδ : 0 < δ := by linarith
  have hG : ∀ᶠ j in atTop, ((X' (some j)).time : ℝ) = (X' none).time ∧
      ENNReal.ofReal R < L.toSmoothSeq.T j ∧
      ∀ σ ∈ Ioc 0 σ₁, -Y ≤ pointedNashEntropy (L.g j) (L.K j) (((X' (some j)).time : ℝ) - σ)
        (X' (some j)).time (X' (some j)).point.val :=
    htime.and ((L.T_tendsto.eventually (lt_mem_nhds hRT)).and hY)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hG
  have hdT : ∀ j, N₀ ≤ j → ENNReal.ofReal (δ - (X' (some j)).time) ≤ L.toSmoothSeq.T j := by
    intro j hj
    obtain ⟨h1, h2, -⟩ := hN₀ j hj
    rw [h1, hδdef, add_sub_cancel_right]
    exact h2.le
  have hC : ∀ k : ℕ, ∃ M : ℕ, ∀ j, M ≤ j →
      ∀ (d : ℝ) (hd : 0 < d) (hdT : ENNReal.ofReal (d - (X' (some j)).time) ≤ L.toSmoothSeq.T j)
        (a' b' : ℝ), -((k : ℝ) + 1) ≤ a' → a' < b' → b' ≤ -(1 / ((k : ℝ) + 1)) →
        ∀ (h : Icc a' b' ⊆ parabolicTimes (L.limit.times ∩ Iic ((X' none).time : ℝ)) (scale k)
            (-((scale k : ℝ) ^ 2 * (X' none).time)))
          (h' : Icc a' b' ⊆ limitTimes (L.rowAt X' j (scale k) d hd hdT).T),
          fDistance ((L.rowAt X' j (scale k) d hd hdT).pair.restrict h')
            ((L.flow.rescaledPointedPair (X' none).time (X' none).point (scale k)).restrict h)
            ∅ < (k : ℝ≥0∞)⁻¹ := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact eventually_atTop.1 (hclose L X' hconv' htime (scale k) _ _ (by linarith) _
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)))
  choose M₂ hM₂ using hC
  -- Step 3: every diagonal past the thresholds.
  refine ⟨fun k => max (max N₀ (M₂ k)) (M k), fun i hi => ?_⟩
  have hi0 : ∀ k, N₀ ≤ i k := fun k => (le_max_left _ _).trans ((le_max_left _ _).trans (hi k))
  have hi2 : ∀ k, M₂ k ≤ i k := fun k =>
    (le_max_right _ _).trans ((le_max_left _ _).trans (hi k))
  have hi1 : ∀ k, M k ≤ i k := fun k => (le_max_right _ _).trans (hi k)
  let r : ℕ → L.toSmoothSeq.RowChoice := fun k =>
    L.rowAt X' (i k) (scale k) δ hδ (hdT _ (hi0 k))
  have hsq : Tendsto (fun k => (scale k : ℝ) ^ 2) atTop atTop :=
    (hlam.atTop_mul_atTop₀ hlam).congr fun k => (sq _).symm
  have hsqpos : ∀ k, 0 < (scale k : ℝ) ^ 2 := box211_scale_sq_pos scale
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
  have hrow : Tendsto (fun k => (L.toSmoothSeq.rows r).rowNash k τ) atTop
      (𝓝 (Q.basedNash n hQ τ)) := by
    refine hdl (L.toSmoothSeq.rows r) Y τ'
      (ENNReal.tendsto_ofReal_atTop.comp (hsq.atTop_mul_const hδ)) hτ' (fun k => ?_)
      (fun k => ?_) Q hQ hfull hfc hH ?_ τ hτ
    · change ENNReal.ofReal τ' < ENNReal.ofReal ((scale k : ℝ) ^ 2 * δ)
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hsqpos k) hδ)).2 (hτ'T k)
    · rw [box27DiagonalRowNash L.toSmoothSeq r k τ' hτ' (hτ'T k)]
      have hσ : τ' / (scale k : ℝ) ^ 2 ∈ Ioc 0 σ₁ := by
        refine ⟨div_pos hτ' (hsqpos k), ?_⟩
        calc τ' / (scale k : ℝ) ^ 2 ≤ τ' / m := div_le_div_of_nonneg_left hτ'.le hm (hmk k)
          _ = min σ₁ δ / 2 := by rw [hτ'def]; field_simp
          _ ≤ σ₁ := by linarith [min_le_left σ₁ δ]
      exact (hN₀ (i k) (hi0 k)).2.2 _ hσ
    · intro a b hab hb ε hε
      have hε2 : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by simp⟩
      have h1 : ∀ᶠ k : ℕ in atTop, -((k : ℝ) + 1) ≤ a := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-a)] with k hk
        linarith
      have h2 : ∀ᶠ k : ℕ in atTop, b ≤ -(1 / ((k : ℝ) + 1)) := by
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds (neg_pos.2 hb))] with k hk
        linarith
      have h3 : ∀ᶠ k : ℕ in atTop, (k : ℝ≥0∞)⁻¹ < ε / 2 :=
        ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds hε2)
      filter_upwards [h1, h2, h3,
        L.eventually_Icc_subset_rescaled_past (X' none).time scale hlam (a := a) hb,
        box211_tangent_close hTF' L.ordConnected hb hε2] with k hk1 hk2 hk3 hW hQk h'
      calc fDistance (((L.toSmoothSeq.rows r).pair k).restrict h')
            (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅
          ≤ fDistance (((L.toSmoothSeq.rows r).pair k).restrict h')
              ((L.flow.rescaledPointedPair (X' none).time (X' none).point (scale k)).restrict
                hW) ∅ +
            fDistance
              ((L.flow.rescaledPointedPair (X' none).time (X' none).point (scale k)).restrict hW)
              (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ :=
            fDistance_triangle _ _ _ _
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add
            ((hM₂ k (i k) (hi2 k) δ hδ (hdT _ (hi0 k)) a b hk1 hab hk2 hW h').trans hk3)
            (hQk hW)
        _ = ε := ENNReal.add_halves ε
  -- Eventually `t - τ / λ_k²` is a limit time, and `τ < λ_k² δ`.
  have hσ0 : Tendsto (fun k => τ / (scale k : ℝ) ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hsq.const_div_atTop τ, Eventually.of_forall hσpos⟩
  have hB := hσ0.eventually (L.eventually_sub_mem_times (X none).time)
  have hτδ : ∀ᶠ k in atTop, τ < (scale k : ℝ) ^ 2 * δ :=
    (hsq.atTop_mul_const hδ).eventually_gt_atTop τ
  -- The row identity for the rows about `x'_{i_k}`.
  have hR : ∀ᶠ k in atTop, (L.toSmoothSeq.rows r).rowNash k τ =
      pointedNashEntropy (L.g (i k)) (L.K (i k))
        (((X' (some (i k))).time : ℝ) - τ / (scale k : ℝ) ^ 2) (X' (some (i k))).time
        (X' (some (i k))).point.val := by
    filter_upwards [hτδ] with k hk
    exact box27DiagonalRowNash L.toSmoothSeq r k τ hτ hk
  -- The error between the two sequences of row points tends to zero.
  have hE : Tendsto (fun k => pointedNashEntropy (L.g (i k)) (L.K (i k))
        (((X (some (i k))).time : ℝ) - τ / (scale k : ℝ) ^ 2) (X (some (i k))).time
        (X (some (i k))).point.val -
      pointedNashEntropy (L.g (i k)) (L.K (i k))
        (((X' (some (i k))).time : ℝ) - τ / (scale k : ℝ) ^ 2) (X' (some (i k))).time
        (X' (some (i k))).point.val) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hB] with k hk
    rw [← dist_eq_norm]
    exact (hM k (i k) (hi1 k) hk).2.le
  -- The scaling identity on the rows about `x_{i_k}`.
  have hSc : ∀ᶠ k in atTop, pointedNashEntropy
        (rescaledMetricFamily (L.g (i k)) ((scale k : ℝ) ^ 2) (box211_scale_sq_pos scale k)
          ((X (some (i k))).time : ℝ))
        (rescaledKernel n (L.K (i k)) ((scale k : ℝ) ^ 2) ((X (some (i k))).time : ℝ))
        (-τ) 0 (X (some (i k))).point.val =
      pointedNashEntropy (L.g (i k)) (L.K (i k))
        (((X (some (i k))).time : ℝ) - τ / (scale k : ℝ) ^ 2) (X (some (i k))).time
        (X (some (i k))).point.val := by
    filter_upwards [hB] with k hk
    set j := i k
    set t₀ : ℝ := ((X (some j)).time : ℝ)
    have hmem := (hM k j (hi1 k) hk).1
    have ht₀ : t₀ ∈ limitTimes (L.toSmoothSeq.T j) :=
      (L.pairs (some j)).subset (X (some j)).time.2
    have hst : t₀ - τ / (scale k : ℝ) ^ 2 < t₀ := sub_lt_self _ (hσpos k)
    have hIcc := (limitTimes_ordConnected _).out hmem ht₀
    have hK := L.toSmoothSeq.isKernel j _ _ hst hIcc
    have h := pointedNashEntropy_rescaled hK le_rfl hst le_rfl (box211_scale_sq_pos scale k) t₀
      (X (some j)).point.val
    have h1 : (scale k : ℝ) ^ 2 * (t₀ - τ / (scale k : ℝ) ^ 2 - t₀) = -τ := by
      rw [sub_sub_cancel_left, mul_neg, mul_div_assoc',
        mul_div_cancel_left₀ _ (box211_scale_sq_pos scale k).ne']
    rw [h1, sub_self, mul_zero, finrank_euclideanSpace_fin] at h
    exact h
  have hF := hrow.add hE
  rw [add_zero] at hF
  refine hF.congr' ?_
  filter_upwards [hR, hSc] with k hk1 hk2
  rw [hk1, hk2]
  ring

/-- **Bamler III, Theorem 2.11**, over the null child, the Nash transfer, the change of
basepoints at a fixed scale (shared with box #2) and Theorem 2.14 (N2) for the tangent flow. -/
theorem bamStruct_thm_2_11_of_diagonal_children (hnull : Box210NullEveryStatement)
    (htr : ∀ n [NeZero n], RFLimitNashTransferStatement n)
    (hclose : Box27DiagonalRowCloseStatement) (hdl : Box211DiagonalLimitNashStatement) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_three_children hnull htr
    (box211TangentNash_of_children box210IntrinsicConvergence hnull
      (box211TangentDiagonalNash_of_children hclose box210IntrinsicConvergence hnull hdl))

end RicciFlow.Bamler.Structure
