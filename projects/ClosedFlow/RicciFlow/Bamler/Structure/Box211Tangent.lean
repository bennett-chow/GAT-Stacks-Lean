/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211Four
import RicciFlow.Bamler.Entropy.ParabolicScaling

/-! # Tangent-flow Nash convergence with its scaling, closed over a diagonal child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_Nash_on_tangent_cones`
(l.7371): Theorem 2.10 together with Bamler II (`synthflow31-arxiv-2.tex`, Subsection
"Tangent flows of the limit", l.4120–4163, the unnumbered theorem `SYNThmTangenFlowasLimit`,
arXiv Thm 6.58): tangent flows of an `𝔽`-limit are `𝔽`-limits of rescalings of the rows along a
diagonal sequence.

`Box211TangentNashStatement` (`Box211.lean`) is closed here by `box211TangentNash_of_children`
over the box #3 children `Box210IntrinsicConvergenceStatement`, `Box210NullEveryStatement` and
one new child, `Box211TangentDiagonalNashStatement`. With it, box #4 is
`bamStruct_thm_2_11_of_tangent_diagonal`, over the box #3 children, Lane C's transfer core and
the diagonal child.

## Design: the scaling is done on the smooth rows

The rescaled pointed past pair of `𝒳` has no time `t₀`, so a scaling identity for `𝒩_x` cannot
be split off on the limit. On the smooth rows the basepoint time is a time of the flow, and the
identity `𝒩^{λ}_{x_i}(τ) = 𝒩_{x_i}(τ / λ²)` is the proved `pointedNashEntropy_rescaled`.
So the argument runs through the rows:

1. Fix row points `x_i → x` within `𝔉` (`exists_pointConvergesWithin_of_full_times`).
2. **Theorem 2.10 for `𝒳` at each fixed scale** (proved here over the box #3 children): for
   every `k` with `t - τ/λ_k²` a limit time, eventually in `i` the smooth entropy
   `𝒩_{x_i}(τ/λ_k²)` is within `1/(k+1)` of `𝒩_x(τ/λ_k²)`. This gives thresholds `M k`.
3. **The child** gives thresholds `N k` such that along EVERY diagonal `i k ≥ N k` the rescaled
   smooth entropies `𝒩^{λ_k}_{x_{i_k}}(τ)` tend to `𝒩_{x'_∞}(τ)` (Bamler II's diagonal sequence
   converges to `Q`, and Theorem 2.10 holds for the noncollapsed limit `Q`).
4. Along `i k = max (N k) (M k)`, the scaling identity and step 2 give
   `𝒩_x(τ/λ_k²) → 𝒩_{x'_∞}(τ)` along the whole sequence `k`.

No subsequence is taken, and no monotonicity in `τ` is needed: the child holds along every
sufficiently fast diagonal, not along one chosen subsequence.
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

/-- The squares of nonzero scales are positive. -/
theorem box211_scale_sq_pos (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] (k : ℕ) :
    0 < (scale k : ℝ) ^ 2 :=
  pow_pos (NNReal.coe_pos.2 (NeZero.pos (scale k))) 2

/-- **Child: Nash convergence along every fast diagonal of rescaled rows** (Bamler II,
`synthflow31-arxiv-2.tex`, l.4143–4163, `SYNThmTangenFlowasLimit` = arXiv Thm 6.58, with
Theorem 2.10 of Bamler III for the limit `Q`, l.616–620, in the form `Thm_NN_in_limit` (a),
l.5251, along the whole sequence by `Cor_RRstar_RR`). Let `x_i → x` within `𝔉` be row points
converging to `x ∈ 𝒳_t`, and let `Q` be a tangent flow of `𝒳` at `x` along `λ_k → ∞`, in
Bamler's representative (fully defined on `(-∞, 0]`, future continuous, `H_n`-concentrated).
For `τ > 0` there are thresholds `N k` such that for every diagonal `i k ≥ N k`, the smooth
pointed Nash entropies at scale `τ` of the rows `i k`, parabolically rescaled by `λ_k` about the
time of `x_{i_k}`, tend to `𝒩_{x'_∞}(τ)`, where `x'_∞` is the point of `Q_0`.

*Why true.* Bamler II, l.4147–4158: the rows' pairs of the past of `x_i` `𝔽`-converge to that of
`x` (Theorem `Thm_change_basepoints`); for every `k` and `T`, if `i` is large the `λ_k`-rescaled
row is `d_𝔽`-close to the `λ_k`-rescaling of `𝒳` on `[-T, 0]`, which is itself close to `Q`
for large `k`. Choosing `N k` so that for `i ≥ N k` the error is `≤ 1/k` on `[-k, 0]`, every
diagonal `i k ≥ N k` `𝔽`-converges to `Q` on compact time-intervals within a correspondence
(`Thm_conv_to_conv_within_cpt_ti`), with basepoints the rows' points at time `0`. The rescaled
rows are noncollapsed: `𝒩_{x_i}(σ)` is non-increasing in `σ` and bounded below at a fixed
`σ₁` for large `i` (Theorem 2.10 for `𝒳`), so `𝒩^{λ_k}_{x_{i_k}}(λ_k² σ₁) ≥ -Y`. Hence
Theorem 2.10 for `Q` applies at `x'_∞` (with `ν_{x'_∞;-τ}(𝒮*) = 0` from the codimension-`4`
singular set of the noncollapsed limit `Q`); `basedNash` reads Bamler's `𝒩_{x'_∞}` since `Q`
is the representative. Only finitely many `k` can have a junk time window, which does not
affect the limit. -/
def Box211TangentDiagonalNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime),
    L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
    ∀ (Q : MetricFlowPair.{0} (Iic (0 : ℝ))) (hQ : Q.HasSingletonSlice 0) (scale : ℕ → ℝ≥0)
      [∀ k, NeZero (scale k)],
    Tendsto (fun k => (scale k : ℝ)) atTop atTop →
    L.flow.IsTangentFlowAlong (X none).time (X none).point Q scale →
    Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
    Q.flow.IsHConcentrated (bamlerHn n) →
    ∀ τ : ℝ, 0 < τ → ∃ N : ℕ → ℕ, ∀ i : ℕ → ℕ, (∀ k, N k ≤ i k) →
      Tendsto (fun k => pointedNashEntropy
          (rescaledMetricFamily (L.g (i k)) ((scale k : ℝ) ^ 2) (box211_scale_sq_pos scale k)
            ((X (some (i k))).time : ℝ))
          (rescaledKernel n (L.K (i k)) ((scale k : ℝ) ^ 2) ((X (some (i k))).time : ℝ))
          (-τ) 0 (X (some (i k))).point.val)
        atTop (𝓝 (Q.basedNash n hQ τ))

/-- **Tangent-flow Nash convergence with its scaling, closed over its children.** -/
theorem box211TangentNash_of_children (hlim : Box210IntrinsicConvergenceStatement)
    (hnull : Box210NullEveryStatement) (hdiag : Box211TangentDiagonalNashStatement) :
    Box211TangentNashStatement := by
  intro n _ Y₀ τ₀ Tinf L t x Q hQ scale _ hlam hTF hfull hfc hH τ hτ
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  suffices key : ∀ z : L.flow.SpaceTime, L.flow.IsTangentFlowAlong z.time z.point Q scale →
      Tendsto (fun k => L.nash z.time z.point (τ / (scale k : ℝ) ^ 2)) atTop
        (𝓝 (Q.basedNash n hQ τ)) from key ⟨t, x⟩ hTF
  intro z hTFz
  obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
  have hσpos : ∀ k, 0 < τ / (scale k : ℝ) ^ 2 := fun k => div_pos hτ (box211_scale_sq_pos scale k)
  have hTt : Tendsto (fun j => ((X (some j)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  -- Theorem 2.10 for `𝒳` at each fixed scale `τ / λ_k²`.
  have hrowk : ∀ k, ∃ M : ℕ, ∀ j, M ≤ j →
      ((X none).time : ℝ) - τ / (scale k : ℝ) ^ 2 ∈ L.limit.times →
      ((X (some j)).time : ℝ) - τ / (scale k : ℝ) ^ 2 ∈ limitTimes (L.toSmoothSeq.T j) ∧
      dist (pointedNashEntropy (L.g j) (L.K j)
          (((X (some j)).time : ℝ) - τ / (scale k : ℝ) ^ 2) (X (some j)).time
          (X (some j)).point.val)
        (L.nash (X none).time (X none).point (τ / (scale k : ℝ) ^ 2)) < 1 / ((k : ℝ) + 1) := by
    intro k
    by_cases hb : ((X none).time : ℝ) - τ / (scale k : ℝ) ^ 2 ∈ L.limit.times
    · have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv _
        (hσpos k) hb (hnull L hS hIn (X none).time (X none).point _ hb (sub_lt_self _ (hσpos k)))
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨M, hM⟩ := eventually_atTop.1 ((hlimk.eventually (Metric.ball_mem_nhds _ hε)).and
        (eventually_sub_sq_mem_times hS X hb hTt (hσpos k).le))
      refine ⟨M, fun j hj _ => ?_⟩
      obtain ⟨h1, h2⟩ := hM j hj
      refine ⟨(L.pairs (some j)).subset h2.1, ?_⟩
      rw [← box210RowNash L j (X (some j)) _ (hσpos k) h2.1 h2.2]
      exact h1
    · exact ⟨0, fun j _ h => absurd h hb⟩
  choose M hM using hrowk
  obtain ⟨N, hN⟩ := hdiag L X hconv Q hQ scale hlam hTFz hfull hfc hH τ hτ
  have hA := hN (fun k => max (N k) (M k)) (fun k => le_max_left _ _)
  -- Eventually `t - τ / λ_k²` is a limit time.
  have hsq : Tendsto (fun k => (scale k : ℝ) ^ 2) atTop atTop :=
    hlam.atTop_mul_atTop₀ hlam |>.congr fun k => (sq _).symm
  have hσ0 : Tendsto (fun k => τ / (scale k : ℝ) ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hsq.const_div_atTop τ, Eventually.of_forall hσpos⟩
  have hB := hσ0.eventually (L.eventually_sub_mem_times (X none).time)
  -- The error of the diagonal rows tends to zero.
  have hE : Tendsto (fun k => pointedNashEntropy (L.g (max (N k) (M k))) (L.K (max (N k) (M k)))
        (((X (some (max (N k) (M k)))).time : ℝ) - τ / (scale k : ℝ) ^ 2)
        (X (some (max (N k) (M k)))).time (X (some (max (N k) (M k)))).point.val -
      L.nash (X none).time (X none).point (τ / (scale k : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hB] with k hk
    rw [← dist_eq_norm]
    exact (hM k _ (le_max_right _ _) hk).2.le
  -- The scaling identity on the rows.
  have hC : ∀ᶠ k in atTop, pointedNashEntropy
        (rescaledMetricFamily (L.g (max (N k) (M k))) ((scale k : ℝ) ^ 2)
          (box211_scale_sq_pos scale k) ((X (some (max (N k) (M k)))).time : ℝ))
        (rescaledKernel n (L.K (max (N k) (M k))) ((scale k : ℝ) ^ 2)
          ((X (some (max (N k) (M k)))).time : ℝ))
        (-τ) 0 (X (some (max (N k) (M k)))).point.val =
      pointedNashEntropy (L.g (max (N k) (M k))) (L.K (max (N k) (M k)))
        (((X (some (max (N k) (M k)))).time : ℝ) - τ / (scale k : ℝ) ^ 2)
        (X (some (max (N k) (M k)))).time (X (some (max (N k) (M k)))).point.val := by
    filter_upwards [hB] with k hk
    set j := max (N k) (M k)
    set t₀ : ℝ := ((X (some j)).time : ℝ)
    have hmem := (hM k j (le_max_right _ _) hk).1
    have ht : t₀ ∈ limitTimes (L.toSmoothSeq.T j) := (L.pairs (some j)).subset (X (some j)).time.2
    have hst : t₀ - τ / (scale k : ℝ) ^ 2 < t₀ := sub_lt_self _ (hσpos k)
    have hIcc := (limitTimes_ordConnected _).out hmem ht
    have hK := L.toSmoothSeq.isKernel j _ _ hst hIcc
    have h := pointedNashEntropy_rescaled hK le_rfl hst le_rfl (box211_scale_sq_pos scale k) t₀
      (X (some j)).point.val
    have h1 : (scale k : ℝ) ^ 2 * (t₀ - τ / (scale k : ℝ) ^ 2 - t₀) = -τ := by
      rw [sub_sub_cancel_left, mul_neg, mul_div_assoc',
        mul_div_cancel_left₀ _ (box211_scale_sq_pos scale k).ne']
    rw [h1, sub_self, mul_zero, finrank_euclideanSpace_fin] at h
    exact h
  have hF := hA.sub hE
  rw [sub_zero] at hF
  refine hF.congr' ?_
  filter_upwards [hC] with k hk
  rw [hk]
  ring

/-- **Bamler III, Theorem 2.11**, with the tangent-flow child replaced by the diagonal child. -/
theorem bamStruct_thm_2_11_of_tangent_diagonal (hlim : Box210IntrinsicConvergenceStatement)
    (hnull : Box210NullEveryStatement) (htr : ∀ (n : ℕ) [NeZero n], RFLimitNashTransferStatement n)
    (hdiag : Box211TangentDiagonalNashStatement) : BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_four_children hlim hnull htr
    (box211TangentNash_of_children hlim hnull hdiag)

end RicciFlow.Bamler.Structure
