/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.RicciSoliton.OuterBoundary
import RicciFlow.Geometry.Metric.RicciSoliton.CountingFields

/-! # From scalar boundary moments to uniform transfer

Actual and model outputs are compared in the same fixed normed space, for
example continuous sections on the unit sphere in the transported frame.
No compactness of the outer data or uniform bound over frequencies is used.
-/

noncomputable section

open Filter Topology Set
open RicciFlow.Geometry.OuterBoundary RicciFlow.Geometry.CountingFields

namespace RicciFlow.Geometry.SphereTransfer

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {ι : Type*}

-- BEGIN READER compact_modes
theorem compact_modes {K : Set S} (compact : IsCompact K)
    (e : ι → S →L[ℝ] ℝ) (sep : ∀ v, (∀ i, e i v = 0) → v = 0)
    {u : ℕ → S} (inside : ∀ n, u n ∈ K)
    (moments : ∀ i, Tendsto (fun n => e i (u n)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra bad
  simp only [eventually_atTop, not_exists, not_forall, not_lt] at bad
  choose n hn far using bad
  have large : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨a, _, φ, hφ, ha⟩ := compact.tendsto_subseq (fun k => inside (n k))
  have zero : a = 0 := by
    apply sep
    intro i
    exact tendsto_nhds_unique (((e i).continuous.tendsto a).comp ha)
      ((moments i).comp (large.comp hφ.tendsto_atTop))
  subst a
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp ha ε hε).exists
  exact (far (φ k)).not_gt hk
-- END READER compact_modes

variable {τ : ℝ} {r : ℕ → ℝ} {X : Type*}

/-- The uniformity required of the outer calculation. Constants and error
sequences depend on the chosen test mode. The three scalar functions may
also depend on the solution and the level. -/
def Tests (r : ℕ → ℝ) (τ : ℝ) (A : ℕ → Set X) (inner model : ℕ → X → S)
    (e : ι → S →L[ℝ] ℝ) (β : ι → ℝ) : Prop :=
  ∀ i, ∃ M : ℝ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ n x, x ∈ A n → ∃ z p B : ℝ → ℝ, Moment (r n) τ (β i) M (err n) z p B ∧
      z τ = e i (inner n x) ∧ τ ^ β i * z 1 = e i (model n x)

-- BEGIN READER uniform_transfer
theorem uniform_transfer (hτ : 0 < τ) (h1 : τ < 1)
    (hr : ∀ n, 0 < r n) (large : Tendsto r atTop atTop)
    {A : ℕ → Set X} {inner model : ℕ → X → S} {e : ι → S →L[ℝ] ℝ} {β : ι → ℝ}
    (sep : ∀ v, (∀ i, e i v = 0) → v = 0)
    (tests : Tests r τ A inner model e β)
    {K L : Set S} (hK : IsCompact K) (hL : IsCompact L)
    (inside : ∀ n x, x ∈ A n → inner n x ∈ K ∧ model n x ∈ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ A n, ‖inner n x - model n x‖ < ε := by
  by_contra bad
  simp only [eventually_atTop, not_exists, not_forall, not_lt] at bad
  choose n hn x hx far using bad
  have grow : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let d (k : ℕ) := inner (n k) (x k) - model (n k) (x k)
  have image := (hK.prod hL).image (continuous_fst.sub continuous_snd)
  have hd (k) : d k ∈ (fun y : S × S => y.1 - y.2) '' (K ×ˢ L) :=
    ⟨(_, _), inside _ _ (hx k), rfl⟩
  have conv : Tendsto d atTop (𝓝 0) := by
    apply compact_modes image e sep hd
    intro i
    obtain ⟨M, err, small, test⟩ := tests i
    choose z p B hm left right using fun k => test (n k) (x k) (hx k)
    apply (boundary_transfer hτ h1 (fun k => hr (n k)) (large.comp grow)
      (small.comp grow) (Z := z) (P := p) (A := B) hm).congr
    intro k
    simp only [d, map_sub, left, right]
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp conv ε hε).exists
  rw [dist_zero_right] at hk
  exact (far k).not_gt hk
-- END READER uniform_transfer

variable {C α d : ℝ}

omit [NormedSpace ℝ S] in
-- BEGIN READER comparison_step
theorem comparison_step {p l m w : ℝ} {u v : S} (hC : 1 ≤ C)
    (hd : 0 < d) (hdC : 4 * C * d = 1) (hw : 0 ≤ w) (hl : 0 ≤ l)
    (low : α * m ≤ p) (high : ‖v‖ ≤ C * p + C / 2 * d ^ 2 * α)
    (chart : |l - p| ≤ α / (4 * C))
    (loss : ‖u - v‖ + C * |l - p| ≤ C / 2 * d ^ 2 * α) :
    Step C (w * ‖u‖) (w * l) (w * (d * α) * 1) (w * (d * α) * m) := by
  apply normalize_step hC hd hdC hw hl
  · rw [mul_one]
    linarith [(abs_le.mp chart).1]
  · rw [mul_one]
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (l - p)) (show 0 ≤ C by linarith)
    linarith [norm_le_norm_sub_add u v]
-- END READER comparison_step

-- BEGIN READER eventual_steps
theorem eventual_steps (hτ : 0 < τ) (h1 : τ < 1)
    (hr : ∀ n, 0 < r n) (large : Tendsto r atTop atTop)
    {A : ℕ → Set X} {inner model : ℕ → X → S} {e : ι → S →L[ℝ] ℝ} {β : ι → ℝ}
    (sep : ∀ v, (∀ i, e i v = 0) → v = 0)
    (tests : Tests r τ A inner model e β)
    {K L : Set S} (hK : IsCompact K) (hL : IsCompact L)
    (inside : ∀ n x, x ∈ A n → inner n x ∈ K ∧ model n x ∈ L)
    (hC : 1 ≤ C) (hd : 0 < d) (hdC : 4 * C * d = 1) (ha : 0 < α)
    (l m p : ℕ → X → ℝ)
    (hl : ∀ n x, x ∈ A n → 0 ≤ l n x)
    (low : ∀ n x, x ∈ A n → α * m n x ≤ p n x)
    (high : ∀ n x, x ∈ A n → ‖model n x‖ ≤ C * p n x + C / 2 * d ^ 2 * α)
    (chart : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ A n, |l n x - p n x| < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ A n, ∀ w : ℝ, 0 ≤ w →
      Step C (w * ‖inner n x‖) (w * l n x) (w * (d * α) * 1) (w * (d * α) * m n x) := by
  have cp : 0 < C := by linarith
  filter_upwards [uniform_transfer hτ h1 hr large sep tests hK hL inside
    (show 0 < C / 4 * d ^ 2 * α by positivity),
    chart (α / (4 * C)) (by positivity), chart (d ^ 2 * α / 4) (by positivity)] with n hu he hf
  intro x hx w hw
  apply comparison_step hC hd hdC hw (hl n x hx) (low n x hx) (high n x hx) (he x hx).le
  linarith [hu x hx, mul_lt_mul_of_pos_left (hf x hx) cp]
-- END READER eventual_steps

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

-- BEGIN READER unit_suffices
theorem unit_suffices {T : S →L[ℝ] S} {P Q : S →L[ℝ] G} {s : ℝ} (hs : 0 < s)
    (test : ∀ x : S, ‖x‖ = 1 → ∀ w : ℝ, 0 ≤ w →
      Step C (w * ‖s • T x‖) (w * ‖P (s • T x)‖) (w * s * 1) (w * s * ‖Q x‖)) :
    ∀ x : S, Step C ‖T x‖ ‖P (T x)‖ ‖x‖ ‖Q x‖ := by
  intro x
  by_cases hx : x = 0
  · subst x
    constructor <;> simp
  have xp := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ xp.ne']
  let w := ‖x‖ / s
  have hw : 0 ≤ w := by unfold w; positivity
  have ws : w * s = ‖x‖ := div_mul_cancel₀ _ hs.ne'
  have wy : (w * s) • y = x := by rw [ws, smul_inv_smul₀ xp.ne']
  have recov : w • s • T y = T x := by rw [smul_smul, ← map_smul, wy]
  have step := test y hy w hw
  rw [← Real.norm_of_nonneg hw, ← norm_smul, ← norm_smul, ← map_smul P w, recov,
    Real.norm_of_nonneg hw, mul_one, ← Real.norm_of_nonneg (show 0 ≤ w * s by positivity),
    ← norm_smul, ← map_smul Q, wy, Real.norm_of_nonneg (show 0 ≤ w * s by positivity), ws] at step
  exact step
-- END READER unit_suffices

-- BEGIN READER tail_estimates
theorem tail_estimates (hτ : 0 < τ) (h1 : τ < 1)
    (hr : ∀ n, 0 < r n) (large : Tendsto r atTop atTop)
    (hC : 1 ≤ C) (hd : 0 < d) (hdC : 4 * C * d = 1) (ha : 0 < α)
    (T : ℕ → S →L[ℝ] S) (P : ℕ → S →L[ℝ] G)
    (model : S → S) (p : S → ℝ) {e : ι → S →L[ℝ] ℝ} {β : ι → ℝ}
    (sep : ∀ v, (∀ i, e i v = 0) → v = 0)
    (tests : Tests r τ (fun _ => {x | ‖x‖ = 1})
      (fun n x => (d * α) • T n x) (fun _ => model) e β)
    {K L : Set S} (hK : IsCompact K) (hL : IsCompact L)
    (inside : ∀ n x, ‖x‖ = 1 → (d * α) • T n x ∈ K ∧ model x ∈ L)
    (low : ∀ n x, ‖x‖ = 1 → α * ‖P (n + 1) x‖ ≤ p x)
    (high : ∀ x, ‖x‖ = 1 → ‖model x‖ ≤ C * p x + C / 2 * d ^ 2 * α)
    (chart : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : S, ‖x‖ = 1 →
      |‖P n ((d * α) • T n x)‖ - p x| < ε) :
    ∃ N, Estimates C (fun i => T (N + i)) (fun i => P (N + i)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual_steps hτ h1 hr large sep tests hK hL
    inside hC hd hdC ha (fun n x => ‖P n ((d * α) • T n x)‖)
    (fun n x => ‖P (n + 1) x‖) (fun _ => p) (fun _ _ _ => norm_nonneg _) low
    (fun _ x => high x) chart)
  refine ⟨N, fun i => ?_⟩
  dsimp only
  rw [← Nat.add_assoc]
  exact unit_suffices (mul_pos hd ha) (hN (N + i) (Nat.le_add_right N i))
-- END READER tail_estimates

end RicciFlow.Geometry.SphereTransfer
