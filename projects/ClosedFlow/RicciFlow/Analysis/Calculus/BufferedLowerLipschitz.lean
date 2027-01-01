/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Buffered lower Lipschitz bound for maps with bi-Lipschitz derivative

Let `f : E → E` be `C¹` near the closed ball `closedBall c R` of a finite-dimensional real
normed space, with `‖w‖ ≤ L ‖Df(z) w‖ ≤ L² ‖w‖` on that ball. If `r + 2 L² r < R` (for
instance `3 L² r < R`), then `‖a - b‖ ≤ L ‖f a - f b‖` for `a, b ∈ closedBall c r`.

No injectivity of `f` is assumed. The proof is a discrete homotopy-lifting argument.

* Uniform continuity of `Df` on the compact ball gives a scale `δ` on which `f` is
  quantitatively injective (`κ ‖x - y‖ ≤ ‖f x - f y‖`, `κ < 1 / L`) and locally onto.
* The segment from `f a` to a target `w` is subdivided into `N` steps and lifted step by
  step from `a`; lifts of uniformly close subdivided segments stay close.
* Moving the target along `f (a + (j / M) • (b - a))`, the endpoint of the lift is
  identified with `a + (j / M) • (b - a)` by induction on `j`, so the lift for `f b`
  ends at `b` and has length at most `‖f b - f a‖ / κ`.
* Letting `κ ↑ 1 / L` gives the bound.
-/

set_option autoImplicit false
noncomputable section
open Set Metric

namespace RicciFlow.BufferedLowerLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform closeness of the derivative gives linear approximation on small convex pieces. -/
theorem approx_of_uc {f : E → E} {K : Set E} (hK : Convex ℝ K)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z) {δ ε : ℝ}
    (huc : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (fderiv ℝ f x) (fderiv ℝ f y) < ε)
    {z : E} (hz : z ∈ K) {x y : E} (hx : x ∈ K ∩ ball z δ) (hy : y ∈ K ∩ ball z δ) :
    ‖f x - f y - fderiv ℝ f z (x - y)‖ ≤ ε * ‖x - y‖ :=
  (hK.inter (convex_ball z δ)).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ f z) (C := ε) (fun w hw => hdiff w hw.1)
    (fun w hw => by
      have := huc w hw.1 z hz (mem_ball.1 hw.2)
      rw [dist_eq_norm] at this
      exact this.le) hy hx

/-- Quantitative local injectivity at the uniform scale `δ`. -/
theorem lower_of_uc {f : E → E} {K : Set E} (hK : Convex ℝ K)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z) {δ ε L : ℝ}
    (huc : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (fderiv ℝ f x) (fderiv ℝ f y) < ε)
    (hLpos : 0 < L) (hL : ∀ z ∈ K, ∀ w, ‖w‖ ≤ L * ‖fderiv ℝ f z w‖)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : dist x y < δ) :
    (1 / L - ε) * ‖x - y‖ ≤ ‖f x - f y‖ := by
  have h1 := approx_of_uc hK hdiff huc hx ⟨hx, mem_ball_self (dist_nonneg.trans_lt hxy)⟩
    ⟨hy, by rw [mem_ball, dist_comm]; exact hxy⟩
  have h2 := hL x hx (x - y)
  have h3 : ‖fderiv ℝ f x (x - y)‖ - ‖f x - f y‖ ≤ ‖f x - f y - fderiv ℝ f x (x - y)‖ :=
    (norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
  have h4 : ‖x - y‖ / L ≤ ‖fderiv ℝ f x (x - y)‖ := by
    rw [div_le_iff₀ hLpos]
    linarith
  have h5 : (1 / L - ε) * ‖x - y‖ = ‖x - y‖ / L - ε * ‖x - y‖ := by ring
  linarith

/-- A discrete lift through `f`, starting at `a`, of the `N`-step subdivision of the segment
from `f a` to `w`: it stays in `closedBall c R` and its steps are at most `‖w - f a‖ / (N κ)`. -/
def IsSegLift (f : E → E) (c a w : E) (R κ : ℝ) (N : ℕ) (x : ℕ → E) : Prop :=
  x 0 = a ∧ ∀ i ≤ N, f (x i) = f a + ((i : ℝ) / N) • (w - f a) ∧ x i ∈ closedBall c R ∧
    ‖x i - a‖ ≤ i * (‖w - f a‖ / (N * κ)) ∧
    (i < N → ‖x (i + 1) - x i‖ ≤ ‖w - f a‖ / (N * κ))

/-- Existence of discrete lifts of subdivided segments, from local surjectivity and local
injectivity at a uniform scale. -/
theorem exists_segLift {f : E → E} {c a w : E} {R κ ρ δ : ℝ} {N : ℕ} (hκ : 0 < κ) (hN : 0 < N)
    (hLS : ∀ z, ‖z - c‖ ≤ R - ρ → ∀ y, ‖y - f z‖ ≤ κ * ρ → ∃ x, ‖x - z‖ ≤ ρ ∧ f x = y)
    (hLIP : ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R, ‖x - y‖ < δ →
      κ * ‖x - y‖ ≤ ‖f x - f y‖)
    (hρ : 0 ≤ ρ) (hρδ : ρ < δ) (ha : ‖a - c‖ + ‖w - f a‖ / κ ≤ R - ρ)
    (hstep : ‖w - f a‖ / N ≤ κ * ρ) :
    ∃ x, IsSegLift f c a w R κ N x := by
  set σ := ‖w - f a‖ / (N * κ) with hσ
  set y : ℕ → E := fun i => f a + ((i : ℝ) / N) • (w - f a) with hy
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNσ : (N : ℝ) * σ = ‖w - f a‖ / κ := by
    rw [hσ]
    field_simp
  have hσ0 : 0 ≤ σ := by positivity
  have hdy : ∀ k : ℕ, y (k + 1) - y k = (1 / (N : ℝ)) • (w - f a) := by
    intro k
    simp only [hy]
    push_cast
    module
  have claim : ∀ k ≤ N, ∃ x : ℕ → E, x 0 = a ∧ ∀ i ≤ k, f (x i) = y i ∧
      ‖x i - a‖ ≤ i * σ ∧ (i < k → ‖x (i + 1) - x i‖ ≤ σ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => a, rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simp [hy]
    | succ k ih =>
      intro hk
      obtain ⟨x, hx0, hx⟩ := ih (by omega)
      obtain ⟨hfx, hxa, -⟩ := hx k le_rfl
      have hzc : ‖x k - c‖ ≤ R - ρ := by
        have h1 : ‖x k - c‖ ≤ ‖x k - a‖ + ‖a - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h2 : (k : ℝ) * σ ≤ N * σ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ N)) hσ0
        linarith
      have hyz : ‖y (k + 1) - f (x k)‖ = ‖w - f a‖ / N := by
        rw [hfx, hdy, norm_smul, Real.norm_of_nonneg (by positivity)]
        ring
      obtain ⟨p, hpz, hfp⟩ := hLS (x k) hzc (y (k + 1)) (by rw [hyz]; exact hstep)
      have hpσ : ‖p - x k‖ ≤ σ := by
        have hpK : p ∈ closedBall c R := by
          rw [mem_closedBall, dist_eq_norm]
          have := norm_sub_le_norm_sub_add_norm_sub p (x k) c
          linarith
        have hzK : x k ∈ closedBall c R := by
          rw [mem_closedBall, dist_eq_norm]
          linarith
        have := hLIP p hpK (x k) hzK (by linarith)
        rw [hfp, hyz] at this
        rw [hσ, le_div_iff₀ (by positivity)]
        calc ‖p - x k‖ * (N * κ) = (κ * ‖p - x k‖) * N := by ring
          _ ≤ ‖w - f a‖ / N * N := by gcongr
          _ = ‖w - f a‖ := by field_simp
      refine ⟨fun i => if i ≤ k then x i else p, by simp [hx0], fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · have hik' : i ≤ k := by omega
        obtain ⟨h1, h2, h3⟩ := hx i hik'
        refine ⟨by simp [hik', h1], by simp [hik', h2], fun _ => ?_⟩
        rcases Nat.lt_or_ge i k with hik2 | hik2
        · have : i + 1 ≤ k := hik2
          simpa [hik', this] using h3 hik2
        · obtain rfl : i = k := by omega
          simpa using hpσ
      · obtain rfl : i = k + 1 := by omega
        refine ⟨by simp [hfp], ?_, fun h => absurd h (lt_irrefl _)⟩
        simp only [show ¬ k + 1 ≤ k by omega, ite_false]
        calc ‖p - a‖ ≤ ‖p - x k‖ + ‖x k - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ σ + k * σ := add_le_add hpσ hxa
          _ = ((k + 1 : ℕ) : ℝ) * σ := by push_cast; ring
  obtain ⟨x, hx0, hx⟩ := claim N le_rfl
  refine ⟨x, hx0, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hx i hi
  refine ⟨h1, ?_, h2, h3⟩
  rw [mem_closedBall, dist_eq_norm]
  have h4 : ‖x i - c‖ ≤ ‖x i - a‖ + ‖a - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h5 : (i : ℝ) * σ ≤ N * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hσ0
  linarith

/-- Discrete lifts of uniformly close subdivided segments stay close. -/
theorem segLift_close {f : E → E} {c a w w' : E} {R κ δ : ℝ} {N : ℕ} {x x' : ℕ → E}
    (hκ : 0 < κ)
    (hLIP : ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R, ‖x - y‖ < δ →
      κ * ‖x - y‖ ≤ ‖f x - f y‖)
    (hx : IsSegLift f c a w R κ N x) (hx' : IsSegLift f c a w' R κ N x')
    (hsmall : ‖w - f a‖ / (N * κ) + ‖w' - f a‖ / (N * κ) + ‖w - w'‖ / κ < δ) :
    ∀ i ≤ N, ‖x i - x' i‖ ≤ ‖w - w'‖ / κ := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [hx.1, hx'.1, sub_self, norm_zero]
    positivity
  | succ i ih =>
    intro hi
    have hIH := ih (by omega)
    obtain ⟨hf1, hK1, -, -⟩ := hx.2 (i + 1) hi
    obtain ⟨hf1', hK1', -, -⟩ := hx'.2 (i + 1) hi
    have hs := (hx.2 i (by omega)).2.2.2 (by omega)
    have hs' := (hx'.2 i (by omega)).2.2.2 (by omega)
    have hlt : ‖x (i + 1) - x' (i + 1)‖ < δ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (x (i + 1)) (x i) (x' (i + 1))
      have h2 := norm_sub_le_norm_sub_add_norm_sub (x i) (x' i) (x' (i + 1))
      rw [norm_sub_rev (x' i)] at h2
      linarith
    have h := hLIP _ hK1 _ hK1' hlt
    have hdiff : f (x (i + 1)) - f (x' (i + 1)) = (((i + 1 : ℕ) : ℝ) / N) • (w - w') := by
      rw [hf1, hf1']
      module
    have hcoef : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hN]
      · rw [div_le_one (by exact_mod_cast hN)]
        exact_mod_cast hi
    have hnorm : ‖f (x (i + 1)) - f (x' (i + 1))‖ ≤ ‖w - w'‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((i + 1 : ℕ) : ℝ) / N * ‖w - w'‖ ≤ 1 * ‖w - w'‖ := by gcongr
        _ = ‖w - w'‖ := one_mul _
    rw [le_div_iff₀ hκ]
    linarith


/-- The discrete homotopy: moving the target of the lifted segment along the image of the
domain segment from `a` to `b`, the endpoint of the lift is always the moving point. Hence the
lift for `f b` ends at `b`, which bounds `‖b - a‖` by its length. -/
theorem lower_of_local {f : E → E} {c a b : E} {r R L κ δ ρ : ℝ}
    (hκ : 0 < κ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hρ : 0 < ρ) (hρδ : ρ ≤ δ / 4)
    (hRρ : r + 2 * L * r / κ ≤ R - ρ)
    (hLS : ∀ z, ‖z - c‖ ≤ R - ρ → ∀ y, ‖y - f z‖ ≤ κ * ρ → ∃ x, ‖x - z‖ ≤ ρ ∧ f x = y)
    (hLIP : ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R, ‖x - y‖ < δ →
      κ * ‖x - y‖ ≤ ‖f x - f y‖)
    (hLip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (ha : a ∈ closedBall c r) (hb : b ∈ closedBall c r) :
    κ * ‖b - a‖ ≤ ‖f b - f a‖ := by
  have hδ : 0 < δ := by linarith
  have hrR : closedBall c r ⊆ closedBall c R := by
    apply closedBall_subset_closedBall
    have : 0 ≤ 2 * L * r / κ := by positivity
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L * r / (κ * ρ))
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hN' : 2 * L * r < N * (κ * ρ) := (div_lt_iff₀ (by positivity)).1 hN
  set D0 := 2 * L * r / κ + 2 * r with hD0
  obtain ⟨M, hM⟩ := exists_nat_gt (D0 * 4 / δ)
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hM0 : 0 < M := by exact_mod_cast hMpos
  have hDM : D0 / M < δ / 4 := by
    rw [div_lt_iff₀ hMpos]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  -- image bounds
  have hfa : ∀ p ∈ closedBall c r, ‖f p - f a‖ ≤ 2 * L * r := by
    intro p hp
    have h1 := hLip p hp a ha
    have h2 : ‖p - a‖ ≤ 2 * r := by
      have := norm_sub_le_norm_sub_add_norm_sub p c a
      rw [mem_closedBall, dist_eq_norm] at hp ha
      rw [norm_sub_rev c a] at this
      linarith
    nlinarith
  have hσ : ∀ p ∈ closedBall c r, ‖f p - f a‖ / (N * κ) ≤ δ / 4 := by
    intro p hp
    rw [div_le_iff₀ (by positivity)]
    have : (N : ℝ) * (κ * ρ) ≤ δ / 4 * (N * κ) := by
      rw [show δ / 4 * (N * κ) = (N : ℝ) * (κ * (δ / 4)) by ring]
      gcongr
    linarith [hfa p hp]
  have hlift : ∀ p ∈ closedBall c r, ∃ x, IsSegLift f c a (f p) R κ N x := by
    intro p hp
    refine exists_segLift hκ hN0 hLS hLIP hρ.le (by linarith) ?_ ?_
    · have h1 : ‖a - c‖ ≤ r := by rw [← dist_eq_norm]; exact ha
      have h2 : ‖f p - f a‖ / κ ≤ 2 * L * r / κ := by gcongr; exact hfa p hp
      linarith
    · rw [div_le_iff₀ hNpos]
      nlinarith [hfa p hp]
  set bj : ℕ → E := fun j => a + ((j : ℝ) / M) • (b - a) with hbj
  have hbjmem : ∀ j ≤ M, bj j ∈ closedBall c r := by
    intro j hj
    refine (convex_closedBall c r).add_smul_sub_mem ha hb ⟨by positivity, ?_⟩
    rw [div_le_one hMpos]
    exact_mod_cast hj
  have hbjstep : ∀ j : ℕ, ‖bj (j + 1) - bj j‖ = ‖b - a‖ / M := by
    intro j
    have : bj (j + 1) - bj j = (1 / (M : ℝ)) • (b - a) := by
      simp only [hbj]
      push_cast
      module
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hba : ‖b - a‖ ≤ 2 * r := by
    have := norm_sub_le_norm_sub_add_norm_sub b c a
    rw [mem_closedBall, dist_eq_norm] at hb ha
    rw [norm_sub_rev c a] at this
    linarith
  have hstepbd : ∀ j : ℕ, j + 1 ≤ M →
      ‖f (bj j) - f (bj (j + 1))‖ / κ + ‖b - a‖ / M ≤ D0 / M := by
    intro j hj
    have h := hLip _ (hbjmem j (by omega)) _ (hbjmem (j + 1) hj)
    rw [norm_sub_rev (bj j), hbjstep] at h
    have e1 : ‖f (bj j) - f (bj (j + 1))‖ / κ ≤ 2 * L * r / κ / M := by
      rw [div_le_iff₀ hκ]
      calc ‖f (bj j) - f (bj (j + 1))‖ ≤ L * (‖b - a‖ / M) := h
        _ ≤ L * (2 * r / M) := by gcongr
        _ = 2 * L * r / κ / M * κ := by field_simp
    have e2 : ‖b - a‖ / M ≤ 2 * r / M := by gcongr
    have e3 : D0 / M = 2 * L * r / κ / M + 2 * r / M := by rw [hD0, add_div]
    linarith
  have claim : ∀ j ≤ M, ∀ x, IsSegLift f c a (f (bj j)) R κ N x → x N = bj j := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      have hb0 : bj 0 = a := by simp [hbj]
      rw [hb0] at hx ⊢
      have : ∀ i ≤ N, x i = a := by
        intro i
        induction i with
        | zero => intro _; exact hx.1
        | succ i ih =>
          intro hi
          have := (hx.2 i (by omega)).2.2.2 (by omega)
          simp only [sub_self, norm_zero, zero_div] at this
          rw [← ih (by omega)]
          exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      exact this N le_rfl
    | succ j ih =>
      intro hj x' hx'
      obtain ⟨x, hx⟩ := hlift _ (hbjmem j (by omega))
      have hxN := ih (by omega) x hx
      have hclose := segLift_close hκ hLIP hx hx' (by
        have h1 := hσ _ (hbjmem j (by omega))
        have h2 := hσ _ (hbjmem (j + 1) hj)
        have h3 := hstepbd j hj
        have h4 : 0 ≤ ‖b - a‖ / M := by positivity
        linarith) N le_rfl
      rw [hxN] at hclose
      have hlt : ‖x' N - bj (j + 1)‖ < δ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub (x' N) (bj j) (bj (j + 1))
        rw [norm_sub_rev (x' N) (bj j), norm_sub_rev (bj j) (bj (j + 1)), hbjstep] at h1
        have h3 := hstepbd j hj
        linarith
      obtain ⟨hfN, hKN, -, -⟩ := hx'.2 N le_rfl
      have hfN' : f (x' N) = f (bj (j + 1)) := by
        rw [hfN, div_self hNpos.ne', one_smul]
        abel
      have := hLIP _ hKN _ (hrR (hbjmem (j + 1) hj)) hlt
      rw [hfN', sub_self, norm_zero] at this
      have h0 : ‖x' N - bj (j + 1)‖ ≤ 0 := by
        by_contra hcon
        push Not at hcon
        have := mul_pos hκ hcon
        linarith
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  obtain ⟨x, hx⟩ := hlift b hb
  have hbM : bj M = b := by
    simp only [hbj, div_self hMpos.ne', one_smul]
    abel
  have hxN : x N = b := by
    have := claim M le_rfl x (by rw [hbM]; exact hx)
    rwa [hbM] at this
  obtain ⟨-, -, hlen, -⟩ := hx.2 N le_rfl
  rw [hxN] at hlen
  have : (N : ℝ) * (‖f b - f a‖ / (N * κ)) = ‖f b - f a‖ / κ := by
    field_simp
  rw [this, le_div_iff₀ hκ] at hlen
  linarith

variable [FiniteDimensional ℝ E]

/-- Quantitative local surjectivity at the uniform scale `δ`. -/
theorem surj_of_uc {f : E → E} {K : Set E} (hK : Convex ℝ K)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z) {δ ε L : ℝ}
    (huc : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (fderiv ℝ f x) (fderiv ℝ f y) < ε)
    (hε : 0 ≤ ε) (hLpos : 0 < L) (hL : ∀ z ∈ K, ∀ w, ‖w‖ ≤ L * ‖fderiv ℝ f z w‖)
    {z : E} (hz : z ∈ K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : closedBall z ρ ⊆ K ∩ ball z δ)
    {y : E} (hy : ‖y - f z‖ ≤ (1 / L - ε) * ρ) : ∃ x ∈ closedBall z ρ, f x = y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set A := fderiv ℝ f z with hA
  have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
    intro u v huv
    have := hL z hz (u - v)
    have huv' : A u = A v := huv
    rw [map_sub, huv', sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.1 hinj
  let g : A.NonlinearRightInverse :=
    { toFun := Function.surjInv hsurj
      nnnorm := L.toNNReal
      bound' := fun y => by
        rw [Real.coe_toNNReal _ hLpos.le]
        have := hL z hz (Function.surjInv hsurj y)
        rwa [Function.surjInv_eq hsurj] at this
      right_inv' := Function.surjInv_eq hsurj }
  have happrox : ApproximatesLinearOn f A (K ∩ ball z δ) ε.toNNReal := fun x hx y hy => by
    rw [Real.coe_toNNReal _ hε]
    exact approx_of_uc hK hdiff huc hz hx hy
  have := happrox.surjOn_closedBall_of_nonlinearRightInverse g hρ0 hρ
  have hcoef : ((g.nnnorm : ℝ)⁻¹ - (ε.toNNReal : ℝ)) * ρ = (1 / L - ε) * ρ := by
    simp [g, Real.coe_toNNReal _ hLpos.le, Real.coe_toNNReal _ hε]
  exact this (by rw [mem_closedBall, dist_eq_norm, hcoef]; exact hy)

/-- The bound `κ ‖b - a‖ ≤ ‖f b - f a‖` for each admissible `κ < 1 / L`. -/
theorem lower_of_kappa {f : E → E} {U : Set E} {c : E} {r R L κ : ℝ}
    (hU : IsOpen U) (hRU : closedBall c R ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hLpos : 0 < L)
    (hr : 0 ≤ r) (hκ : 0 < κ) (hκL : κ < 1 / L) (hRκ : r + 2 * L * r / κ < R)
    (hDf : ∀ z ∈ closedBall c R, ∀ w : E,
      ‖w‖ ≤ L * ‖fderiv ℝ f z w‖ ∧ ‖fderiv ℝ f z w‖ ≤ L * ‖w‖)
    {a b : E} (ha : a ∈ closedBall c r) (hb : b ∈ closedBall c r) :
    κ * ‖b - a‖ ≤ ‖f b - f a‖ := by
  set K := closedBall c R with hK
  have hKc : Convex ℝ K := convex_closedBall c R
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z := fun z hz =>
    (hf.differentiableOn one_ne_zero z (hRU hz)).differentiableAt (hU.mem_nhds (hRU hz))
  have hcont : ContinuousOn (fderiv ℝ f) K :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hRU
  have huc := (isCompact_closedBall c R).uniformContinuousOn_of_continuous hcont
  set ε := 1 / L - κ with hεdef
  have hε : 0 < ε := by linarith
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  have hκε : 1 / L - ε = κ := by ring
  have hL1 : ∀ z ∈ K, ∀ w, ‖w‖ ≤ L * ‖fderiv ℝ f z w‖ := fun z hz w => (hDf z hz w).1
  have hLIP : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ < δ → κ * ‖x - y‖ ≤ ‖f x - f y‖ := by
    intro x hx y hy hxy
    have := lower_of_uc hKc hdiff hδuc hLpos hL1 hx hy (by rwa [dist_eq_norm])
    rwa [hκε] at this
  have hrR : r ≤ R := by
    have : 0 ≤ 2 * L * r / κ := by positivity
    linarith
  set ρ := min (δ / 4) (R - (r + 2 * L * r / κ)) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by linarith)
  have hρδ : ρ ≤ δ / 4 := min_le_left _ _
  have hRρ : r + 2 * L * r / κ ≤ R - ρ := by
    have := min_le_right (δ / 4) (R - (r + 2 * L * r / κ))
    linarith
  have hLS : ∀ z, ‖z - c‖ ≤ R - ρ → ∀ y, ‖y - f z‖ ≤ κ * ρ → ∃ x, ‖x - z‖ ≤ ρ ∧ f x = y := by
    intro z hz y hy
    have hzK : z ∈ K := by
      rw [hK, mem_closedBall, dist_eq_norm]
      linarith
    have hsub : closedBall z ρ ⊆ K ∩ ball z δ := by
      intro p hp
      rw [mem_closedBall, dist_eq_norm] at hp
      refine ⟨?_, ?_⟩
      · rw [hK, mem_closedBall, dist_eq_norm]
        have := norm_sub_le_norm_sub_add_norm_sub p z c
        linarith
      · rw [mem_ball, dist_eq_norm]
        linarith
    obtain ⟨x, hx, hfx⟩ := surj_of_uc hKc hdiff hδuc hε.le hLpos hL1 hzK hρ.le hsub
      (by rw [hκε]; exact hy)
    exact ⟨x, by rwa [mem_closedBall, dist_eq_norm] at hx, hfx⟩
  have hLip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have hsub : closedBall c r ⊆ K := closedBall_subset_closedBall hrR
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdiff z (hsub hz))
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ hLpos.le
        (fun w => (hDf z (hsub hz) w).2)) hy hx
  exact lower_of_local hκ hr hLpos.le hρ hρδ hRρ hLS hLIP hLip ha hb

/-- **Buffered lower Lipschitz bound.** Let `f` be `C¹` on an open set containing
`closedBall c R` in a finite-dimensional real normed space, with `‖w‖ ≤ L ‖Df(z) w‖` and
`‖Df(z) w‖ ≤ L ‖w‖` on that ball. If `r + 2 L² r < R`, then `‖a - b‖ ≤ L ‖f a - f b‖` for
all `a, b ∈ closedBall c r`. No injectivity of `f` is assumed. -/
theorem norm_sub_le_mul_norm_map_sub {f : E → E} {U : Set E} {c : E} {r R L : ℝ}
    (hU : IsOpen U) (hRU : closedBall c R ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hLpos : 0 < L)
    (hr : 0 ≤ r) (hR : r + 2 * L ^ 2 * r < R)
    (hDf : ∀ z ∈ closedBall c R, ∀ w : E,
      ‖w‖ ≤ L * ‖fderiv ℝ f z w‖ ∧ ‖fderiv ℝ f z w‖ ≤ L * ‖w‖)
    {a b : E} (ha : a ∈ closedBall c r) (hb : b ∈ closedBall c r) :
    ‖a - b‖ ≤ L * ‖f a - f b‖ := by
  suffices h : 1 / L * ‖a - b‖ ≤ ‖f a - f b‖ by
    calc ‖a - b‖ = L * (1 / L * ‖a - b‖) := by field_simp
      _ ≤ L * ‖f a - f b‖ := by gcongr
  by_contra hcon
  push Not at hcon
  have hab : 0 < ‖a - b‖ := by
    by_contra h0
    push Not at h0
    have : 1 / L * ‖a - b‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    linarith [norm_nonneg (f a - f b)]
  have hRr : 0 < R - r := by nlinarith
  set q := ‖f a - f b‖ / ‖a - b‖ with hq
  have hqL : q < 1 / L := by rw [hq, div_lt_iff₀ hab]; exact hcon
  set κ0 := 2 * L * r / (R - r) with hκ0
  have hκ0L : κ0 < 1 / L := by
    rw [hκ0, div_lt_div_iff₀ hRr hLpos]
    nlinarith
  set m := max q κ0 with hm
  have hmL : m < 1 / L := max_lt hqL hκ0L
  have hm0 : 0 ≤ m := le_max_of_le_left (by positivity)
  set κ := (m + 1 / L) / 2 with hκdef
  have hκ : 0 < κ := by
    have : 0 < 1 / L := by positivity
    linarith
  have hκL : κ < 1 / L := by linarith
  have hκq : q < κ := by linarith [le_max_left q κ0]
  have hκκ0 : κ0 < κ := by linarith [le_max_right q κ0]
  have hRκ : r + 2 * L * r / κ < R := by
    have : 2 * L * r < κ * (R - r) := (div_lt_iff₀ hRr).1 hκκ0
    have : 2 * L * r / κ < R - r := by rw [div_lt_iff₀ hκ]; linarith
    linarith
  have key := lower_of_kappa hU hRU hf hLpos hr hκ hκL hRκ hDf hb ha
  have : q * ‖a - b‖ = ‖f a - f b‖ := by rw [hq]; field_simp
  have : q * ‖a - b‖ < κ * ‖a - b‖ := mul_lt_mul_of_pos_right hκq hab
  linarith

end RicciFlow.BufferedLowerLipschitz
