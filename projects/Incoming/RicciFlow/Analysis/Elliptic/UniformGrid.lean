/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.PositiveGrid
import RicciFlow.Analysis.Elliptic.SmallTimeStretch
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Stability on compact subsets at a positive restart

Choose the stretch before the mesh threshold. Changing the stretch
changes the compact set where consistency has to be checked.
-/

open Set Real

namespace Complex

variable {X : Type*} [TopologicalSpace X] {F D : ℝ × X → ℝ}
  {ℓ : X → ℝ} {b M l T ε η : ℝ} {K : Set X}

private theorem remove_pole {v f g p d c σ E t a L : ℝ}
    (sign : σ = 1 ∨ σ = -1) (scale : d = σ * (c - 1)) (hd : 0 < d)
    (est : σ * (v - c * g) + d * p ≤ E + η + 2 * η * (t - a))
    (close : |g - f| < η) (norm : |g| ≤ M) (pole : |p| ≤ L)
    (cost : d * max M L ≤ η) (ha : 0 ≤ a) (ht : t ≤ b) (he : 0 < η) :
    σ * (v - f) ≤ E + (4 + 2 * b) * η := by
  have h1 := (mul_le_mul_of_nonneg_left
    ((abs_le.mp norm).2.trans (le_max_left M L)) hd.le).trans cost
  have h2 := (mul_le_mul_of_nonneg_left
    ((neg_le_abs p).trans (pole.trans (le_max_right M L))) hd.le).trans cost
  have time := mul_le_mul_of_nonneg_left (by linarith : t - a ≤ b) he.le
  have sc := congrArg (· * g) scale
  rcases sign with rfl | rfl <;> linarith [abs_lt.mp close]

private theorem signed_grid (smooth : HasRegularTimes b F D)
    (bounded : ∀ s ∈ Ioo 0 b, ∀ x, |F (s, x)| ≤ M)
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    (hk : IsCompact K) (hl : 0 < l) (ht : T < b)
    (n : ℕ) (he : 0 < η) {σ : ℝ} (sign : σ = 1 ∨ σ = -1) :
    ∃ h : ℝ, 0 < h ∧ ∀ {N : ℕ} {τ : ℕ → ℝ} {v : ℕ → X → ℝ} {E : ℝ},
      IsRegularGrid n b M F D ℓ N τ v → l ≤ τ 0 → τ N ≤ T →
      (∀ j < N, τ j < τ (j + 1) ∧ τ (j + 1) - τ j < h) →
      0 ≤ E → (∀ x, |v 0 x - F (τ 0, x)| ≤ E) →
      ∀ x ∈ K, σ * (v N x - F (τ N, x)) ≤ E + (4 + 2 * b) * η := by
  obtain ⟨L, bound⟩ := hk.exists_bound_of_continuousOn pole.continuousOn
  obtain ⟨ρ, hρ, shift⟩ := smooth.values.uniform_time_translation hk hl ht he
  obtain ⟨d, c, hd, hc, cap, sc, cost, rate, time⟩ :=
    exists_small_time_stretch σ (max M L) n (B := b) sign he
      (show 0 < min ρ (min (l / 2) ((b - T) / 2)) by
        exact lt_min hρ (lt_min (by linarith) (by linarith)))
  obtain ⟨δ, hδ, osc⟩ := smooth.speeds.uniform_time_translation
    (compact (-(3 * M) / d)) (show 0 < l / 2 by linarith)
    (show (b + T) / 2 < b by linarith) he
  refine ⟨c * δ, by positivity, ?_⟩
  intro N τ v E grid lo hi mesh e0 start
  have mono : MonotoneOn τ (Iic N) :=
    (strictMonoOn_Iic_of_lt_succ (fun j hj => (mesh j hj).1)).monotoneOn
  have le (j) (hj : j ≤ N) : τ 0 ≤ τ j := mono (Nat.zero_le _) hj (Nat.zero_le _)
  have ub (j) (hj : j ≤ N) : τ j ≤ T := (mono hj (mem_Iic.mpr le_rfl) hj).trans hi
  have pos := hl.trans_le lo
  have range (j) (hj : j ≤ N) : comparisonTime (τ 0) c (τ j) ∈ Icc (l / 2) ((b + T) / 2) := by
    have a := time (τ 0) (τ j) pos.le (le j hj) ((ub j hj).trans ht.le)
    obtain ⟨_, h₁, h₂⟩ := (lt_min_iff.mp a).imp_right lt_min_iff.mp
    constructor
    · linarith [abs_lt.mp h₁, le j hj]
    · linarith [abs_lt.mp h₂, ub j hj]
  have cmp := grid.comparison smooth bounded pole neg compact start e0 sign hd hc cap sc
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le).trans cost) rate he
    (by linarith : 0 < l / 2) (by linarith : (b + T) / 2 < b) range mesh osc
  intro x hx
  have small := (lt_min_iff.mp (time _ _ pos.le (le N le_rfl) (hi.trans ht.le))).1
  have close := shift _ ⟨lo.trans (le N le_rfl), hi⟩ x hx _ small
  have rng := range N le_rfl
  have norm := bounded (comparisonTime (τ 0) c (τ N))
    ⟨by linarith [rng.1], by linarith [rng.2]⟩ x
  exact remove_pole (p := ℓ x) (L := L) sign sc hd (cmp x) close norm
    (by simpa using bound x hx) cost
    pos.le (hi.trans ht.le) he

/-- Uniform two-sided inequality with coefficient one on the initial
discrepancy. Neither the number of steps nor their ratios are fixed. -/
theorem HasRegularTimes.grid_error (smooth : HasRegularTimes b F D)
    (bounded : ∀ s ∈ Ioo 0 b, ∀ x, |F (s, x)| ≤ M)
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    (hk : IsCompact K) (hl : 0 < l) (ht : T < b) (hb : 0 < b)
    (n : ℕ) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ {N : ℕ} {τ : ℕ → ℝ} {v : ℕ → X → ℝ} {E : ℝ},
      IsRegularGrid n b M F D ℓ N τ v → l ≤ τ 0 → τ N ≤ T →
      (∀ j < N, τ j < τ (j + 1) ∧ τ (j + 1) - τ j < h) →
      0 ≤ E → (∀ x, |v 0 x - F (τ 0, x)| ≤ E) →
      ∀ x ∈ K, |v N x - F (τ N, x)| ≤ E + ε := by
  have h : 0 < 4 + 2 * b := by positivity
  have aux (σ : ℝ) := signed_grid (σ := σ) smooth bounded pole neg compact hk hl ht n (div_pos he h)
  obtain ⟨p, hp, up⟩ := aux (σ := 1) (Or.inl rfl)
  obtain ⟨q, hq, low⟩ := aux (σ := -1) (Or.inr rfl)
  refine ⟨min p q, lt_min hp hq, ?_⟩
  intro N τ v E grid lo hi mesh e0 start x hx
  have u := up grid lo hi (fun j hj => ⟨(mesh j hj).1,
    (lt_min_iff.mp (mesh j hj).2).1⟩) e0 start x hx
  have w := low grid lo hi (fun j hj => ⟨(mesh j hj).1,
    (lt_min_iff.mp (mesh j hj).2).2⟩) e0 start x hx
  rw [mul_div_cancel₀ _ h.ne'] at u w
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Complex
