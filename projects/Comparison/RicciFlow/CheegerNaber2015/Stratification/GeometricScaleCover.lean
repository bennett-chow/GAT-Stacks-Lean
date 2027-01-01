/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.GoodScaleCover
import RicciFlow.CheegerNaber2015.Stratification.PatternCover

/-! Actual covers of the finite-scale stratum from a pointwise bound on exceptional scales. -/

noncomputable section

open Set
open scoped NNReal

universe u

namespace Metric

/-- Observation radii starting at a and shrinking by the same factor γ at each refinement. -/
def geometricRadius (a γ : ℝ≥0) (i : ℕ) : ℝ≥0 := γ ^ i * a

theorem geometricRadius_antitone (a : ℝ≥0) {γ : ℝ≥0} (hγ : γ ≤ 1) :
    Antitone (geometricRadius a γ) := fun _ _ h => mul_le_mul_of_nonneg_right
  (pow_le_pow_of_le_one (show 0 ≤ γ from zero_le) hγ h) (show 0 ≤ a from zero_le)

theorem geometricRadius_succ (a γ : ℝ≥0) (i : ℕ) :
    geometricRadius a γ (i + 1) = γ * geometricRadius a γ i := by
  rw [geometricRadius, pow_succ', mul_assoc]; rfl

/-- The original quantitative stratum has a finite cover at every geometric observation radius.
The hypothesis counts exceptional pure-cone scales pointwise. Refinement uses the same actual
manifold balls and the centers of the output lie in the finite-scale stratum. -/
theorem exists_stratum_pattern_cover_tolerance (k : ℕ) (N : ℝ → ℕ) {η : ℝ}
    {γ : ℝ≥0} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type u) [MetricSpace M] [ProperSpace M] (p : M) (a : ℝ≥0),
      0 < a → 4 ^ k * a ≤ 1 →
      (∀ x ∈ closedBall p 1, ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ s > 0,
        HasBallNet x (3 * t) (s * t) (N s)) →
      ∀ J K : ℕ, let ρ := geometricRadius a γ
      let U := quantitativeStratum k η (ρ J) M ∩ ball p 1
      let good := fun x i => HasBasedConeChart 0 ε ((2 * 4 ^ (k + 1)) * ρ i) x
      (∀ x ∈ U, (exceptionalScales good J x).card ≤ K) →
      HasCenteredBallCover U (ρ J) (((K + 1) * (J + 1) ^ K : ℕ) *
        ((N ((a : ℝ) / 2) : ℝ) * ((max 1 (N ((γ : ℝ) / 2) : ℝ)) ^ K *
          ((24 / (γ : ℝ)) ^ k) ^ J))) := by
  obtain ⟨ε, hε, H⟩ := exists_good_scale_cover_tolerance.{u} k N
    (show (0 : ℝ) < γ from hγ) (show (γ : ℝ) ≤ 1 from hγ₁) hη
  refine ⟨ε, hε, ?_⟩
  intro M mM cM p a ha hscale hnet J K ρ U good hcount
  have hr₀ : ρ 0 = a := by simp [ρ, geometricRadius]
  have hm : Antitone ρ := geometricRadius_antitone a hγ₁
  have hpos (i : ℕ) : 0 < ρ i := mul_pos (pow_pos hγ _) ha
  have hra (i : ℕ) : ρ i ≤ a := (hm (Nat.zero_le i)).trans_eq hr₀
  have ha₁ : a ≤ 1 := (le_mul_of_one_le_left (show 0 ≤ a from zero_le)
    (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 4))).trans hscale
  have hsucc (i : ℕ) : (ρ (i + 1) : ℝ) = (γ : ℝ) * ρ i := by
    change ((geometricRadius a γ (i + 1) : ℝ≥0) : ℝ) = _
    rw [geometricRadius_succ]; rfl
  apply hasCenteredBallCover_of_scale_patterns U good (fun i => (ρ i : ℝ)) J K
    (one_le_pow₀ ((one_le_div (show (0 : ℝ) < γ from hγ)).mpr (by
      linarith [show (γ : ℝ) ≤ 1 from hγ₁]))) (le_max_left _ _) (Nat.cast_nonneg _) hcount
  · intro V hV
    have hn := hnet p (mem_closedBall_self zero_le_one) 1 zero_lt_one le_rfl
      ((a : ℝ) / 2) (half_pos (show (0 : ℝ) < a from ha))
    have hh := hn.centered_cover (U := V) (fun y hy => (show dist y p < 1 from (hV hy).2).le.trans
      (by norm_num))
    apply hh.mono_radius
    rw [hr₀]; push_cast; linarith
  · intro i hi x hx hg V hV hgood
    rw [hsucc]
    apply H M x (ρ i) (hpos i) ((hra i).trans ha₁) ?_ V ?_ ?_ hg hgood
    · intro l hl s hs
      apply hnet x (ball_subset_closedBall hx.2) _ (mul_pos (by positivity) (hpos i)) ?_ s hs
      exact (mul_le_mul (pow_le_pow_right₀ (by norm_num) hl) (hra i) (by positivity)
        (by positivity)).trans hscale
    · exact fun y hy => ball_subset_closedBall (hV hy).2
    · exact quantitativeStratum_mono_radius k η (hm hi.le) hx.1
  · intro i hi x hx V hV
    have ht := hnet x (ball_subset_closedBall hx.2) _ (hpos i) ((hra i).trans ha₁)
      ((γ : ℝ) / 2) (half_pos (show (0 : ℝ) < γ from hγ))
    have hh := ht.centered_cover (U := V) (fun y hy =>
      (show dist y x < (ρ i : ℝ) from (hV hy).2).le.trans
        (by linarith [show (0 : ℝ) ≤ ρ i from (ρ i).property]))
    apply (hh.mono_bound (le_max_right _ _)).mono_radius
    rw [hsucc]; ring_nf; rfl

end Metric
