/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Series.BoundedTelescoping
import RicciFlow.CheegerJiangNaber.Entropy.RadiusTruncation
import RicciFlow.CheegerJiangNaber.Transformation.DyadicWeights

/-! Radius-truncated dyadic entropy windows with explicit positive-time endpoints. -/

noncomputable section
open scoped ENNReal
namespace CheegerJiangNaber
open Set
open scoped NNReal

/-- Truncated dyadic windows telescope on a bounded positive-time interval.
A supplied upper endpoint bound also handles zero-radius centers, without
assigning any value to entropy at time zero. -/
theorem radiusTruncatedFunction_dyadic_sum_le {X : Type*}
    (W : ℝ → X → ℝ) (r : X → ℝ≥0) (x : X) (J : ℕ) {T L : ℝ}
    (hT : 2 * dyadicScale J ^ 2 ≤ T) (hrT : (r x : ℝ) ^ 2 / 4 ≤ T)
    (hmono : AntitoneOn (fun t => W t x) (Ioc 0 T))
    (hupper : ∀ t : ℝ, 0 < t → (r x : ℝ) ^ 2 / 4 ≤ t → t ≤ T → W t x ≤ L) :
    (∑' j : ℕ, ENNReal.ofReal
      |radiusTruncatedFunction W r (dyadicScale (J + j) ^ 2 / 2) x -
        radiusTruncatedFunction W r (2 * dyadicScale (J + j) ^ 2) x|) ≤
      ENNReal.ofReal (L - radiusTruncatedFunction W r (2 * dyadicScale J ^ 2) x) := by
  let v : ℕ → ℝ := fun j => radiusTruncatedFunction W r (2 * dyadicScale (J + j) ^ 2) x
  have hscale (j : ℕ) : dyadicScale (J + j) ≤ dyadicScale J :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right J j)
  have hclock (j : ℕ) :
      max (2 * dyadicScale (J + j) ^ 2) ((r x : ℝ) ^ 2 / 4) ∈ Ioc 0 T := by
    have hs := (sq_le_sq₀ (dyadicScale_pos (J + j)).le (dyadicScale_pos J).le).mpr (hscale j)
    refine ⟨(mul_pos (by norm_num : (0 : ℝ) < 2)
      (sq_pos_of_pos (dyadicScale_pos (J + j)))).trans_le (le_max_left _ _), ?_⟩
    exact max_le (by nlinarith) hrT
  have hstep (j : ℕ) : 2 * dyadicScale (J + (j + 1)) ^ 2 = dyadicScale (J + j) ^ 2 / 2 := by
    rw [show J + (j + 1) = (J + j) + 1 by omega]
    unfold dyadicScale
    rw [pow_succ]
    ring
  have hv : Monotone v := by
    apply monotone_nat_of_le_succ
    intro j
    apply hmono (hclock (j + 1)) (hclock j)
    apply max_le_max _ le_rfl
    rw [hstep j]
    nlinarith [sq_nonneg (dyadicScale (J + j))]
  have hbound (j : ℕ) : v j ≤ L :=
    hupper _ (hclock j).1 (le_max_right _ _) (hclock j).2
  have hh := ENNReal.tsum_ofReal_abs_successive_sub_le hv hbound
  simpa only [v, hstep, Nat.add_zero] using hh

/-- At a positive-radius center the actual positive cutoff time supplies
the upper endpoint value. No limiting time-zero entropy is needed. -/
theorem radiusTruncatedFunction_dyadic_sum_le_of_positive_radius {X : Type*}
    (W : ℝ → X → ℝ) (r : X → ℝ≥0) (x : X) (J : ℕ) {T : ℝ}
    (hT : 2 * dyadicScale J ^ 2 ≤ T) (hrT : (r x : ℝ) ^ 2 / 4 ≤ T)
    (hr : 0 < r x) (hmono : AntitoneOn (fun t => W t x) (Ioc 0 T)) :
    (∑' j : ℕ, ENNReal.ofReal
      |radiusTruncatedFunction W r (dyadicScale (J + j) ^ 2 / 2) x -
        radiusTruncatedFunction W r (2 * dyadicScale (J + j) ^ 2) x|) ≤
      ENNReal.ofReal (W ((r x : ℝ) ^ 2 / 4) x -
        radiusTruncatedFunction W r (2 * dyadicScale J ^ 2) x) := by
  apply radiusTruncatedFunction_dyadic_sum_le W r x J hT hrT hmono
  intro t ht hrt htT
  have hrR : 0 < (r x : ℝ) := by exact_mod_cast hr
  exact hmono ⟨by positivity, hrT⟩ ⟨ht, htT⟩ hrt

end CheegerJiangNaber
