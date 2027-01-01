/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LiYau.CutoffContact

/-! # Absorption at a positive cutoff maximum -/
set_option autoImplicit false
namespace RicciFlow.Analysis.Parabolic

/-- The energy terms cancel at the cutoff maximum. The resulting bound is
independent of the size of the drift and of the function outside the cutoff. -/
theorem quadratic_cutoff_contact_bound
    {n t q u Q H P U δ ε : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hq : 0 < q) (hq1 : q ≤ 1) (hu : 0 < u)
    (hcontact : 0 ≤ q ^ 2 * P + q * u * U + 2 * u * H)
    (hsource : 8 * n * t * P ≤ 8 * n * u - u ^ 2 - 4 * t * u * Q)
    (hcut : 2 * n * U ≤ 2 * n * δ + q * Q + 4 * n ^ 2 * ε)
    (hgrad : H ≤ ε * q) :
    q * u ≤ 8 * n * (1 + t * δ + (2 + 2 * n) * t * ε) := by
  have hs := mul_le_mul_of_nonneg_left hsource (sq_nonneg q)
  have hc := mul_le_mul_of_nonneg_left hcut
    (show 0 ≤ 4 * t * q * u by positivity)
  have hg := mul_le_mul_of_nonneg_left hgrad
    (show 0 ≤ 16 * n * t * u by positivity)
  have hm := mul_nonneg (show 0 ≤ 8 * n * t by positivity) hcontact
  have hfactor : 0 ≤ q * u *
      (8 * n * (q + t * δ + (2 + 2 * n) * t * ε) - q * u) := by
    linear_combination hs + hc + hg + hm
  have hinner := (mul_nonneg_iff_of_pos_left (mul_pos hq hu)).mp hfactor
  have hq' := mul_le_mul_of_nonneg_left hq1 hn.le
  nlinarith only [hinner, hq']

end RicciFlow.Analysis.Parabolic
