/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area and curvature on a surface

Pointwise algebra and a conditional dissipation identity. The geometric transport,
Bochner and maximum principle arguments are in the accompanying written proof.
-/

namespace RicciFlow.SurfaceObservers

/-- Sign of the equatorial curvature density for the area factor 1 + c P₂. -/
theorem equator_sign {c : ℝ} (hc : c ≤ 1) :
    1 - 3 * c / (2 * (1 - c / 2)) < 0 ↔ 1 / 2 < c := by
  have hd : 0 < 2 * (1 - c / 2) := by linarith
  rw [sub_neg, lt_div_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- The coefficient derivative da must equal the remaining weight to remove the source
at any point where R differs from one. The terms involving the Laplacian cancel. -/
theorem diffusion_weight {R : ℝ} (hR : R ≠ 1) (a da lap : ℝ) :
    da * (R - 1) + (1 - a) * (1 - R) + a * lap = a * lap ↔ da = 1 - a := by
  constructor
  · intro h
    have hz : (da - (1 - a)) * (R - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hR))
  · intro h
    rw [h]
    ring

/-- Adding the two rates removes the area kinetic energy K. D is the integrated
relative kinetic energy and S is the integrated squared shear. -/
theorem entropy_balance (a b K D S dE dH : ℝ)
    (he : dE = -D - (2 * a * S - b * K)) (hh : dH = -b * K) :
    dE + dH = -D - 2 * a * S := by
  linarith

/-- In an orthonormal frame, one diagonal entry of the drift evolution of
B = Hess L + R I / 2. The Hessian has entries x,y,z and dL has entries p,q. -/
theorem diagonal_reaction (x y z p q R k : ℝ) :
    2 * (x ^ 2 + y ^ 2) + (k - 1) * x + R * (x + z) + R * (p ^ 2 + q ^ 2) +
      k * p ^ 2 + (R * (R - 1) - 2 * (R + k) * (p ^ 2 + q ^ 2)) / 2 =
    2 * ((x + R / 2) ^ 2 + y ^ 2) + (k - 1) * (x + R / 2) +
      R * (z - x) - k * (R / 2 + q ^ 2) := by
  ring

/-- In a unit direction along grad(L-f), d is its length, p and q are the components
of grad L and grad f. The Hessian terms cancel before estimating any curvature.
Here m is the component of M applied to grad L and Y is the squared Hessian norm. -/
theorem relative_speed (R k d p q m h Y : ℝ) (hd : d = p - q) :
    -d ^ 2 - 2 * Y +
      2 * d * ((R + k) * p - q - 2 * h * d + 2 * (m + (1 - R) * p / 2)) +
      4 * h * d ^ 2 =
    d ^ 2 + 2 * d * (k * p + 2 * m) - 2 * Y := by
  rw [hd]
  ring

/-- Pay for the difference of the eigenvalues with the Hessian square in the
relative speed identity. Here r = R / k, h bounds the Hessian norm, s the shear. -/
theorem gap_absorption (r gap h s : ℝ) (hr : -1 ≤ r) (hg : 0 ≤ gap)
    (hb : gap ≤ 2 * (h + s)) :
    -(1 / 2 : ℝ) - 2 * s ≤ r * gap + 2 * h ^ 2 := by
  nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) hg, sq_nonneg (2 * h - 1)]

/-- After Bochner's formula, add the scalar curvature and squared-speed
equations. Here m and n are the eigenvalues of the Harnack endomorphism. -/
theorem observer_energy (R Z s m n : ℝ) :
    R * (R - 1) - 2 * (R + s) * Z + (2 * (R + s) - 1) * Z -
      2 * ((m - R / 2) ^ 2 + (n - R / 2) ^ 2) + R + Z =
    2 * R * (m + n) - 2 * (m ^ 2 + n ^ 2) := by
  ring

/-- The late-time lower bound for the corrected reaction in a minimum
direction. The shift s may be smaller than the canonical shift. Z is
the squared speed and p the transverse component of the velocity. -/
theorem late_reaction (a s R m n Z p : ℝ)
    (ha : 0 < a) (ht : a ≤ 1 / 8) (hs : 0 ≤ s) (hb : s ≤ 2 * a ^ 2)
    (hl : -s ≤ R) (hu : 16 * a * R ≤ 1) (hm : m ≤ n) (hp : p ^ 2 ≤ Z) :
    -4 * a ^ 3 ≤
      2 * m ^ 2 + (s - 4 * a * R) * m +
      (1 - 2 * a) * R * (n - m) + 2 * a * (m ^ 2 + n ^ 2) +
      (a - s) * R / 2 + a * Z / 2 - s * p ^ 2 := by
  have ha0 := ha.le
  have hsa : s ≤ a / 4 := by nlinarith
  have hsq : s ^ 2 ≤ 4 * a ^ 3 := by
    nlinarith [mul_le_mul hsa hb hs (show 0 ≤ a / 4 by linarith),
      mul_nonneg ha0 (sq_nonneg a)]
  have hquad : -a ^ 3 - 4 * a ^ 2 * R ^ 2 ≤ 2 * m ^ 2 + (s - 4 * a * R) * m := by
    linarith [sq_nonneg (m + s / 2), sq_nonneg (m - 2 * a * R)]
  have hgap : -a ^ 3 ≤ (1 - 2 * a) * R * (n - m) + 2 * a * (m ^ 2 + n ^ 2) := by
    have h1 : -2 * a ^ 2 ≤ (1 - 2 * a) * R := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * a by linarith)
        (show 0 ≤ R + s by linarith)]
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hm),
      mul_nonneg ha0 (sq_nonneg (n - m - a)), mul_nonneg ha0 (sq_nonneg (n + m))]
  have hR : -2 * a ^ 3 ≤ (a - s) * R / 2 - 4 * a ^ 2 * R ^ 2 := by
    let c := (a - s) / 2 - 4 * a ^ 2 * R
    have hc : 0 ≤ c := by
      unfold c
      linarith [mul_le_mul_of_nonneg_left hu ha0]
    have hc' : c ≤ a := by
      unfold c
      have h1 : -1 / 8 ≤ a * R := by
        nlinarith [mul_le_mul_of_nonneg_left (show -(1 / 8) ≤ R by linarith) ha0]
      linarith [mul_le_mul_of_nonneg_left h1 ha0]
    have h2 := mul_le_mul_of_nonneg_left (show -(2 * a ^ 2) ≤ R by linarith) hc
    have h3 := mul_le_mul_of_nonneg_right hc' (sq_nonneg a)
    unfold c at h2 h3
    linarith
  linarith [mul_le_mul_of_nonneg_left hp ha0,
    mul_le_mul_of_nonneg_right (show s ≤ a / 2 by linarith) (sq_nonneg p)]

/-- Change of shift in a fixed direction after clearing the positive
denominator. H is the directional Hessian of R and u its derivative.
The two positive shifted curvatures are x and y. -/
theorem shift_difference (H u x y : ℝ) :
    y * (x * H - u ^ 2) - x * (y * H - u ^ 2) = (x - y) * u ^ 2 := by
  ring

end RicciFlow.SurfaceObservers
