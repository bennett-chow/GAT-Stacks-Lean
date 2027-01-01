/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Gaussian scales in a smooth family

These proofs separate the kernel identity, elementary remainders and
finite moment calculation from the final point selection inequalities.
The last three statements treat the quadratic polynomial, the final
curvature bound assuming a loss estimate and the periodic hairclip.
The chart estimates and Gaussian integration are supplied in the text.
-/

open scoped RealInnerProductSpace

namespace RicciFlow.MeanCurvature

/-- The normal square left after the tangential part has cancelled.
The vector z is the normal displacement divided by twice the time gap.
The variable a is the squared norm of the scaled tangent displacement. -/
-- BEGIN READER probe_normal
theorem probe_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H z : E) (a : ℝ) :
    -(a + ‖z‖ ^ 2) - 2 * ⟪H, z⟫ + a - ‖H‖ ^ 2 = -‖H + z‖ ^ 2 := by
  rw [norm_add_sq_real]
  ring
-- END READER probe_normal

/-- A cubic positive part has no first or second derivative jump.
On the positive side this is the sign of the cutoff heat operator. -/
-- BEGIN READER probe_cut
theorem probe_cut (v G : ℝ) (hv : 0 ≤ v) (hg : 0 ≤ G) :
    -6 * v * G ≤ 0 := by
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hv) hg
-- END READER probe_cut

/-- For x ≥ 0, a square root y of 1+x is linear to an error ≤ x²/8. -/
-- BEGIN READER probe_root
theorem probe_root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ 2 = 1 + x) :
    0 ≤ 1 + x / 2 - y ∧ 1 + x / 2 - y ≤ x ^ 2 / 8 := by
  have h1 : 1 ≤ y := by nlinarith
  have h2 : 2 * (y - 1) ≤ x := by nlinarith [sq_nonneg (y - 1)]
  have ht : (2 * (y - 1)) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ (by linarith) h2 2
  constructor <;> linarith
-- END READER probe_root

/-- A uniform remainder estimate even for large nonnegative exponents. -/
-- BEGIN READER probe_exp
theorem probe_exp (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ Real.exp (-v) - (1 - v) ∧ Real.exp (-v) - (1 - v) ≤ v ^ 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-v)]
  · have h : (v + 1) * Real.exp (-v) ≤ 1 := by
      have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (Real.exp_pos (-v)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    apply le_of_mul_le_mul_left _ (show 0 < v + 1 by linarith)
    linarith [mul_nonneg (sq_nonneg v) hv]
-- END READER probe_exp

/-- The remainder bound for the localized factor allows the cutoff
to vanish inside the integration region. -/
-- BEGIN READER probe_cubic
theorem probe_cubic (v : ℝ) :
    0 ≤ max (1 + v) 0 ^ 3 - (1 + 3 * v) ∧
    max (1 + v) 0 ^ 3 - (1 + 3 * v) ≤ (3 + |v|) * v ^ 2 := by
  rcases le_total 0 (1 + v) with h | h
  · rw [max_eq_left h]
    constructor
    · linarith [mul_nonneg (show 0 ≤ 3 + v by linarith) (sq_nonneg v)]
    · linarith [mul_le_mul_of_nonneg_right (le_abs_self v) (sq_nonneg v)]
  · rw [max_eq_right h]
    have hv : v ≤ 0 := by linarith
    constructor
    · linarith
    · linarith [mul_nonneg (abs_nonneg v) (sq_nonneg v),
        mul_nonneg_of_nonpos_of_nonpos h hv]
-- END READER probe_cubic

/-- For independent standard real Gaussian coordinates the mixed
fourth moment E[X_i² X_j²] is 1 off the diagonal and 3 on it.
This checks the contraction with the supplied weights. -/
-- BEGIN READER probe_fourth
theorem probe_fourth {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * a j * (if i = j then (3 : ℝ) else 1)) =
      (∑ i ∈ s, a i) ^ 2 + 2 * ∑ i ∈ s, a i ^ 2 := by
  rw [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mul_sum]
  have hd : 2 * a i ^ 2 = ∑ j ∈ s, if i = j then 2 * a i ^ 2 else 0 := by
    simp [hi]
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl]
    ring
  · simp [h]
-- END READER probe_fourth

/-- Complete the square after averaging one normal component. Here
H is the trace, A the sum of squares and V the normal velocity component. -/
-- BEGIN READER probe_velocity
theorem probe_velocity (H A V : ℝ) :
    H ^ 2 + 2 * A - 2 * V * H + V ^ 2 = 2 * A + (V - H) ^ 2 := by ring
-- END READER probe_velocity

/-- Sum the contributions of the normal directions after inserting
the height penalty into the area factor. -/
-- BEGIN READER probe_coefficient
theorem probe_coefficient {ι : Type*} (s : Finset ι) (H A V : ι → ℝ) :
    (∑ i ∈ s, (A i - (H i ^ 2 + 2 * A i - 2 * V i * H i + V i ^ 2) / 4)) =
      (∑ i ∈ s, A i) / 2 - (∑ i ∈ s, (V i - H i) ^ 2) / 4 := by
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [probe_velocity]
  ring
-- END READER probe_coefficient

/-- The preferred velocity is the mean curvature vector. -/
-- BEGIN READER probe_optimum
theorem probe_optimum {E : Type*} [NormedAddCommGroup E] (A : ℝ) (V H : E) :
    A / 2 - ‖V - H‖ ^ 2 / 4 ≤ A / 2 ∧
      (A / 2 - ‖V - H‖ ^ 2 / 4 = A / 2 ↔ V = H) := by
  refine ⟨by linarith [sq_nonneg ‖V - H‖], ?_⟩
  constructor
  · intro h
    have h0 : ‖V - H‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl
    simp
-- END READER probe_optimum

/-- For radius one at the pole, earlier squared radius 1+4λs².
The coefficient agrees with that from the two curvatures. -/
-- BEGIN READER probe_sphere
theorem probe_sphere (lam : ℝ) :
    2 * lam - lam ^ 2 = 1 - (2 * lam - 2) ^ 2 / 4 := by ring
-- END READER probe_sphere

/-- A radius d/2 stays away from the spatial wall by at least d/2. -/
-- BEGIN READER probe_space
theorem probe_space {E : Type*} [NormedAddCommGroup E] (p x y : E) (r d : ℝ)
    (hx : d ≤ r - ‖x - p‖) (hy : ‖y - x‖ ≤ d / 2) :
    d / 2 ≤ r - ‖y - p‖ := by
  have h := norm_add_le (y - x) (x - p)
  rw [sub_add_sub_cancel] at h
  linarith
-- END READER probe_space

/-- A backward time interval of squared length (d/2)² leaves
at least (d/2)² between its lower endpoint and the initial wall. -/
-- BEGIN READER probe_time
theorem probe_time (b t u d : ℝ) (ht : d ^ 2 ≤ t - b) (hu : t - u ≤ (d / 2) ^ 2) :
    (d / 2) ^ 2 ≤ u - b := by
  linarith [sq_nonneg d]
-- END READER probe_time

/-- Maximizing curvature times the margin gives the factor of two
on a smaller cylinder, independent of how close it is to the boundary. -/
-- BEGIN READER probe_choice
theorem probe_choice (d e Q q : ℝ) (hd : 0 < d) (he : d / 2 ≤ e) (hq : 0 ≤ q)
    (h : e * q ≤ d * Q) : q ≤ 2 * Q := by
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_le_mul_of_nonneg_right he hq]
-- END READER probe_choice

/-- A large maximum puts the entire normalized unit cylinder inside
the preceding controlled one and keeps both tested scales large. -/
-- BEGIN READER probe_scales
theorem probe_scales (d Q r ρ : ℝ) (hd : 0 < d) (hr : d ≤ r) (hp : r ≤ ρ)
    (h : 1 < d * Q) :
    0 < Q ∧ 1 < (2 * Q) * (d / 2) ∧ 1 < (2 * Q) * r ∧ 1 < (2 * Q) * ρ := by
  have hq : 0 < Q := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le hn]
  have ht := mul_le_mul_of_nonneg_right hr hq.le
  have hu := mul_le_mul_of_nonneg_right hp hq.le
  exact ⟨hq, by linarith, by linarith, by linarith⟩
-- END READER probe_scales

/-- At curvature one half, a uniform order-three error cannot
swallow the quadratic term. Compare with the larger tested scale. -/
-- BEGIN READER probe_gap
theorem probe_gap (s C I J : ℝ) (hs : 0 < s) (hc : C * s ≤ 1 / 16)
    (h : 1 + s ^ 2 / 8 - C * s ^ 3 ≤ I) (hmono : I ≤ J) :
    1 + s ^ 2 / 32 < J := by
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg s), pow_pos hs 2]
-- END READER probe_gap

/-- Convert the bound for the maximum weighted by the margin
into a curvature bound on the inner cylinder. -/
-- BEGIN READER probe_interior
theorem probe_interior (r d q : ℝ) (hr : 0 < r) (hd : r / 2 ≤ d)
    (hq : 0 ≤ q) (h : d * q ≤ 1) :
    q ≤ 2 / r := by
  rw [le_div_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_right hd hq]
-- END READER probe_interior

/-- A symmetric bilinear form vanishes if its diagonal agrees with a
constant on the unit ball. In the Gaussian calculation the constant is
twice the trace. No integration or compactness statement is assumed here. -/
-- BEGIN READER probe_jet
theorem probe_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (c : F)
    (symm : ∀ x y, B x y = B y x) (flat : ∀ x, ‖x‖ ≤ 1 → B x x = c) :
    B = 0 := by
  have hc : c = 0 := by simpa using (flat 0 (by simp)).symm
  have hdiag (x : E) : B x x = 0 := by
    have hp : 0 < 1 + ‖x‖ := by positivity
    have ha : 0 < (1 + ‖x‖)⁻¹ := inv_pos.mpr hp
    have h := flat ((1 + ‖x‖)⁻¹ • x) (by
      rw [norm_smul, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ hp]
      linarith)
    simp only [hc, map_smul, LinearMap.smul_apply] at h
    exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left ha.ne')).resolve_left ha.ne'
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have h := hdiag (x + y)
  simp only [map_add, LinearMap.add_apply, hdiag, zero_add, add_zero] at h
  rw [symm y x, ← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
-- END READER probe_jet

/-- Convert a lower bound on Gaussian loss at a selected point into the
curvature estimate. Here M is the maximum of margin times curvature. -/
-- BEGIN READER probe_excess
theorem probe_excess (M c D a : ℝ) (hc : 0 < c) (hD : D < c)
    (hM : a ≤ M) (hloss : c * (min 1 M) ^ 2 ≤ D) :
    a ≤ Real.sqrt (D / c) := by
  have h : M < 1 := by
    by_contra! hg
    rw [min_eq_left hg, one_pow, mul_one] at hloss
    exact hD.not_ge hloss
  rw [min_eq_right h.le] at hloss
  apply hM.trans
  apply Real.le_sqrt_of_sq_le
  rwa [le_div_iff₀ hc, mul_comm]
-- END READER probe_excess

open Real in
/-- The periodic hairclip is an exact graphical solution of curve shortening.
The derivatives are computed by Lean, including the second space derivative. -/
-- BEGIN READER probe_hairclip
theorem probe_hairclip (q x t : ℝ) :
    let u := fun y s : ℝ => arsinh (q * exp (-s) * sin y)
    deriv (u x) t * (1 + (deriv (fun y => u y t) x) ^ 2) =
      deriv (deriv (fun y => u y t)) x := by
  let b := q * exp (-t)
  let r := fun y => Real.sqrt (1 + (b * sin y) ^ 2)
  have hp : 0 < 1 + (b * sin x) ^ 2 := by positivity
  have hr : 0 < r x := Real.sqrt_pos.mpr hp
  have hx : deriv (fun y => arsinh (b * sin y)) = fun y => b * cos y / r y := by
    funext y
    simpa only [r, smul_eq_mul, div_eq_inv_mul] using
      ((Real.hasDerivAt_sin y).const_mul b).arsinh.deriv
  have ht : deriv (fun s => arsinh (q * exp (-s) * sin x)) t =
      -(b * sin x) / r x := by
    have h := ((((hasDerivAt_id' t).neg.exp.const_mul q).mul_const (sin x)).arsinh).deriv
    simp only [smul_eq_mul, mul_neg, neg_mul, mul_one, div_eq_inv_mul, b, r] at h ⊢
    exact h
  have dr := ((((Real.hasDerivAt_sin x).const_mul b).pow 2).const_add 1).sqrt hp.ne'
  have hxx := (((Real.hasDerivAt_cos x).const_mul b).div dr hr.ne').deriv
  dsimp only
  rw [ht, hx]
  change _ = deriv (fun y => b * cos y / r y) x
  refine Eq.trans ?_ hxx.symm
  simp only [r, Pi.pow_apply, Nat.reduceSub, pow_one] at hr ⊢
  push_cast
  field_simp
  ring
-- END READER probe_hairclip

end RicciFlow.MeanCurvature
