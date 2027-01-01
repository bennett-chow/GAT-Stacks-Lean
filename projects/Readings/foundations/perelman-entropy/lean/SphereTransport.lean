/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transport exponent on a surface of revolution

This file concerns the exact sign of the pointwise quadratic form, including
the converse obstruction from a family of near-pole Hessians. The geometric
derivation, the heat equation, and transport duality are in the written proof.
-/

noncomputable section

namespace RicciFlow.Bamler.SphereTransport

open Set

/-- Squared length of the rotation at height z. -/
def profile (z : ℝ) := (1 - z ^ 2) * (3 + z ^ 2) / 4

/-- Rotation rate of the Killing field. -/
def spin (z : ℝ) := z * (1 + z ^ 2) / 2

/-- Gaussian curvature in the height coordinate. -/
def curvature (z : ℝ) := (1 + 3 * z ^ 2) / 2

/-- Potential of the reversible measure. -/
def potential (c z : ℝ) := -(2 - 2 * c) * z - (1 + 2 * c) * z ^ 2 / 2

/-- Negative derivative of the potential. -/
def slope (c z : ℝ) := 2 - 2 * c + (1 + 2 * c) * z

/-- The three differentiation rules for the metric and potential. -/
-- BEGIN READER profile_derivatives
theorem profile_derivatives (c z : ℝ) :
    HasDerivAt profile (-2 * spin z) z ∧
    HasDerivAt spin (curvature z) z ∧ HasDerivAt (potential c) (-slope c z) z := by
  have hx := hasDerivAt_id' z
  have h₂ := hasDerivAt_pow 2 z
  refine ⟨?_, ?_, ?_⟩
  · convert (((h₂.const_sub 1).mul (h₂.const_add 3)).div_const 4) using 1
    · rfl
    unfold spin
    norm_num
    ring
  · convert (hx.mul (h₂.const_add 1)).div_const 2 using 1
    · rfl
    unfold curvature
    norm_num
    ring
  · convert (hx.const_mul (-(2 - 2 * c))).sub
      ((h₂.const_mul (1 + 2 * c)).div_const 2) using 1
    · rfl
    unfold slope
    norm_num
    ring
-- END READER profile_derivatives

/-- Zeroth-order coefficient after expanding the square of the rotation derivative. -/
def defect (c z u : ℝ) :=
  curvature z + spin z ^ 2 - spin z * slope c z + (1 + 2 * c) * u ^ 2

/-- The pointwise expression before expanding the two squares.
The unit gradient is the first basis vector. Rotation has components k,u.
The normalized symmetric Hessian has entries a,h,d. -/
def dissipation (c m z k u a h d : ℝ) :=
  a ^ 2 + 2 * h ^ 2 + d ^ 2 + (m - 2) * (a ^ 2 + h ^ 2) +
    (a * k + h * u) ^ 2 + (h * k + d * u - spin z) ^ 2 +
    (m - 2) * (a * k + h * u) ^ 2 + curvature z - spin z * slope c z +
    (1 + 2 * c) * u ^ 2

/-- Separate the gradient-direction and transverse Hessian terms. -/
-- BEGIN READER dissipation_eq
theorem dissipation_eq (c m z k u a h d : ℝ) :
    dissipation c m z k u a h d =
      (m - 1) * a ^ 2 + m * h ^ 2 + d ^ 2 +
      (m - 1) * (a * k + h * u) ^ 2 + (h * k + d * u) ^ 2 -
      2 * spin z * (h * k + d * u) + defect c z u := by
  unfold dissipation defect
  ring
-- END READER dissipation_eq

private def remainder (c z : ℝ) :=
  (1 - c) * (z ^ 2 * ((z + 1) ^ 2 + 2) + 2) / 4 +
  c * (z + 1) ^ 2 * (z ^ 6 + 6 * z ^ 4 + 17 * z ^ 2 + 8) / 16

private theorem factor (c z u : ℝ) :
    defect c z u =
      c * spin z ^ 2 * profile z + (1 - z) ^ 2 * remainder c z + (1 + 2 * c) * u ^ 2 := by
  unfold defect profile curvature spin slope remainder
  ring

/-- The height estimate that will pay for both linear Hessian terms. -/
-- BEGIN READER defect_lower
theorem defect_lower {c z k u : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hk : k ^ 2 + u ^ 2 = profile z) :
    spin z ^ 2 * (c * k ^ 2 + u ^ 2) ≤ defect c z u := by
  have hc₀ := hc.1
  have hc₁ := sub_nonneg.mpr hc.2
  have hz₂ : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hw : spin z ^ 2 ≤ 1 := by
    unfold spin
    rw [div_pow, mul_pow]
    have hh := mul_le_mul hz₂ (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + z ^ 2)
      (show 1 + z ^ 2 ≤ 2 by linarith) 2) (by positivity) (by norm_num)
    linarith
  have hcoef : 0 ≤ 1 + 2 * c - spin z ^ 2 * (1 - c) := by
    nlinarith [mul_nonneg (sq_nonneg (spin z)) hc₀]
  have hr : 0 ≤ remainder c z := by unfold remainder; positivity
  rw [factor, ← hk]
  linarith [mul_nonneg (sq_nonneg (1 - z)) hr, mul_nonneg hcoef (sq_nonneg u)]
-- END READER defect_lower

/-- At a spatial maximum of the gradient the first column of the Hessian vanishes. -/
-- BEGIN READER maximum_test
theorem maximum_test {c z k u : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hk : k ^ 2 + u ^ 2 = profile z) (d : ℝ) :
    0 ≤ dissipation c 2 z k u 0 0 d := by
  rw [dissipation_eq]
  have h := mul_nonneg (sq_nonneg (spin z)) (mul_nonneg hc.1 (sq_nonneg k))
  linarith [defect_lower hc hz hk, sq_nonneg (d - spin z * u), sq_nonneg (d * u)]
-- END READER maximum_test

/-- The power estimate for unrestricted normalized Hessians. -/
-- BEGIN READER power_test
theorem power_test {c m z k u : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m)
    (hmc : 1 ≤ m * c) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hk : k ^ 2 + u ^ 2 = profile z) (a h d : ℝ) :
    0 ≤ dissipation c m z k u a h d := by
  have hm₀ : 0 < m := by linarith
  have hh : 0 ≤ m * h ^ 2 - 2 * spin z * h * k + spin z ^ 2 * c * k ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ hm₀
    linarith [sq_nonneg (m * h - spin z * k),
      mul_nonneg (sub_nonneg.mpr hmc) (sq_nonneg (spin z * k))]
  have hm₁ := sub_nonneg.mpr hm
  rw [dissipation_eq]
  linarith [defect_lower hc hz hk, mul_nonneg hm₁ (sq_nonneg a),
    mul_nonneg hm₁ (sq_nonneg (a * k + h * u)), sq_nonneg (h * k + d * u),
    sq_nonneg (d - spin z * u)]
-- END READER power_test

private def radialFactor (z : ℝ) := (1 + z) * (3 + z ^ 2) / 4

private def probe (c m z : ℝ) :=
  (1 - z) * (m ^ 2 * remainder c z + spin z ^ 2 * radialFactor z ^ 2) +
    m * (m * c - 1) * spin z ^ 2 * radialFactor z

private theorem probe_eq {m : ℝ} (hm : 0 < m) (c z k : ℝ) (hk : k ^ 2 = profile z) :
    m ^ 2 * dissipation c m z k 0 0 (spin z * k / m) 0 = (1 - z) * probe c m z := by
  have hp : profile z = (1 - z) * radialFactor z := by unfold profile radialFactor; ring
  have he : dissipation c m z k 0 0 (spin z * k / m) 0 =
      defect c z 0 - spin z ^ 2 * k ^ 2 / m + spin z ^ 2 * (k ^ 2) ^ 2 / m ^ 2 := by
    rw [dissipation_eq]
    field_simp
    ring
  rw [he, factor, hk, hp]
  unfold probe
  field_simp
  ring

/-- Mixed Hessians give negative values at heights arbitrarily close to the north pole. -/
-- BEGIN READER mixed_obstruction
theorem mixed_obstruction {c m s : ℝ} (hm : 0 < m) (hmc : m * c < 1) (hs : s < 1) :
    ∃ z ∈ Ioo (max 0 s) 1, ∃ k : ℝ, 0 < k ∧ k ^ 2 = profile z ∧
      dissipation c m z k 0 0 (spin z * k / m) 0 < 0 := by
  have hi : max 0 s < 1 := max_lt (by norm_num) hs
  have hc : Continuous (probe c m) := by
    unfold probe remainder spin radialFactor
    fun_prop
  have hn : probe c m 1 < 0 := by
    have h : probe c m 1 = 2 * m * (m * c - 1) := by
      unfold probe spin radialFactor
      ring
    rw [h]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hmc)
  have hex : ∃ z ∈ Ioo (max 0 s) 1, probe c m z < 0 := by
    by_contra! h
    have hx : 1 ∈ closure (Ioo (max 0 s) 1) := by
      rw [closure_Ioo hi.ne]
      exact right_mem_Icc.mpr hi.le
    exact hn.not_ge (le_on_closure h continuousOn_const hc.continuousOn hx)
  obtain ⟨z, hz, hneg⟩ := hex
  have hz₀ := (le_max_left 0 s).trans hz.1.le
  have hp : 0 < profile z := by
    unfold profile
    have h₁ : 0 < 1 - z ^ 2 := by nlinarith [hz.2]
    positivity
  have hk := Real.sq_sqrt hp.le
  refine ⟨z, hz, Real.sqrt (profile z), Real.sqrt_pos.mpr hp, hk, ?_⟩
  apply neg_of_mul_neg_right _ (sq_nonneg m)
  rw [probe_eq hm c z _ hk]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hz.2) hneg
-- END READER mixed_obstruction

/-- The exact range of dual exponents giving nonnegative dissipation on every jet. -/
-- BEGIN READER dissipation_nonneg_iff
theorem dissipation_nonneg_iff {c m : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) :
    (∀ z ∈ Icc (-1 : ℝ) 1, ∀ k u : ℝ, k ^ 2 + u ^ 2 = profile z →
      ∀ a h d : ℝ, 0 ≤ dissipation c m z k u a h d) ↔ 1 ≤ m * c := by
  constructor
  · intro hall
    by_contra! h
    obtain ⟨z, hz, k, _, hk, hneg⟩ := mixed_obstruction (by linarith : 0 < m) h
      (by norm_num : (0 : ℝ) < 1)
    have hz' : z ∈ Icc (-1 : ℝ) 1 :=
      ⟨(by norm_num : (-1 : ℝ) ≤ max 0 0).trans hz.1.le, hz.2.le⟩
    exact hneg.not_ge (hall z hz' k 0 (by simpa using hk) 0 _ 0)
  · intro h _ hz _ _ hk a v d
    exact power_test hc hm h hz hk a v d
-- END READER dissipation_nonneg_iff

end RicciFlow.Bamler.SphereTransport
