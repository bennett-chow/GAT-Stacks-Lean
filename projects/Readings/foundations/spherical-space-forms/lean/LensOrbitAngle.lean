/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Angular displacement under a scalar unitary rotation

We use the real inner product given by the real part of the complex inner product.
On a round sphere its central angle determines intrinsic distance by multiplication
by the radius.
-/

namespace RicciFlow.Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- Rotating a nonzero vector through `t` along its complex line gives central angle
`arccos (cos t)`. This also covers angles beyond a semicircle. -/
theorem angle_complex_rotation (z : E) (hz : z ≠ 0) (t : ℝ) :
    InnerProductGeometry.angle z (Complex.exp ((t : ℂ) * Complex.I) • z) =
      Real.arccos (Real.cos t) := by
  rw [InnerProductGeometry.angle, real_inner_eq_re_inner ℂ, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  congr 1
  rw [← RCLike.ofReal_pow, RCLike.re_mul_ofReal]
  change (Complex.exp ((t : ℂ) * Complex.I)).re * ‖z‖ ^ 2 / (‖z‖ * ‖z‖) = _
  rw [Complex.exp_ofReal_mul_I_re]
  field_simp [norm_ne_zero_iff.mpr hz]

/-- For the `k`th power of the scalar generator of order `m`, the shorter arc
goes forward `k` steps or backward `m - k` steps. -/
theorem lens_orbit_angle (z : E) (hz : z ≠ 0) {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    InnerProductGeometry.angle z
        (Complex.exp (((2 * Real.pi * k / m : ℝ) : ℂ) * Complex.I) • z) =
      2 * Real.pi * (min k (m - k) : ℕ) / m := by
  rw [angle_complex_rotation z hz]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : k ≤ m - k
  · rw [min_eq_left h]
    apply Real.arccos_cos (by positivity)
    apply (div_le_iff₀ hm').mpr
    have hk' : (k : ℝ) + k ≤ m := by exact_mod_cast (show k + k ≤ m by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le]
  · rw [min_eq_right (by omega : m - k ≤ k), Nat.cast_sub hk]
    have hcos : Real.cos (2 * Real.pi * k / m) =
        Real.cos (2 * Real.pi * ((m : ℝ) - k) / m) := by
      conv_rhs => rw [show 2 * Real.pi * ((m : ℝ) - k) / m =
        2 * Real.pi - 2 * Real.pi * k / m by field_simp]
      exact (Real.cos_two_pi_sub _).symm
    rw [hcos]
    apply Real.arccos_cos
    · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hk))) hm'.le
    · apply (div_le_iff₀ hm').mpr
      have hk' : (m : ℝ) ≤ k + k := by exact_mod_cast (show m ≤ k + k by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le]

/-- The least angular displacement of a nonidentity power occurs at the first power. -/
theorem lens_generator_minimizes_angle (z : E) (hz : z ≠ 0) {m k : ℕ}
    (hm : 2 ≤ m) (hk : 0 < k) (hkm : k < m) :
    InnerProductGeometry.angle z
        (Complex.exp (((2 * Real.pi / m : ℝ) : ℂ) * Complex.I) • z) = 2 * Real.pi / m ∧
    2 * Real.pi / m ≤ InnerProductGeometry.angle z
        (Complex.exp (((2 * Real.pi * k / m : ℝ) : ℂ) * Complex.I) • z) := by
  have hpos : 0 < m := by omega
  constructor
  · simpa [Nat.min_eq_left (show 1 ≤ m - 1 by omega)] using
      (lens_orbit_angle z hz hpos (show 1 ≤ m by omega))
  · rw [lens_orbit_angle z hz hpos hkm.le]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hone : (1 : ℝ) ≤ (min k (m - k) : ℕ) := by exact_mod_cast (show 1 ≤ min k (m - k) by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hone) Real.pi_pos.le]

/-- Some vertex of the regular polygon is within half an angular step of any given phase. -/
theorem exists_nearby_lens_phase {m : ℕ} (hm : 0 < m) (t : ℝ) :
    ∃ k : ℤ, |t - 2 * Real.pi * k / m| ≤ Real.pi / m := by
  let step : ℝ := 2 * Real.pi / m
  have hs : 0 < step := by dsimp [step]; positivity
  let k := round (t / step)
  refine ⟨k, ?_⟩
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (t / step)) hs.le
  have heq : (t / step - (k : ℝ)) * step = t - 2 * Real.pi * k / m := by
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
    dsimp [step]
    ring
  rw [← heq, abs_mul, abs_of_pos hs]
  calc
    _ ≤ 1 / 2 * step := h
    _ = _ := by dsimp [step]; ring

private noncomputable abbrev phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_angle (z w : E) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t : ℝ) :
    InnerProductGeometry.angle z (phase t • w) =
      Real.arccos ((phase t * inner ℂ z w).re) := by
  rw [InnerProductGeometry.angle, real_inner_eq_re_inner ℂ, inner_smul_right, norm_smul,
    Complex.norm_exp_ofReal_mul_I, hz, hw, one_mul, one_mul, div_one]
  rfl

/-- Every phase gives an angle at least the arccosine of the Hermitian pairing's modulus.
The phase cancelling its argument attains this value, including when the pairing vanishes. -/
theorem least_angle_complex_line (z w : E) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (∀ t : ℝ, Real.arccos ‖inner ℂ z w‖ ≤
      InnerProductGeometry.angle z (Complex.exp ((t : ℂ) * Complex.I) • w)) ∧
    ∃ t : ℝ, InnerProductGeometry.angle z (Complex.exp ((t : ℂ) * Complex.I) • w) =
      Real.arccos ‖inner ℂ z w‖ := by
  let c := inner ℂ z w
  constructor
  · intro t
    rw [phase_angle z w hz hw t]
    apply Real.arccos_le_arccos
    simpa only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul] using
      Complex.re_le_norm (phase t * c)
  · refine ⟨-c.arg, ?_⟩
    rw [phase_angle z w hz hw]
    change Real.arccos ((phase (-c.arg) * c).re) = Real.arccos ‖c‖
    have hc : phase (-c.arg) * c = (‖c‖ : ℂ) := by
      nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I c]
      rw [mul_left_comm, ← phase_add, neg_add_cancel]
      simp [phase]
    rw [hc, Complex.ofReal_re]

/-- A discrete lens-space phase realizes the optimal continuous-phase angle to
within π/m. The scalar is an mth root, indexed by an integer modulo m. -/
theorem exists_lens_phase_angle_le (z w : E) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {m : ℕ}
    (hm : 0 < m) :
    ∃ k : ℤ, InnerProductGeometry.angle z
        (Complex.exp (((2 * Real.pi * k / m : ℝ) : ℂ) * Complex.I) • w) ≤
      Real.arccos ‖inner ℂ z w‖ + Real.pi / m := by
  obtain ⟨t, ht⟩ := (least_angle_complex_line z w hz hw).2
  obtain ⟨k, hk⟩ := exists_nearby_lens_phase hm t
  let s : ℝ := 2 * Real.pi * k / m
  have hw' : phase t • w ≠ 0 := by
    intro he
    have hh := congrArg norm he
    simp [phase, norm_smul, hw] at hh
  have hmove : phase s • w = phase (s - t) • (phase t • w) := by
    rw [smul_smul, ← phase_add, sub_add_cancel]
  have hπ : |s - t| ≤ Real.pi := by
    rw [abs_sub_comm]
    exact hk.trans (div_le_self Real.pi_pos.le (by exact_mod_cast hm : (1 : ℝ) ≤ m))
  have harc : InnerProductGeometry.angle (phase t • w) (phase s • w) = |s - t| := by
    rw [hmove, angle_complex_rotation _ hw', ← Real.cos_abs (s - t),
      Real.arccos_cos (abs_nonneg _) hπ]
  refine ⟨k, ?_⟩
  calc
    InnerProductGeometry.angle z (phase s • w) ≤
        InnerProductGeometry.angle z (phase t • w) +
          InnerProductGeometry.angle (phase t • w) (phase s • w) :=
      InnerProductGeometry.angle_le_angle_add_angle _ _ _
    _ ≤ _ := by rw [ht, harc, abs_sub_comm]; exact add_le_add le_rfl hk



end RicciFlow.Sphere

