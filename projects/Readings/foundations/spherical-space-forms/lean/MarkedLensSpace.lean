/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import AngularDistance
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-! # Distances to deck translates in the lens space L(5,2) -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.MarkedLensSpace

open Metric Complex DifferentialGeometry DifferentialGeometry.Geometry InnerProductGeometry
open scoped InnerProductSpace ComplexConjugate ENNReal

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Blocks := WithLp 2 (ℂ × ℂ)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

/-- The two complex coordinates of Euclidean four-space. -/
def coordinates : Ambient ≃ₗᵢ[ℝ] Blocks :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := 2) (n := 2)).symm).trans
    (Complex.orthonormalBasisOneI.prod Complex.orthonormalBasisOneI).repr.symm

/-- Rotate the first complex coordinate by u and the second by its square. -/
def rotationOf (u : Circle) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  coordinates.trans ((LinearIsometryEquiv.withLpProdCongr (p := 2) (𝕜 := ℝ)
    (rotation u) (rotation (u ^ 2))).trans coordinates.symm)

def translate (k : ZMod 5) (z : Sphere) : Sphere :=
  ⟨rotationOf (ZMod.toCircle k) z.val, by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using z.property⟩

private theorem block_inner (u : Circle) (x : ℂ) :
    ⟪x, rotation u x⟫_ℝ = ‖x‖ ^ 2 * (u : ℂ).re := by
  rw [rotation_apply, Complex.inner, mul_assoc, Complex.mul_conj, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, mul_comm]

/-- At any mark the cosine of the displacement is a weighted sum of the
real parts of the two coordinate rotations. -/
theorem cos_deck_angle (k : ZMod 5) (z : Sphere) :
    Real.cos (angle z.val (translate k z).val) =
      ‖(coordinates z.val).fst‖ ^ 2 * (ZMod.toCircle k : ℂ).re +
      ‖(coordinates z.val).snd‖ ^ 2 * ((ZMod.toCircle k : ℂ) ^ 2).re := by
  have hz := mem_sphere_zero_iff_norm.mp z.property
  have hw := mem_sphere_zero_iff_norm.mp (translate k z).property
  rw [cos_angle, hz, hw, mul_one, div_one, ← coordinates.inner_map_map]
  change ⟪coordinates z.val, coordinates (rotationOf _ z.val)⟫_ℝ = _
  simp only [rotationOf, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.withLpProdCongr_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (block_inner _ _) (block_inner _ _)
-- End of cos_deck_angle

private theorem fifth_root_real_parts (u : Circle) (hu : u ^ 5 = 1) (hn : u ≠ 1) :
    (u : ℂ).re + ((u : ℂ) ^ 2).re = -(1 / 2) := by
  have hfour : u ^ 4 = u⁻¹ := eq_inv_of_mul_eq_one_left (by simpa only [← pow_succ] using hu)
  have hthree : u ^ 3 = (u ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_add]; exact hu)
  have huC : (u : ℂ) ^ 5 = 1 := by
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg ((↑) : Circle → ℂ) hu
  have hnC : (u : ℂ) ≠ 1 := fun h => hn (Subtype.ext h)
  have hz : (u : ℂ) ^ 4 + u ^ 3 + u ^ 2 + u + 1 = 0 := by
    apply (mul_eq_zero.mp (show ((u : ℂ) ^ 4 + u ^ 3 + u ^ 2 + u + 1) * (u - 1) = 0 by
      linear_combination huC)).resolve_right
    exact sub_ne_zero.mpr hnC
  have h4 := congrArg (fun w : Circle => (w : ℂ).re) hfour
  have h3 := congrArg (fun w : Circle => (w : ℂ).re) hthree
  simp only [Circle.coe_pow, Circle.coe_inv_eq_conj, Complex.conj_re] at h4 h3
  have hr := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
  linarith

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp⟩

/-- Each of the four nonidentity translates of a balanced mark has this
intrinsic distance from it on the round unit three-sphere. -/
theorem distance_at_balanced_mark (k : ZMod 5) (hk : k ≠ 0) (z : Sphere)
    (h₁ : ‖(coordinates z.val).fst‖ ^ 2 = 1 / 2)
    (h₂ : ‖(coordinates z.val).snd‖ ^ 2 = 1 / 2) :
    riemannianEDistOf (roundMetric (E := Ambient) (n := 3)) z (translate k z) =
      ENNReal.ofReal (Real.arccos (-(1 / 4))) := by
  have hu : ZMod.toCircle k ^ 5 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide,
      zero_mul, AddChar.map_zero_eq_one]
  have hn : ZMod.toCircle k ≠ 1 := fun h => hk (ZMod.injective_toCircle
    (h.trans (ZMod.toCircle.map_zero_eq_one).symm))
  have hc := cos_deck_angle k z
  rw [h₁, h₂] at hc
  have hs := fifth_root_real_parts _ hu hn
  have ha : Real.cos (angle z.val (translate k z).val) = -(1 / 4) := by linarith
  rw [riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide),
    ← Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _), ha]
-- End of distance_at_balanced_mark

/-- On the first coordinate circle the generator moves the mark through an
angle of two pi over five in the intrinsic round metric. -/
theorem distance_at_axis_mark (z : Sphere) (h₁ : ‖(coordinates z.val).fst‖ = 1)
    (h₂ : (coordinates z.val).snd = 0) :
    riemannianEDistOf (roundMetric (E := Ambient) (n := 3)) z (translate 1 z) =
      ENNReal.ofReal (2 * Real.pi / 5) := by
  have hc := cos_deck_angle 1 z
  rw [h₁, h₂] at hc
  simp only [one_pow, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, add_zero] at hc
  have hg : (ZMod.toCircle (1 : ZMod 5) : ℂ).re = Real.cos (2 * Real.pi / 5) := by
    rw [ZMod.toCircle_eq_circleExp]
    have hv : (1 : ZMod 5).val = 1 := by decide
    rw [hv]
    simp only [Nat.cast_one, Nat.cast_ofNat, Circle.coe_exp, Complex.exp_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, sub_self, mul_one, add_zero, Real.exp_zero, one_mul]
    congr 1
    ring
  rw [hg] at hc
  have ha : angle z.val (translate 1 z).val = 2 * Real.pi / 5 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    exact hc
  rw [riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide), ha]
-- End of distance_at_axis_mark

/-- There are actual marks on the covering sphere at which the generator is
shorter than every nonidentity deck displacement at the other mark. -/
theorem exists_separated_deck_distances :
    ∃ a b : Sphere, ∀ k : ZMod 5, k ≠ 0 →
      riemannianEDistOf (roundMetric (E := Ambient) (n := 3)) a (translate 1 a) <
      riemannianEDistOf (roundMetric (E := Ambient) (n := 3)) b (translate k b) := by
  let axis : Blocks := WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))
  let s : ℝ := Real.sqrt (1 / 2)
  let middle : Blocks := WithLp.toLp 2 ((s : ℂ), (s : ℂ))
  have hs : ‖(s : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by norm_num)
  have ha : ‖axis‖ = 1 := by
    norm_num [axis, WithLp.prod_norm_eq_of_L2]
  have hb : ‖middle‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(s : ℂ)‖ ^ 2 + ‖(s : ℂ)‖ ^ 2) = 1
    rw [hs]
    norm_num
  let a : Sphere := ⟨coordinates.symm axis, mem_sphere_zero_iff_norm.mpr
    ((coordinates.symm.norm_map _).trans ha)⟩
  let b : Sphere := ⟨coordinates.symm middle, mem_sphere_zero_iff_norm.mpr
    ((coordinates.symm.norm_map _).trans hb)⟩
  have hca : coordinates a.val = axis := coordinates.apply_symm_apply _
  have hcb : coordinates b.val = middle := coordinates.apply_symm_apply _
  refine ⟨a, b, fun k hk => ?_⟩
  rw [distance_at_axis_mark a (by rw [hca]; exact norm_one) (by rw [hca]; rfl),
    distance_at_balanced_mark k hk b (by rw [hcb]; exact hs) (by rw [hcb]; exact hs)]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  exact lt_trans (by linarith [Real.pi_pos] : 2 * Real.pi / 5 < Real.pi / 2)
    (Real.pi_div_two_lt_arccos.mpr (by norm_num))
-- End of exists_separated_deck_distances

end RicciFlow.MarkedLensSpace
