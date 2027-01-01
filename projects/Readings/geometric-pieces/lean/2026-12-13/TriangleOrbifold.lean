/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # The smooth covers and unit tangent frames of a triangle orbifold

A regular point on the rim of the local disk above a cone of order q has
exactly q preimages there. We use the actual circle power map for this local
count. The two faces and three edges are the two triangles of the doubled
(2,3,7) triangle. The frame action uses the complex derivative of the actual
Möbius transformation on the upper half-plane.
-/

set_option autoImplicit false
noncomputable section

open Function
open scoped MatrixGroups UpperHalfPlane
namespace RicciFlow.Geometrization.TriangleOrbifold

/-- Preimages of an ordinary point of the bounding circle in the union of
the disks about the distinct vertices lying over one cone point. -/
def RimLifts (V : Type*) (n : ℕ) (b : Circle) :=
  {p : V × Circle // p.2 ^ n = b}

/-- Whatever point on the ordinary rim we mark, each disk contributes
exactly n preimages. The label in V records its central vertex. -/
theorem rim_lift_count (V : Type*) [Finite V] (n : ℕ) [NeZero n] (b : Circle) :
    Nat.card (RimLifts V n b) = Nat.card V * n := by
  obtain ⟨r, hr⟩ := (Circle.isQuotientCoveringMap_npow n).surjective b
  change r ^ n = b at hr
  let encode (z : Circle) (hz : z ^ n = b) : rootsOfUnity n Circle :=
    rootsOfUnity.mkOfPowEq (z / r) (by simp [div_pow, hz, hr])
  let decode (a : rootsOfUnity n Circle) : Circle := a.val.val * r
  have hdecode (a : rootsOfUnity n Circle) : decode a ^ n = b := by
    have ha : a.val.val ^ n = 1 := (mem_rootsOfUnity' n a.val).mp a.property
    simp [decode, mul_pow, ha, hr]
  let eqv : RimLifts V n b ≃ V × rootsOfUnity n Circle := {
    toFun z := (z.val.1, encode z.val.2 z.property)
    invFun p := ⟨(p.1, decode p.2), hdecode p.2⟩
    left_inv z := by apply Subtype.ext; exact Prod.ext rfl (div_mul_cancel _ _)
    right_inv p := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      apply Units.ext
      change (p.2.val.val * r) / r = p.2.val.val
      simp }
  exact (Nat.card_congr eqv).trans
    ((Nat.card_prod _ _).trans (congrArg (Nat.card V * ·)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle n)))

/-- The orbit of each ordinary sector about an order-three vertex produces
three sheets around its single marked center. -/
theorem three_rim_lifts_per_vertex (V : Type*) [Finite V] (b : Circle) :
    Nat.card (RimLifts V 3 b) = 3 * Nat.card V := by
  rw [rim_lift_count, Nat.mul_comm]

/-- Integer Euler count for the surface cover: the number of vertices
is the sum of the three actual counts, and there are 3d edges and 2d faces. -/
theorem triangle_cover_euler (V₂ V₃ V₇ : Type*) [Finite V₂] [Finite V₃] [Finite V₇]
    (d : ℕ) (h₂ : Nat.card (RimLifts V₂ 2 1) = d)
    (h₃ : Nat.card (RimLifts V₃ 3 1) = d) (h₇ : Nat.card (RimLifts V₇ 7 1) = d) :
    42 * ((Nat.card V₂ : ℤ) + Nat.card V₃ + Nat.card V₇ - 3 * d + 2 * d) = -(d : ℤ) := by
  rw [rim_lift_count] at h₂ h₃ h₇
  omega

/-- A surface of zero Euler characteristic cannot have positive degree with
these local cone and ordinary face and edge data. -/
theorem no_torus_cell_count (V₂ V₃ V₇ : Type*) [Finite V₂] [Finite V₃] [Finite V₇]
    (d : ℕ) (hd : 0 < d) (h₂ : Nat.card (RimLifts V₂ 2 1) = d)
    (h₃ : Nat.card (RimLifts V₃ 3 1) = d) (h₇ : Nat.card (RimLifts V₇ 7 1) = d) :
    (Nat.card V₂ : ℤ) + Nat.card V₃ + Nat.card V₇ - 3 * d + 2 * d < 0 := by
  have h := triangle_cover_euler V₂ V₃ V₇ d h₂ h₃ h₇
  omega

/-- The hyperbolic isometry acts on a tangent vector by its complex derivative. -/
def frameDerivative (g : SL(2, ℝ)) (z : ℍ) : ℂ :=
  deriv (fun w : ℂ => (↑(g • UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ)

theorem frame_derivative_eq (g : SL(2, ℝ)) (z : ℍ) :
    frameDerivative g z = 1 / ((g 1 0 : ℂ) * z + g 1 1) ^ 2 := by
  unfold frameDerivative
  change deriv (fun w : ℂ => (↑((Matrix.SpecialLinearGroup.mapGL ℝ g) •
    UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) = _
  rw [UpperHalfPlane.deriv_smul (by simp)]
  simp [UpperHalfPlane.denom]

private theorem frame_entries (g : SL(2, ℝ)) (hbase : g • UpperHalfPlane.I = UpperHalfPlane.I)
    (hderiv : frameDerivative g UpperHalfPlane.I = 1) :
    g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1 ∧ (g 1 1 = 1 ∨ g 1 1 = -1) := by
  let c : ℂ := (g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)
  have hc : c ^ 2 = 1 := by
    have h := (frame_derivative_eq g UpperHalfPlane.I).symm.trans hderiv
    change 1 / c ^ 2 = 1 at h
    simpa using congrArg Inv.inv h
  have hr : c = 1 ∨ c = -1 := by
    have h : (c - 1) * (c + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hc0 : g 1 0 = 0 := by
    rcases hr with h | h <;> simpa [c] using congrArg Complex.im h
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 := by
    rcases hr with h | h
    · exact Or.inl (by simpa [c] using congrArg Complex.re h)
    · exact Or.inr (by simpa [c] using congrArg Complex.re h)
  have nonzero : c ≠ 0 := fun h => by simp [h] at hc
  have base := congrArg (fun u : ℍ => (u : ℂ)) hbase
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at base
  change ((g 0 0 : ℂ) * Complex.I + (g 0 1 : ℂ)) / c = Complex.I at base
  have eq := (div_eq_iff nonzero).mp base
  exact ⟨by simpa [c, hc0] using congrArg Complex.re eq, hc0,
    by simpa [c, hc0] using congrArg Complex.im eq, hd⟩

/-- The two matrices giving the identity in PSL₂ are exactly the possible
matrices fixing the reference point i and its unit eastward tangent vector. -/
theorem frame_stabilizer (g : SL(2, ℝ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ∧ frameDerivative g UpperHalfPlane.I = 1 ↔
      g = 1 ∨ g = -1 := by
  constructor
  · rintro ⟨hb, hv⟩
    obtain ⟨hb₀, hc₀, ha, hd | hd⟩ := frame_entries g hb hv
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb₀, hc₀, hd]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb₀, hc₀, hd]
  · rintro (rfl | rfl)
    · simp [frame_derivative_eq]
    · constructor
      · apply UpperHalfPlane.ext
        simp [UpperHalfPlane.coe_specialLinearGroup_apply]
      · simp [frame_derivative_eq]

private def spin (a : Circle) : SL(2, ℝ) :=
  ⟨!![(a : ℂ).re, -(a : ℂ).im; (a : ℂ).im, (a : ℂ).re], by
    have h := Complex.normSq_eq_norm_sq (a : ℂ)
    rw [Complex.normSq_apply, Circle.norm_coe, one_pow] at h
    simpa [Matrix.det_fin_two, sub_neg_eq_add] using h⟩

private theorem spin_denom (a : Circle) :
    (((spin a) 1 0 : ℂ) * Complex.I + (spin a) 1 1) = (a : ℂ) := by
  change ((a : ℂ).im : ℂ) * Complex.I + (a : ℂ).re = (a : ℂ)
  rw [add_comm, Complex.re_add_im]

private theorem spin_base (a : Circle) : spin a • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((a : ℂ).re : ℂ) * Complex.I + (-(a : ℂ).im : ℝ)) /
    (((spin a) 1 0 : ℂ) * Complex.I + (spin a) 1 1) = Complex.I
  rw [spin_denom, div_eq_iff (Circle.coe_ne_zero a)]
  apply Complex.ext <;> simp

private theorem place_frame (z : ℍ) (a : Circle) :
    (z.toSL2R * spin a) • UpperHalfPlane.I = z ∧
    frameDerivative (z.toSL2R * spin a) UpperHalfPlane.I = (z.im : ℂ) / (a : ℂ) ^ 2 := by
  refine ⟨by rw [mul_smul, spin_base, UpperHalfPlane.toSL2R_smul_I], ?_⟩
  rw [frame_derivative_eq]
  have nonzero : (↑(Real.sqrt z.im) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr z.im_pos)
  have hs : (↑(Real.sqrt z.im) : ℂ) ^ 2 = (z.im : ℂ) := by
    exact_mod_cast Real.sq_sqrt z.im_pos.le
  have row (j : Fin 2) : (z.toSL2R * spin a) 1 j = (1 / √z.im) * (spin a) 1 j := by
    change (z.toSL2R.val * (spin a).val) 1 j = _
    simp [UpperHalfPlane.toSL2R, Matrix.mul_apply, Fin.sum_univ_two]
  change 1 / (((z.toSL2R * spin a) 1 0 : ℂ) * Complex.I +
    ((z.toSL2R * spin a) 1 1 : ℂ)) ^ 2 = _
  rw [row, row]
  push_cast
  rw [mul_assoc, ← mul_add, spin_denom]
  field_simp [nonzero, Circle.coe_ne_zero]
  exact hs

/-- Every unit tangent frame is reached. In the metric |dz| / Im(z), the
Euclidean representative of a unit tangent at z has norm Im(z). -/
theorem every_unit_frame (z : ℍ) (v : ℂ) (unit : ‖v‖ = z.im) :
    ∃ g : SL(2, ℝ), g • UpperHalfPlane.I = z ∧ frameDerivative g UpperHalfPlane.I = v := by
  let t : Circle := ⟨v / (z.im : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [unit, Real.norm_eq_abs, abs_of_pos z.im_pos, z.im_pos.ne'])⟩
  obtain ⟨a, ha⟩ := (Circle.isQuotientCoveringMap_npow 2).surjective t⁻¹
  change a ^ 2 = t⁻¹ at ha
  have ha' : (a : ℂ) ^ 2 = (t : ℂ)⁻¹ := by
    simpa only [Circle.coe_pow, Circle.coe_inv] using congrArg (fun w : Circle => (w : ℂ)) ha
  refine ⟨z.toSL2R * spin a, (place_frame z a).1, ?_⟩
  rw [(place_frame z a).2, ha', div_inv_eq_mul]
  change (z.im : ℂ) * (v / z.im) = v
  field_simp [z.im_pos.ne']

end RicciFlow.Geometrization.TriangleOrbifold

#print axioms RicciFlow.Geometrization.TriangleOrbifold.rim_lift_count
#print axioms RicciFlow.Geometrization.TriangleOrbifold.three_rim_lifts_per_vertex
#print axioms RicciFlow.Geometrization.TriangleOrbifold.triangle_cover_euler
#print axioms RicciFlow.Geometrization.TriangleOrbifold.no_torus_cell_count
#print axioms RicciFlow.Geometrization.TriangleOrbifold.frame_derivative_eq
#print axioms RicciFlow.Geometrization.TriangleOrbifold.frame_stabilizer
#print axioms RicciFlow.Geometrization.TriangleOrbifold.every_unit_frame
