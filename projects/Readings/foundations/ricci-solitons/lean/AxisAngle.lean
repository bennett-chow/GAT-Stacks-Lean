/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import RicciFlow.Geometry.Metric.FixedPointFlow

/-! # A logarithm of any rotation in dimension three

Find a fixed line by taking determinants. On its orthogonal complement use
the oriented plane rotation theorem. The resulting quarter turn, extended by
zero, gives a skew generator even for a half turn.
-/

noncomputable section

open Module Submodule
open scoped RealInnerProductSpace

namespace RicciFlow.Geometry.AxisAngle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem det_adjoint (T : Module.End ℝ V) :
    LinearMap.det (LinearMap.adjoint T) = LinearMap.det T := by
  let b := stdOrthonormalBasis ℝ V
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
    LinearMap.det_toMatrix, star_trivial]

-- BEGIN READER fixed_axis
theorem fixed_axis (dim : finrank ℝ V = 3) (Q : V ≃ₗᵢ[ℝ] V)
    (det : LinearMap.det Q.toLinearMap = 1) : ∃ a : V, a ≠ 0 ∧ Q a = a := by
  let T := Q.toLinearMap - 1
  have eq : LinearMap.adjoint T * Q.toLinearMap = (-1 : ℝ) • T := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [Module.End.mul_apply, LinearMap.adjoint_inner_left]
    change ⟪Q x, Q y - y⟫ = ⟪(-1 : ℝ) • (Q x - x), y⟫
    rw [inner_sub_right, Q.inner_map_map, real_inner_smul_left, inner_sub_left]
    ring
  have h := congrArg LinearMap.det eq
  rw [map_mul, det_adjoint, det, LinearMap.det_smul, dim] at h
  have hz : LinearMap.det T = 0 := by linarith
  obtain ⟨a, ha, ne⟩ := exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
  exact ⟨a, ne, sub_eq_zero.mp (show Q a - a = 0 from ha)⟩
-- END READER fixed_axis

private theorem restrict_plane (Q : V ≃ₗᵢ[ℝ] V)
    (det : LinearMap.det Q.toLinearMap = 1) (L : Submodule ℝ V)
    (fixed : ∀ x ∈ L, Q x = x) :
    ∃ R : Lᗮ ≃ₗᵢ[ℝ] Lᗮ, LinearMap.det R.toLinearMap = 1 ∧ ∀ x : Lᗮ, ↑(R x) = Q x := by
  have stable (x : Lᗮ) : Q x ∈ Lᗮ := by
    apply (L.mem_orthogonal _).mpr
    intro y hy
    calc
      ⟪y, Q x⟫ = ⟪Q y, Q x⟫ := by rw [fixed y hy]
      _ = 0 := (Q.inner_map_map y x).trans ((L.mem_orthogonal _).mp x.property y hy)
  let T := (Q.toLinearMap.comp Lᗮ.subtype).codRestrict Lᗮ stable
  let R := (T.isometryOfInner fun x y => Q.inner_map_map x y).toLinearIsometryEquiv rfl
  refine ⟨R, ?_, fun _ => rfl⟩
  let e := L.prodEquivOfIsCompl Lᗮ L.isCompl_orthogonal
  let A := LinearMap.prodMap (1 : Module.End ℝ L) R.toLinearMap
  have block : Q.toLinearMap = e.toLinearMap.comp (A.comp e.symm.toLinearMap) := by
    ext x
    obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    change Q (↑u + ↑w) = (u : V) + Q w
    rw [map_add, fixed u u.property]
  rw [block, LinearMap.det_conj, LinearMap.det_prodMap, map_one, one_mul] at det
  exact det

-- BEGIN READER axis_angle
theorem axis_angle (dim : finrank ℝ V = 3) (Q : V ≃ₗᵢ[ℝ] V)
    (det : LinearMap.det Q.toLinearMap = 1) :
    ∃ (a : V) (θ : ℝ) (J : Module.End ℝ V), a ≠ 0 ∧ Q a = a ∧ J a = 0 ∧
      (∀ x y, ⟪J x, y⟫ + ⟪J y, x⟫ = 0) ∧
      ∀ w, ⟪a, w⟫ = 0 → J (J w) = -w ∧
        Q w = Real.cos θ • w + Real.sin θ • J w := by
  obtain ⟨a, ne, fix⟩ := fixed_axis dim Q det
  let L := ℝ ∙ a
  let P := Lᗮ
  have line (x : V) (hx : x ∈ L) : Q x = x := by
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, fix]
  obtain ⟨R, hR, agree⟩ := restrict_plane Q det L line
  have two : finrank ℝ P = 2 := by
    have h := L.finrank_add_finrank_orthogonal
    rw [show finrank ℝ L = 1 from finrank_span_singleton ne, dim] at h
    exact Nat.add_left_cancel (h.trans (show 3 = 1 + 2 from rfl))
  let : Fact (finrank ℝ P = 2) := ⟨two⟩
  let o := (finBasisOfFinrankEq ℝ P two).orientation
  obtain ⟨α, eq⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos
    (f := R) (by rw [show LinearMap.det R.toLinearMap = 1 from hR]; norm_num)
  let j := o.rightAngleRotation
  let p := P.orthogonalProjectionOnto
  let J := P.subtype.comp (j.toLinearMap.comp p.toLinearMap)
  have onP (w : P) : J w = (j w : V) := by
    change (j (P.orthogonalProjectionOnto w) : V) = _
    rw [orthogonalProjectionOnto_mem_subspace_eq_self]
  refine ⟨a, α.toReal, J, ne, fix, ?_, ?_, ?_⟩
  · have ha : a ∈ Pᗮ := by
      rw [show P = Lᗮ from rfl, orthogonal_orthogonal]
      exact mem_span_singleton_self a
    change (j (P.orthogonalProjectionOnto a) : V) = 0
    rw [orthogonalProjectionOnto_apply_of_mem_orthogonal ha, map_zero]
    rfl
  · intro x y
    rw [real_inner_comm x (J y)]
    change ⟪(j (p x) : V), y⟫ + ⟪x, (j (p y) : V)⟫ = 0
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left,
      ← inner_orthogonalProjectionOnto_eq_of_mem_right]
    change ⟪o.rightAngleRotation (p x), p y⟫ + ⟪p x, o.rightAngleRotation (p y)⟫ = 0
    rw [o.inner_rightAngleRotation_left, o.inner_rightAngleRotation_right, add_neg_cancel]
  · intro w hw
    let u : P := ⟨w, mem_orthogonal_singleton_iff_inner_right.mpr hw⟩
    change J (J u) = -(u : V) ∧ Q u = Real.cos α.toReal • (u : V) + Real.sin α.toReal • J u
    rw [onP, onP, ← agree u, eq, o.rotation_apply]
    rw [Real.Angle.cos_toReal, Real.Angle.sin_toReal]
    exact ⟨congrArg P.subtype (o.rightAngleRotation_rightAngleRotation u), rfl⟩
-- END READER axis_angle

-- BEGIN READER exp_on_plane
theorem exp_on_plane (J : Module.End ℝ V) (u w : V)
    (axis : J u = 0) (plane : J (J w) = -w) (θ : ℝ) :
    NormedSpace.exp (θ • LinearMap.toContinuousLinearMap J) (u + w) =
      u + (Real.cos θ • w + Real.sin θ • J w) := by
  let X := fun s : ℝ => u + (Real.cos s • w + Real.sin s • J w)
  have ode (s : ℝ) : HasDerivAt X (LinearMap.toContinuousLinearMap J (X s)) s := by
    have h := (hasDerivAt_const s u).add (((Real.hasDerivAt_cos s).smul_const w).add
      ((Real.hasDerivAt_sin s).smul_const (J w)))
    have eval : LinearMap.toContinuousLinearMap J (X s) =
        0 + (-Real.sin s • w + Real.cos s • J w) := by
      change J (u + (Real.cos s • w + Real.sin s • J w)) = _
      rw [map_add, axis, map_add, map_smul, map_smul, plane, smul_neg, neg_smul,
        add_comm (Real.cos s • J w)]
    rw [eval]
    exact h
  have sol := FixedPointFlow.linear_solution (LinearMap.toContinuousLinearMap J) ode θ
  rw [show X 0 = u + w by simp [X]] at sol
  exact sol.symm
-- END READER exp_on_plane

-- BEGIN READER exists_skew_exp
theorem exists_skew_exp (dim : finrank ℝ V = 3) (Q : Module.End ℝ V)
    (iso : ∀ x y, ⟪Q x, Q y⟫ = ⟪x, y⟫) (det : LinearMap.det Q = 1) :
    ∃ A : Module.End ℝ V, (∀ x y, ⟪A x, y⟫ + ⟪A y, x⟫ = 0) ∧
      NormedSpace.exp (LinearMap.toContinuousLinearMap A) =
        LinearMap.toContinuousLinearMap Q := by
  let R := (Q.isometryOfInner iso).toLinearIsometryEquiv rfl
  obtain ⟨a, θ, J, _, fix, zero, skew, turn⟩ := axis_angle dim R det
  refine ⟨θ • J, ?_, ?_⟩
  · intro x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_left,
      ← mul_add, skew, mul_zero]
  · ext x
    let L := ℝ ∙ a
    let u := L.starProjection x
    have hu : u ∈ L := L.starProjection_apply_mem x
    have line : R u = u ∧ J u = 0 := by
      obtain ⟨c, h⟩ := mem_span_singleton.mp hu
      rw [← h, map_smul, map_smul, fix, zero, smul_zero]
      exact ⟨rfl, rfl⟩
    let w := x - u
    have hw : ⟪a, w⟫ = 0 :=
      mem_orthogonal_singleton_iff_inner_right.mp (L.sub_starProjection_mem_orthogonal x)
    obtain ⟨square, angle⟩ := turn w hw
    change NormedSpace.exp (θ • LinearMap.toContinuousLinearMap J) x = R x
    have split : u + w = x := by dsimp [w]; abel
    rw [← split, exp_on_plane J u w line.2 square, map_add, line.1, angle]
-- END READER exists_skew_exp

end RicciFlow.Geometry.AxisAngle
