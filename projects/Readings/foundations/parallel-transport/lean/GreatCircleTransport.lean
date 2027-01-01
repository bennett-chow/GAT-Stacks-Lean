/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Round.GreatCircle
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Endpoint

/-!
# Parallel transport along a great circle of the unit round sphere

The ambient Levi-Civita derivative is tangential projection of the ordinary
derivative. A great-circle transport rotates the component in the great-circle
plane at unit speed and fixes the perpendicular component.
-/

noncomputable section

open Bundle Set Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace GreatCircleTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Projection
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- For a smooth curve and a field differentiable at its marked point,
the ambient representative of the covariant derivative of the restriction
is the tangential projection of its ordinary derivative along the curve. -/
theorem dIncl_covDerivAlong_restrict (γ : ℝ → sphere (0 : E) 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ)
    (Y : ∀ x : sphere (0 : E) 1, TangentSpace (𝓡 n) x) (t : ℝ)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (Y x)) (γ t)) :
    dIncl (n := n) (γ t)
        (covDerivAlong (roundMetric (n := n)) γ (fun s => Y (γ s)) t) =
      (((ℝ ∙ (γ t : E))ᗮ).orthogonalProjectionOnto
        (deriv (fun s => dIncl (n := n) (γ s) (Y (γ s))) t) : E) := by
  rw [covDerivAlong_restrict_eq_leviCivita _ _ _ _ hγ hY]
  change dIncl (n := n) (γ t) (Curvature.metricCov _ Y (γ t) _) = _
  rw [← projConn_eq_metricCov hY, dIncl_projConn]
  congr 2
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓘(ℝ, E))
    (g := dInclField (n := n) Y) (f := γ) (x := t)
    (dInclField_mdifferentiableAt hY) (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hcomp
  exact hcomp.symm

end Projection

/-- Ambient transport of an arbitrary tangent vector along an orthonormal arc. -/
def arcVector (p q v : E) (t : ℝ) : E :=
  ⟪q, v⟫ • (-Real.sin t • p + Real.cos t • q) + (v - ⟪q, v⟫ • q)

@[simp] theorem arcVector_zero (p q v : E) : arcVector p q v 0 = v := by
  simp [arcVector]

/-- At the first quarter-turn the initially longitudinal direction has become
the negative starting point. -/
theorem arcVector_quarter (p q v : E) :
    arcVector p q v (Real.pi / 2) = v - ⟪q, v⟫ • (p + q) := by
  simp only [arcVector, Real.sin_pi_div_two, Real.cos_pi_div_two, neg_one_smul,
    zero_smul, add_zero, smul_neg, smul_add]
  abel

/-- The ambient derivative of the displayed transported vector is radial. -/
theorem hasDerivAt_arcVector (p q v : E) (t : ℝ) :
    HasDerivAt (arcVector p q v) (-⟪q, v⟫ • (Real.cos t • p + Real.sin t • q)) t := by
  have h := ((((Real.hasDerivAt_sin t).neg.smul_const p).add
    ((Real.hasDerivAt_cos t).smul_const q)).const_smul ⟪q, v⟫).add_const (v - ⟪q, v⟫ • q)
  rw [show -⟪q, v⟫ • (Real.cos t • p + Real.sin t • q) =
    ⟪q, v⟫ • (-Real.cos t • p + -Real.sin t • q) by module]
  exact h

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private abbrev SmoothField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (finrank ℝ E = n + 1)] :=
  Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯

/-- A smooth tangent field extending the projection of a fixed ambient vector. -/
private def heightGradient (w : E) : SmoothField E n :=
  ⟨gradFun (roundMetric (n := n)) (innerCoordFun (n := n) w),
    gradFun_contMDiff_total_section _ (innerCoordFun (n := n) w).contMDiff⟩

private theorem dIncl_heightGradient (w : E) (x : sphere (0 : E) 1) :
    dIncl (n := n) x (heightGradient (n := n) w x) = w - ⟪x.val, w⟫ • x.val := by
  let P := (ℝ ∙ x.val)ᗮ
  let u := P.orthogonalProjectionOnto w
  let z := (dInclEquiv (n := n) x).symm u
  have hz : dIncl (n := n) x z = (u : E) := by
    change (((dInclEquiv (n := n) x) z) : E) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hgrad : z = heightGradient (n := n) w x := by
    apply gradFun_unique
    intro a
    rw [roundMetric_inner, hz, mfderiv_innerCoordFun]
    change ⟪(u : E), ((dInclEquiv (n := n) x a) : E)⟫ = _
    exact P.inner_orthogonalProjectionOnto_eq_of_mem_right (dInclEquiv (n := n) x a) w
  rw [← hgrad, hz, Submodule.coe_orthogonalProjectionOnto_apply]
  have h := (ℝ ∙ x.val).starProjection_add_starProjection_orthogonal w
  rw [Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere x) w] at h
  exact eq_sub_of_add_eq (add_comm _ _ |>.trans h)

/-- A smooth ambiently described tangent field whose restriction is the desired arc field. -/
private def arcExtension (p q v : E) : SmoothField E n :=
  ⟪q, v⟫ • ((innerCoordFun (n := n) p) • heightGradient (n := n) q -
    (innerCoordFun (n := n) q) • heightGradient (n := n) p) +
    heightGradient (n := n) (v - ⟪q, v⟫ • q)

private theorem arcExtension_along (p : sphere (0 : E) 1) (q v : E)
    (hq : ‖q‖ = 1) (hpq : ⟪p.val, q⟫ = 0) (hpv : ⟪p.val, v⟫ = 0) (t : ℝ) :
    dIncl (n := n) (greatCircle p q hq hpq t)
      (arcExtension (n := n) p.val q v (greatCircle p q hq hpq t)) = arcVector p.val q v t := by
  let x := greatCircle p q hq hpq t
  have hqp : ⟪q, p.val⟫ = 0 := (real_inner_comm _ _).trans hpq
  have hpx : ⟪p.val, x.val⟫ = Real.cos t := by simp [x, inner_add_right, real_inner_smul_right, hpq]
  have hqx : ⟪q, x.val⟫ = Real.sin t := by simp [x, inner_add_right, real_inner_smul_right, hqp, hq]
  have hw : ⟪x.val, v - ⟪q, v⟫ • q⟫ = 0 := by
    simp [x, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hpv, hpq, hq]
    ring
  have hxp := (real_inner_comm p.val x.val).trans hpx
  have hxq := (real_inner_comm q x.val).trans hqx
  change dIncl (n := n) x (⟪q, v⟫ • (⟪p.val, x.val⟫ • heightGradient (n := n) q x -
    ⟪q, x.val⟫ • heightGradient (n := n) p.val x) +
    heightGradient (n := n) (v - ⟪q, v⟫ • q) x) = _
  simp only [map_add, map_smul, map_sub, dIncl_heightGradient, hw, zero_smul, sub_zero,
    hpx, hqx, hxp, hxq]
  unfold arcVector
  module

/-- Levi-Civita parallel transport for any positive time on a unit great circle,
expressed in the ambient vector space. -/
theorem parallelTransport_greatCircle (p : sphere (0 : E) 1) (q : E)
    (hq : ‖q‖ = 1) (hpq : ⟪p.val, q⟫ = 0) {L : ℝ} (hL : 0 < L)
    (v : TangentSpace (𝓡 n) (greatCircle p q hq hpq 0)) :
    dIncl (n := n) (greatCircle p q hq hpq L)
      (parallelTransportLinearMapOnIcc (roundMetric (n := n)) (greatCircle p q hq hpq)
        ((greatCircle_smooth (n := n) p q hq hpq).of_le (by simp)) hL v) =
      arcVector p.val q (dIncl (n := n) (greatCircle p q hq hpq 0) v) L := by
  let γ := greatCircle p q hq hpq
  let g := roundMetric (E := E) (n := n)
  let u := dIncl (n := n) (γ 0) v
  let Y := arcExtension (n := n) p.val q u
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := greatCircle_smooth (n := n) p q hq hpq
  have hγ₂ := hγ.of_le (show (2 : ℕ∞) ≤ (∞ : ℕ∞ω) by simp)
  have hpu : ⟪p.val, u⟫ = 0 := by
    have hm : u ∈ (ℝ ∙ (γ 0 : E))ᗮ := (dInclEquiv (n := n) (γ 0) v).property
    simpa [γ] using Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm
  have he (t : ℝ) : dIncl (n := n) (γ t) (Y (γ t)) = arcVector p.val q u t :=
    arcExtension_along p q u hq hpq hpu t
  have hpara (t : ℝ) : covDerivAlong g γ (fun s => Y (γ s)) t = 0 := by
    apply injective_mvfderiv_subtypeVal_sphere
    change dIncl (n := n) (γ t) (covDerivAlong g γ (fun s => Y (γ s)) t) = dIncl (n := n) (γ t) 0
    rw [dIncl_covDerivAlong_restrict γ hγ _ t (Y.contMDiff.mdifferentiableAt (by simp)),
      (funext he : (fun s => dIncl (n := n) (γ s) (Y (γ s))) = arcVector p.val q u),
      (hasDerivAt_arcVector p.val q u t).deriv]
    change (↑(((ℝ ∙ (γ t : E))ᗮ).orthogonalProjectionOnto (-⟪q, u⟫ • (γ t : E))) : E) = _
    rw [map_smul, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
      smul_zero, Submodule.coe_zero, map_zero]
  have h₀ : v = Y (γ 0) := by
    apply injective_mvfderiv_subtypeVal_sphere
    change u = dIncl (n := n) (γ 0) (Y (γ 0))
    rw [he, arcVector_zero]
  change dIncl (n := n) (γ L) (parallelTransportSectionOnIcc g γ hγ₂ hL v L) = _
  rw [← he]
  congr 1
  apply parallel_transport_unique_of_eq_at_point g γ le_rfl hγ₂ _ _ (lo := 0) (hi := L)
  · intro t ht
    exact parallelTransportSectionOnIcc_differentiableAt g γ hγ₂ hL v ht
  · intro t _
    exact chartRepAt_restrict_differentiableAt (hγ.of_le (by simp)) _
      (Y.contMDiff.of_le (by simp)) t
  · intro t ht
    exact parallelTransportSectionOnIcc_covDerivAlong g γ hγ₂ hL v ht
  · exact fun t _ => hpara t
  · exact ⟨le_rfl, hL.le⟩
  · simpa using h₀
  · exact ⟨hL.le, le_rfl⟩

private def moveTangent {x y : sphere (0 : E) 1} (h : x = y) (v : TangentSpace (𝓡 n) x) :
    TangentSpace (𝓡 n) y := h ▸ v

private theorem dIncl_moveTangent {x y : sphere (0 : E) 1} (h : x = y) (v : TangentSpace (𝓡 n) x) :
    dIncl (n := n) y (moveTangent h v) = dIncl (n := n) x v := by
  subst y
  rfl

private theorem quarter_end (p q : sphere (0 : E) 1) (hpq : ⟪p.val, q.val⟫ = 0) :
    greatCircle p q.val (norm_eq_of_mem_sphere q) hpq (Real.pi / 2) = q := by
  apply Subtype.ext
  simp

/-- Intrinsic Levi-Civita transport from one unit point to an orthogonal unit point,
along their short great-circle arc. -/
def quarterTransport (p q : sphere (0 : E) 1) (hpq : ⟪p.val, q.val⟫ = 0)
    (v : TangentSpace (𝓡 n) p) : TangentSpace (𝓡 n) q :=
  let hq := norm_eq_of_mem_sphere q
  moveTangent (quarter_end p q hpq)
    (parallelTransportLinearMapOnIcc (roundMetric (n := n)) (greatCircle p q.val hq hpq)
      ((greatCircle_smooth (n := n) p q.val hq hpq).of_le (by simp))
      (half_pos Real.pi_pos) (moveTangent (greatCircle_zero p q.val hq hpq).symm v))

/-- The endpoint map in ambient vectors. -/
theorem dIncl_quarterTransport (p q : sphere (0 : E) 1) (hpq : ⟪p.val, q.val⟫ = 0)
    (v : TangentSpace (𝓡 n) p) :
    dIncl (n := n) q (quarterTransport p q hpq v) =
      dIncl (n := n) p v - ⟪q.val, dIncl (n := n) p v⟫ • (p.val + q.val) := by
  unfold quarterTransport
  rw [dIncl_moveTangent, parallelTransport_greatCircle, dIncl_moveTangent, arcVector_quarter]

/-- Holonomy around the three oriented quarter circles through mutually orthogonal
unit points. In the plane spanned by A and B this sends A to B and B to −A. -/
theorem octant_holonomy (N A B : sphere (0 : E) 1)
    (hNA : ⟪N.val, A.val⟫ = 0) (hAB : ⟪A.val, B.val⟫ = 0) (hBN : ⟪B.val, N.val⟫ = 0)
    (v : TangentSpace (𝓡 n) N) :
    dIncl (n := n) N (quarterTransport B N hBN
      (quarterTransport A B hAB (quarterTransport N A hNA v))) =
      dIncl (n := n) N v + ⟪A.val, dIncl (n := n) N v⟫ • (B.val - A.val) -
        ⟪B.val, dIncl (n := n) N v⟫ • (A.val + B.val) := by
  have hNu : ⟪N.val, dIncl (n := n) N v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dInclEquiv (n := n) N v).property
  have hBA : ⟪B.val, A.val⟫ = 0 := (real_inner_comm _ _).trans hAB
  have hNB : ⟪N.val, B.val⟫ = 0 := (real_inner_comm _ _).trans hBN
  have hNN : ⟪N.val, N.val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere N, one_pow]
  rw [dIncl_quarterTransport, dIncl_quarterTransport, dIncl_quarterTransport]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hBN, hBA, hNA, hNB,
    hNu, hNN, add_zero, mul_one, mul_zero, sub_zero, zero_sub]
  module

/-- A positive coordinate axis, regarded as a point of the unit two-sphere. -/
def coordinatePoint (i : Fin 3) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private theorem inner_coordinatePoint (i j : Fin 3) :
    ⟪(coordinatePoint i).val, (coordinatePoint j).val⟫ = if i = j then (1 : ℝ) else 0 := by
  simp only [coordinatePoint, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]

/-- The intrinsic return map for the loop e₃ → e₁ → e₂ → e₃. Lean starts indexing at zero. -/
def coordinateTriangleTransport (v : TangentSpace (𝓡 2) (coordinatePoint 2)) :
    TangentSpace (𝓡 2) (coordinatePoint 2) :=
  quarterTransport (coordinatePoint 1) (coordinatePoint 2) (by norm_num [inner_coordinatePoint])
    (quarterTransport (coordinatePoint 0) (coordinatePoint 1) (by norm_num [inner_coordinatePoint])
      (quarterTransport (coordinatePoint 2) (coordinatePoint 0)
        (by norm_num [inner_coordinatePoint]) v))

/-- At the north pole there is a tangent vector whose ambient value is e₂,
and transporting it around the coordinate triangle returns −e₁. -/
theorem coordinateTriangle_holonomy :
    ∃ v : TangentSpace (𝓡 2) (coordinatePoint 2),
      dIncl (n := 2) (coordinatePoint 2) v = (coordinatePoint 1).val ∧
      dIncl (n := 2) (coordinatePoint 2) (coordinateTriangleTransport v) =
        -(coordinatePoint 0).val := by
  let N := coordinatePoint 2
  let A := coordinatePoint 0
  let B := coordinatePoint 1
  have hNB : ⟪N.val, B.val⟫ = 0 := by norm_num [N, B, inner_coordinatePoint]
  let u : (ℝ ∙ N.val)ᗮ := ⟨B.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hNB⟩
  let v := (dInclEquiv (n := 2) N).symm u
  have hv : dIncl (n := 2) N v = B.val := by
    change ((dInclEquiv (n := 2) N) v).val = u.val
    rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨v, hv, ?_⟩
  unfold coordinateTriangleTransport
  rw [octant_holonomy, hv]
  change B.val + ⟪A.val, B.val⟫ • (B.val - A.val) - ⟪B.val, B.val⟫ • (A.val + B.val) = -A.val
  simp only [A, B, inner_coordinatePoint]
  norm_num

end GreatCircleTransport
