/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

/-! # The two unit two-spheres as an Einstein product

These are pointwise identities on the product of the actual round metrics.
The two tilt angles rotate orthonormal frame vectors at the selected point. -/

noncomputable section

namespace RicciFlow.EinsteinSphereProduct

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

abbrev SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

noncomputable abbrev sphereMetric : SmoothRiemannianMetric (𝓡 2) SphereTwo :=
  roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

noncomputable abbrev productMetric : SmoothRiemannianMetric ((𝓡 2).prod (𝓡 2))
    (SphereTwo × SphereTwo) := sphereMetric.prod sphereMetric

private theorem sphere_ricci (x : SphereTwo) (v w : TangentSpace (𝓡 2) x) :
    ricciTensor sphereMetric x v w = sphereMetric.inner x v w := by
  have h := roundMetric_ricciTensor (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x v w
  norm_num at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The actual product is Einstein with coefficient one in every pair of directions. -/
theorem product_ricci_is_metric (p : SphereTwo × SphereTwo)
    (u v : TangentSpace ((𝓡 2).prod (𝓡 2)) p) :
    ricciTensor productMetric p u v = productMetric.inner p u v := by
  rw [productMetric, ricciTensor_productMetric, SmoothRiemannianMetric.prod_inner]
  rw [sphere_ricci, sphere_ricci]
-- End of product_ricci_is_metric

/-- The trace is four everywhere on the metric product of these two unit spheres. -/
theorem product_scalar_four (p : SphereTwo × SphereTwo) : metricScalarAt productMetric p = 4 := by
  have hs (x : SphereTwo) : metricScalarAt sphereMetric x = 2 := by
    obtain ⟨e, he⟩ := exists_orthonormal_basis sphereMetric x
    rw [metricScalarAt_eq_orthonormal_trace sphereMetric x e he]
    have hd : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := finrank_euclideanSpace_fin
    simp only [sphere_ricci, he, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact_mod_cast hd
  rw [productMetric, metricScalarAt_productMetric, hs, hs]
  norm_num
-- End of product_scalar_four

set_option backward.isDefEq.respectTransparency false in
/-- The curvature numerator of any product plane is the sum of the squared areas
of its projections to the two unit round factors. -/
theorem two_projected_areas (p : SphereTwo × SphereTwo)
    (u v : TangentSpace ((𝓡 2).prod (𝓡 2)) p) :
    metricRm04StandardAt productMetric p u v v u =
      (sphereMetric.inner p.1 u.1 u.1 * sphereMetric.inner p.1 v.1 v.1 -
        (sphereMetric.inner p.1 u.1 v.1) ^ 2) +
      (sphereMetric.inner p.2 u.2 u.2 * sphereMetric.inner p.2 v.2 v.2 -
        (sphereMetric.inner p.2 u.2 v.2) ^ 2) := by
  calc
    _ = metricRm04StandardAt sphereMetric p.1 u.1 v.1 v.1 u.1 +
        metricRm04StandardAt sphereMetric p.2 u.2 v.2 v.2 u.2 := by
      rw [productMetric, rm04_eq_inner_riem, riemannOp_productMetric,
        SmoothRiemannianMetric.prod_inner, rm04_eq_inner_riem, rm04_eq_inner_riem]
    _ = _ := by simp only [sphereMetric, roundMetric_sec_value, pow_two]
-- End of two_projected_areas

set_option backward.isDefEq.respectTransparency false in
/-- The exact sectional curvature, with no denominator remaining, for the two
independently rotated tangent directions of Figure 2.6. -/
theorem tilted_product_section (p : SphereTwo × SphereTwo)
    (a b : TangentSpace (𝓡 2) p.1) (c d : TangentSpace (𝓡 2) p.2)
    (ha : sphereMetric.inner p.1 a a = 1) (hb : sphereMetric.inner p.1 b b = 1)
    (hab : sphereMetric.inner p.1 a b = 0)
    (hc : sphereMetric.inner p.2 c c = 1) (hd : sphereMetric.inner p.2 d d = 1)
    (hcd : sphereMetric.inner p.2 c d = 0) (α β : ℝ) :
    let u : TangentSpace ((𝓡 2).prod (𝓡 2)) p := (Real.cos α • a, Real.sin α • c)
    let v : TangentSpace ((𝓡 2).prod (𝓡 2)) p := (Real.cos β • b, Real.sin β • d)
    sectionalCurvature productMetric p u v =
      (Real.cos α * Real.cos β) ^ 2 + (Real.sin α * Real.sin β) ^ 2 := by
  dsimp only
  rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal]
  · rw [two_projected_areas]
    simp [map_smul, smul_apply, smul_eq_mul, ha, hb, hc, hd, hab, hcd]
    ring
  · simp [productMetric, SmoothRiemannianMetric.prod_inner, map_smul, smul_apply, smul_eq_mul,
      ha, hc, ← sq, Real.cos_sq_add_sin_sq]
  · simp [productMetric, SmoothRiemannianMetric.prod_inner, map_smul, smul_apply, smul_eq_mul,
      hb, hd, ← sq, Real.cos_sq_add_sin_sq]
  · simp [productMetric, SmoothRiemannianMetric.prod_inner, map_smul, smul_apply, smul_eq_mul,
      hab, hcd]
-- End of tilted_product_section

end RicciFlow.EinsteinSphereProduct
