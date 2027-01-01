/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import HarmonicMaps.Analysis.FiniteDimensional.MetricQuadraticNormBound

/-! # Local Hessian bounds on the covariant gradient

The identity error is controlled in the actual metric norm, with constant one.
-/
noncomputable section
open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A quadratic bound for the Hessian error gives the same operator bound for
the covariant gradient, using only smoothness on a neighborhood of the point. -/
theorem norm_covDeriv_grad_sub_le_of_hessian_bound
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hx : x ∈ U)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ C * g.inner x v v)
    (v : TangentSpace I x) :
    let W := (LeviCivita g).toFun (fun z => gradFun g f z) x v - v
    Real.sqrt (g.inner x W W) ≤ C * Real.sqrt (g.inner x v v) := by
  let D := (Tensor0SBundle.tangentMetricData (I := I) g x).metric
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    ((LeviCivita g).toFun (fun z => gradFun g f z) x).toLinearMap - LinearMap.id
  have hread (a b : TangentSpace I x) :
      D.inner (T a) b = hessFun g f x a b - g.inner x a b := by
    change g.inner x ((LeviCivita g).toFun (fun z => gradFun g f z) x a - a) b = _
    rw [map_sub]
    change g.inner x ((LeviCivita g).toFun (fun z => gradFun g f z) x a) b - _ = _
    rw [← hessFun_eq_cov_local g hU hf hx a b]
    rfl
  have hsymm (a b : TangentSpace I x) : hessFun g f x a b = hessFun g f x b a := by
    obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
    rw [← hessFun_congr g hFf]
    exact hessFun_symm_of_boundaryless g hF x a b
  have hT : D.IsSymmetric T := by
    intro a b
    rw [D.inner_comm a (T b), hread, hread, hsymm a b, g.symm x a b]
  have h := D.sqrt_inner_map_le_of_abs_inner_self_le T hT hC
    (fun a => by rw [hread]; exact hbound a) v
  exact h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Two Hessians close to the metric give a bound on the difference of their
covariant gradients on the intersection of their original smooth domains. -/
theorem norm_covDeriv_grad_difference_le_of_hessian_bounds
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U W : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hxU : x ∈ U)
    (hW : IsOpen W) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h W) (hxW : x ∈ W)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ C * g.inner x v v)
    (hhb : ∀ v : TangentSpace I x,
      |hessFun g h x v v - g.inner x v v| ≤ D * g.inner x v v)
    (v : TangentSpace I x) :
    let Z := (LeviCivita g).toFun (fun z => gradFun g f z) x v -
      (LeviCivita g).toFun (fun z => gradFun g h z) x v
    Real.sqrt (g.inner x Z Z) ≤ (C + D) * Real.sqrt (g.inner x v v) := by
  let A := (LeviCivita g).toFun (fun z => gradFun g f z) x v - v
  let B := (LeviCivita g).toFun (fun z => gradFun g h z) x v - v
  have hf' : Real.sqrt (g.inner x A A) ≤ C * Real.sqrt (g.inner x v v) :=
    norm_covDeriv_grad_sub_le_of_hessian_bound g hU hf hxU hC hfb v
  have hh' : Real.sqrt (g.inner x B B) ≤ D * Real.sqrt (g.inner x v v) :=
    norm_covDeriv_grad_sub_le_of_hessian_bound g hW hh hxW hD hhb v
  have heq : (LeviCivita g).toFun (fun z => gradFun g f z) x v -
      (LeviCivita g).toFun (fun z => gradFun g h z) x v = A + (-B) := by
    dsimp only [A, B]
    abel
  dsimp only
  rw [heq]
  have htri := sqrt_inner_add_le g x A (-B)
  simp only [map_neg, neg_apply, neg_neg] at htri
  exact htri.trans ((add_le_add hf' hh').trans_eq (by ring))

end DifferentialGeometry.Geometry.Riemannian
end
