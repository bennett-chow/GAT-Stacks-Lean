/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Metric.Basic

/-! # Metric agreement on a smooth regular neighborhood

A complete auxiliary metric may differ away from this neighborhood. Gradient,
Hessian, Laplacian and Ricci agree at every point in it by restriction to the
same open submanifold.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
noncomputable section
namespace BryantBlueprint.SphericalEnd
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
local notation "J" => 𝓘(ℝ, E)

set_option maxHeartbeats 600000 in
-- The four restrictions compare tangent fibers on two different base manifolds.
/-- Agreement of all operators used for the drift Laplacian and radial pinching
on a fixed open set where the two metric forms coincide. -/
theorem operators_eq_on_open_metric_agreement (g G : SmoothRiemannianMetric J M)
    {W : Set M} (hW : IsOpen W) (he : ∀ x ∈ W, G.inner x = g.inner x)
    (f : C^∞⟮J, M; ℝ⟯) {x : M} (hx : x ∈ W) :
    gradFun G f x = gradFun g f x ∧
    (∀ v w, hessFun G f x v w = hessFun g f x v w) ∧
    laplacian (LeviCivita G) G f x = laplacian (LeviCivita g) g f x ∧
    ∀ v w, ricciTensor G x v w = ricciTensor g x v w := by
  let U : TopologicalSpace.Opens M := ⟨W,hW⟩
  let y : U := ⟨x,hx⟩
  have hrest : G.restrictOpen U = g.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    change G.inner p.val v w = g.inner p.val v w
    rw [he _ p.2]
  have hD := f.contMDiff.mdifferentiableAt (by simp) (x := x)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← gradFun_restrictOpen G U f y hD, ← gradFun_restrictOpen g U f y hD,hrest]
  · intro v w
    have h₁ := hessFun_restrictOpen_of_contMDiff G U f f.contMDiff y v w
    have h₂ := hessFun_restrictOpen_of_contMDiff g U f f.contMDiff y v w
    rw [hrest] at h₁
    have hv := mfderiv_subtype_val_apply (I := J) U y v
    have hw := mfderiv_subtype_val_apply (I := J) U y w
    rw [hv,hw] at h₁ h₂
    exact h₁.symm.trans h₂
  · rw [← laplacian_restrictOpen G U f f.contMDiff y,
      ← laplacian_restrictOpen g U f f.contMDiff y,hrest]
  · intro v w
    have h₁ := DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen G U y v w
    have h₂ := DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen g U y v w
    rw [hrest] at h₁
    have hv := mfderiv_subtype_val_apply (I := J) U y v
    have hw := mfderiv_subtype_val_apply (I := J) U y w
    rw [hv,hw] at h₁ h₂
    exact h₁.symm.trans h₂

end BryantBlueprint.SphericalEnd
