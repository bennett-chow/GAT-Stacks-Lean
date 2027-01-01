/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedShrinkerOnDenseSlice
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # The full soliton tensor on a metric model from its dense open regular overlap -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ M] [IsManifold (𝓡 d) ∞ N] [T2Space M] [T2Space N]
local notation "𝓙" => 𝓡 d

set_option maxHeartbeats 1000000 in
-- The restricted Ricci and Hessian tensors compare tangent spaces at the subtype and ambient point.
set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of the extended potential and the soliton equation on the dense
isometric regular overlap give the full tensor equation throughout the metric model. -/
theorem gradientRicciSoliton_from_dense_isometric_open_overlap
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric 𝓙 M) (h : SmoothRiemannianMetric 𝓙 N)
    (F : C^∞⟮𝓙, M; ℝ⟯) (f : C^∞⟮𝓙, N; ℝ⟯) (τ : ℝ)
    (sol : gradientRicciSoliton h f (1 / τ))
    (U : Opens M) [SigmaCompactSpace U] (dense : Dense (U : Set M))
    (k : U → N) (hk : IsLocalDiffeomorph 𝓙 𝓙 ∞ k)
    (pull : localPullMetric h k hk = g.restrictOpen U)
    (same : ∀ x : U, F x.val = f (k x)) :
    gradientRicciSoliton g F (1 / τ) := by
  have atU := gradientRicciSoliton_localPullMetric sol hk
  have agree : (f : N → ℝ) ∘ k = fun x : U => F x.val :=
    funext fun x => (same x).symm
  apply gradientRicciSoliton_of_dense_tensor_equation g F τ dense
  intro x hx
  let y : U := ⟨x,hx⟩
  refine sub_eq_zero.mp ((tensor0S_eq_zero_iff_vec2 (I := 𝓙) _).mpr ?_)
  intro v w
  rw [Tensor0SSpace.sub_apply,Tensor0SSpace.add_apply,Tensor0SSpace.smul_apply,
    metricRicciAt_apply_eq_ricciTensor,hessTensorAt_apply,metricTensor0S_apply,smul_eq_mul,
    sub_eq_zero]
  change ricciTensor g x v w + hessFun g F x v w = (1 / (2 * τ)) * g.inner x v w
  have eqn := atU y v w
  change ricciTensor (localPullMetric h k hk) y v w +
    hessFun (localPullMetric h k hk) ((f : N → ℝ) ∘ k) y v w =
    (1 / τ / 2) * (localPullMetric h k hk).inner y v w at eqn
  rw [pull,agree] at eqn
  have ric := Curvature.ricciTensor_restrictOpen (I := 𝓙) g U y v w
  have hess := hessFun_restrictOpen_of_contMDiff g U F F.contMDiff y v w
  simpa only [ric,hess,mfderiv_subtype_val_apply,SmoothRiemannianMetric.restrictOpen_inner,
    show 1 / τ / 2 = 1 / (2 * τ) by ring] using eqn

end RicciFlow.VolumeDichotomy
