/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LocalTensorTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual

/-! # Vector drift equations on a local isometric sheet -/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantLaw
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace E₄ N] [IsManifold I₄ ∞ N] [T2Space N]
  (g : SmoothRiemannianMetric I₄ M) (h : SmoothRiemannianMetric I₄ N) (F : M → N)
  (hF : IsLocalDiffeomorph I₄ I₄ ∞ F)
  (hmetric : ∀ y (u v : TangentSpace I₄ y), g.inner y u v =
    h.inner (F y) (mfderiv I₄ I₄ F y u) (mfderiv I₄ I₄ F y v))
local notation "SV" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯
local notation "TV" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : N → Type _)⟯

/-- The true smooth pullback of a tangent section by a local diffeomorphism. -/
def pullTangent (Y : TV) : SV :=
  ⟨VectorField.mpullback I₄ I₄ F Y, Y.contMDiff.mpullback_vectorField hF.contMDiff
    (fun x => (hF x).isInvertible_mfderiv (by simp)) (by simp)⟩

omit [T2Space M] [T2Space N] in
@[simp] theorem mfderiv_pullTangent (Y : TV) (x : M) :
    mfderiv I₄ I₄ F x (pullTangent F hF Y x) = Y (F x) := by
  have hi := (hF x).isInvertible_mfderiv (by simp)
  change mfderiv I₄ I₄ F x ((mfderiv I₄ I₄ F x).inverse (Y (F x))) = _
  exact (hi.inverse_apply_eq.mp rfl).symm

include hF hmetric in
/-- The covariant drift Laplacian is intertwined by the *actual differential*
of a local isometry, including finite orbifold sheets away from their centers. -/
theorem local_isometry_weightedVector (p : C^∞⟮I₄, M; ℝ⟯) (q : C^∞⟮I₄, N; ℝ⟯)
    (hp : ∀ x, p x = q (F x)) (U : SV) (W : TV) (hUW : ∀ x, mfderiv I₄ I₄ F x (U x) = W (F x))
    (x : M) : mfderiv I₄ I₄ F x (weightedVectorLaplacian g p U x) =
      weightedVectorLaplacian h q W (F x) := by
  let A := metricDualOneForm g U
  let B := metricDualOneForm h W
  have hAB (y : M) (v : Fin 1 → TangentSpace I₄ y) :
      A y v = B (F y) (fun i => mfderiv I₄ I₄ F y (v i)) := by
    have he : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    rw [he]
    change metricDualOneForm g U y (fun _ => _) = metricDualOneForm h W (F y) (fun _ => _)
    rw [metricDualOneForm_apply, metricDualOneForm_apply, hmetric, hUW]
  apply (metricFlatEquiv h (F x)).injective
  ext u
  obtain ⟨v, hv⟩ := ((hF x).mfderivToContinuousLinearEquiv (by simp)).surjective u
  have hv' : mfderiv I₄ I₄ F x v = u := hv
  rw [metricFlatEquiv_apply, metricFlatEquiv_apply, ← hv', ← hmetric]
  have H := local_isometry_weightedRough g h F hF hmetric A B hAB p q hp x (fun _ => v)
  exact (weightedRoughLaplacian_metricDualOneForm g p U x v).symm.trans
    (H.trans (weightedRoughLaplacian_metricDualOneForm h q W (F x) _))

end BryantLaw
