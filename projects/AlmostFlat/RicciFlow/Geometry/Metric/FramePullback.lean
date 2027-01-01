/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.LocalDiffeomorph.TangentLift
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # Actual orthonormal frames lifted through a local diffeomorphism

The frame along the map is given by a linear equivalence and actual smooth
sections. The inverse differential constructs a full smooth frame for the
actual pullback metric. No ambient norm is substituted for either metric.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E F W H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- An actual smooth orthonormal frame along a local diffeomorphism lifts to
an actual full smooth orthonormal frame of its pullback metric. The projection
identity ties every returned frame vector to the given frame. -/
theorem exists_orthonormal_frame_localPullMetric
    (g : SmoothRiemannianMetric J N) {f : M → N}
    (hf : IsLocalDiffeomorph I J ∞ f)
    (a : ∀ x : M, W ≃ₗ[ℝ] TangentSpace J (f x))
    (ha : ∀ w, ContMDiff I J.tangent ∞
      (fun x => (⟨f x, a x w⟩ : TangentBundle J N)))
    (hinner : ∀ x v w, g.inner (f x) (a x v) (a x w) = inner ℝ v w) :
    ∃ e : ∀ x : M, W ≃L[ℝ] TangentSpace I x,
      (∀ w, ContMDiff I I.tangent ∞ (fun x => (⟨x, e x w⟩ : TangentBundle I M))) ∧
      (∀ x v w, (localPullMetric g f hf).inner x (e x v) (e x w) = inner ℝ v w) ∧
      ∀ x w, mfderiv I J f x (e x w) = a x w := by
  let e (x : M) : W ≃L[ℝ] TangentSpace I x :=
    ((a x).trans
      (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv).toContinuousLinearEquiv
  have hproj (x : M) (w : W) : mfderiv I J f x (e x w) = a x w :=
    (hf.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply (a x w)
  refine ⟨e, ?_, ?_, hproj⟩
  · intro w
    exact hf.contMDiff_inverse_mfderiv_field (fun x => a x w) (ha w)
  · intro x v w
    rw [localPullMetric_inner, hproj, hproj]
    exact hinner x v w

end DifferentialGeometry
