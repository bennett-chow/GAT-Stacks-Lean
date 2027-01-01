/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # Descending the soliton equation at the image of a regular chart

This is the pointwise form of the local pullback descent argument of Ziyang Qin.
Different charts can supply the preimages at different target points.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- A metric-preserving local diffeomorphism transports the complete two-tensor
equation with a common potential to every target tangent plane above its image. -/
theorem soliton_equation_at_local_image {g : SmoothRiemannianMetric I M}
    {h : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; ℝ⟯} {k : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hk : gradientRicciSoliton g k σ) {φ : M → N} (hφ : IsLocalDiffeomorph I J ∞ φ)
    (hm : localPullMetric h φ hφ = g) (hf : ∀ y, k y = f (φ y)) (x : M)
    (v w : TangentSpace J (φ x)) :
    ricciTensor h (φ x) v w + hessFun h f (φ x) v w = (σ/2) * h.inner (φ x) v w := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hsur : Function.Surjective (mfderiv I J φ x) :=
    ((hφ x).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨v,rfl⟩ := hsur v
  obtain ⟨w,rfl⟩ := hsur w
  have he := hk x v w
  rw [← hm,show (k : M → ℝ) = f ∘ φ from funext hf,ricciTensor_localPull,
    hessFun_localPull,localPullMetric_inner] at he
  exact he

end BryantBlueprint.SphericalEnd
