/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.Basic
import DifferentialGeometry.Geometry.Exponential.Variation.Smoothness
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-! # Reversing the full geodesic segment on the tangent bundle -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Reverse a unit-time geodesic by negating its terminal velocity. -/
def reverseGeodesic (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (u : TangentBundle I M) : TangentBundle I M :=
  let z := intrinsicVelocityLift g hg u.proj u.snd 1
  ⟨z.proj, -z.snd⟩

/-- Reversal exchanges both endpoints, for every geodesic, not just a minimizing one. -/
theorem diagExp_reverseGeodesic
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (u : TangentBundle I M) :
    diagExp g hg (reverseGeodesic g hg u) = (diagExp g hg u).swap := by
  apply Prod.ext
  · rfl
  · change intrinsicGeodesic g hg
      (intrinsicVelocityLift g hg u.proj u.snd 1).proj
      (-(intrinsicVelocityLift g hg u.proj u.snd 1).snd) 1 = u.proj
    rw [intrinsicGeo_reverse]
    simpa only [sub_self] using intrinsicGeodesic_zero g hg u.proj u.snd

/-- Reversing twice returns the same tangent vector, including its base point. -/
theorem reverseGeodesic_involutive
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) :
    Function.Involutive (reverseGeodesic g hg) := by
  intro u
  have hb := congrArg Prod.snd (diagExp_reverseGeodesic g hg u)
  have hv := intrinsicGeo_rev_velocity g hg u.proj u.snd
  apply TotalSpace.ext
  · exact hb
  · apply heq_of_eq
    change (-(intrinsicVelocityLift g hg
      (reverseGeodesic g hg u).proj (reverseGeodesic g hg u).snd 1).snd : E) = (u.snd : E)
    have hv' : ((intrinsicVelocityLift g hg
        (reverseGeodesic g hg u).proj (reverseGeodesic g hg u).snd 1).snd : E) = -(u.snd : E) :=
      hv
    exact (congrArg (fun v : E => -v) hv').trans (neg_neg (u.snd : E))

/-- Reversal preserves the actual squared metric speed. -/
theorem reverseGeodesic_energy
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (u : TangentBundle I M) :
    g.inner (reverseGeodesic g hg u).proj
      (reverseGeodesic g hg u).snd (reverseGeodesic g hg u).snd =
      g.inner u.proj u.snd u.snd := by
  let z := intrinsicVelocityLift g hg u.proj u.snd 1
  change g.inner z.proj (-z.snd) (-z.snd) = g.inner u.proj u.snd u.snd
  simp only [map_neg, neg_apply, neg_neg]
  exact intrinsicGeodesic_speedSq_eq g hg u.proj u.snd 1

end RicciFlow.Geometry.Exponential
