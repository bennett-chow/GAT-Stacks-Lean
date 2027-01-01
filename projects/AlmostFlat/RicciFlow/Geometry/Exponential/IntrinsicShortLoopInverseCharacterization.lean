/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopSizeReverse
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverse
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopInverseLaws

/-! # Actual inverse endpoints are radial reversals

A valid same-length right inverse is identified with the constructed exact
radial reverse by local inverse uniqueness. Hence actual rotation is inverted
and every weighted size is preserved, without assuming a reverse-path identity.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)

/-- A same-length actual inverse endpoint agrees with the radial reversal
throughout the complete geodesic, by bounded local inverse uniqueness. -/
theorem intrinsicShortLoop_reverse_of_inverse
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hn : ‖(b : E)‖ = ‖(a : E)‖)
    (hinv : intrinsicShortLoopDeck g hEnorm p hloc a b = 0)
    (hbudget : 3 * ‖(a : E)‖ < R) :
    ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (b : E)) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (a : E)) := by
  obtain ⟨c, hc, hrev, _, hca⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc a (by linarith [norm_nonneg (a : E)])
  have heq : c = b := intrinsicShortLoop_inverse_eq g hEnorm p hloc a b c hinv hca (by
    rw [hc, hn]
    linarith)
  rwa [heq] at hrev

/-- Actual same-length inverse endpoints have exactly inverse forward holonomy. -/
theorem intrinsicShortLoopRotation_of_inverse
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hrad : ∀ y w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • y)
      (fun s => e (s • y) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hn : ‖(b : E)‖ = ‖(a : E)‖)
    (hinv : intrinsicShortLoopDeck g hEnorm p hloc a b = 0)
    (hbudget : 3 * ‖(a : E)‖ < R) :
    intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b =
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).symm :=
  intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad a b
    (intrinsicShortLoop_reverse_of_inverse g hEnorm p hloc a b hn hinv hbudget)

/-- Every rotation-and-scaled-length size is invariant under an actual inverse
endpoint; the parameter need not be the geometric curvature bound. -/
theorem intrinsicShortLoopSize_of_inverse
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hrad : ∀ y w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • y)
      (fun s => e (s • y) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hn : ‖(b : E)‖ = ‖(a : E)‖)
    (hinv : intrinsicShortLoopDeck g hEnorm p hloc a b = 0)
    (hbudget : 3 * ‖(a : E)‖ < R) (K : ℝ) :
    intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K b =
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K a :=
  intrinsicShortLoopSize_of_reverse g hEnorm p hloc G e he ho hmetric he0 hrad a b
    (intrinsicShortLoop_reverse_of_inverse g hEnorm p hloc a b hn hinv hbudget) K

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
