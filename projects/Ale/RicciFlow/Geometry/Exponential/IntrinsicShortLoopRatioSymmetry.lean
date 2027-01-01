/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopSizeReverse
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopInverseLaws

/-! # Symmetry of actual weighted inverse-product size

The two difference products `a⁻¹*b` and `b⁻¹*a` are actual inverses within
the explicit chart budget. Identifying one with the exact radial reverse
of the other gives equality of their sizes for every weight parameter.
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

/-- Actual inverse-product size is symmetric under swapping the two loops.
The factor-three budget covers every inverse and reassociation, and the equality
holds for all size parameters, including the independent translation weights. -/
theorem intrinsicShortLoopSize_inverse_mul_symm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ y : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ y v w, G.inner y (e y v) (e y w) = inner ℝ v w)
    (hmetric : ∀ y ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner y v w = intrinsicFrameMetric g hEnorm p y v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hrad : ∀ y w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • y)
      (fun s => e (s • y) w) univ t = 0)
    (a b ai bi : IntrinsicShortLoop g hEnorm p R)
    (hai : ‖(ai : E)‖ = ‖(a : E)‖) (hbi : ‖(bi : E)‖ = ‖(b : E)‖)
    (ha : intrinsicShortLoopDeck g hEnorm p hloc a ai = 0)
    (hb : intrinsicShortLoopDeck g hEnorm p hloc bi b = 0)
    (hab : ‖(ai : E)‖ + ‖(b : E)‖ < R) (hba : ‖(bi : E)‖ + ‖(a : E)‖ < R)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    ∀ K : ℝ,
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K
        (intrinsicShortLoopMul g hEnorm p hloc ai b hab) =
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K
        (intrinsicShortLoopMul g hEnorm p hloc bi a hba) := by
  let c := intrinsicShortLoopMul g hEnorm p hloc ai b hab
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    simpa only [hai] using intrinsicShortLoopMul_norm_le g hEnorm p hloc ai b hab
  obtain ⟨ci, hci, hrci, hcci, _⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc c (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  have hprod : intrinsicShortLoopMul g hEnorm p hloc bi a hba = ci :=
    intrinsicShortLoopMul_inverse g hEnorm p hloc ai b a bi ci
      hai.symm.le hbi.le (by rw [hai]; exact hci.le.trans hcn) ha hb hab hcci
      (by rwa [hai])
  intro K
  rw [hprod]
  exact (intrinsicShortLoopSize_of_reverse
    g hEnorm p hloc G e he ho hmetric he0 hrad c ci hrci K).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
