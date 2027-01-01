/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.MetricExtension

/-! # Metric extensions in intrinsic exponential coordinates

Completeness identifies the intrinsic and maximal-geodesic exponential maps
globally. This transfers the pinned radial distance and escape estimates to
the actual intrinsic pullback metric, without assuming exponential injectivity.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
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

/-- On a complete manifold the two actual framed exponential maps agree
everywhere, not merely on an injectivity neighborhood. -/
theorem intrinsicFramedExp_eq_framedExpMap
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M) :
    intrinsicFramedExp g hEnorm p = framedExpMap g p := by
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  funext z
  rw [intrinsicFrame_apply, framedExpMap_apply, expMap_eq_expMapIntrinsic g hEnorm p]

private theorem extension_metric_identity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      G.inner z v w = intrinsicFrameMetric g hEnorm p z v w) :
    ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      G.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w) := by
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  intro z hz v w
  exact ((hmetric z hz v w).trans (intrinsicFrameMetric_apply g hEnorm p z v w)).trans
    (congrArg (fun F : E → M => g.inner (F z)
      (mfderiv 𝓘(ℝ, E) I F z v) (mfderiv 𝓘(ℝ, E) I F z w))
      (intrinsicFramedExp_eq_framedExpMap g hEnorm p))

/-- Radial distance in any extension is at most the actual launch norm. -/
theorem riemannianEDistOf_zero_le_norm_of_intrinsic_extension
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      G.inner z v w = intrinsicFrameMetric g hEnorm p z v w)
    {z : E} (hz : ‖z‖ ≤ B) :
    riemannianEDistOf G (0 : E) z ≤ ENNReal.ofReal ‖z‖ := by
  exact riemannianEDistOf_zero_le_norm_of_pullback_extension g p G
    (by rw [expDomain_eq_univ_of_completeSpace g hEnorm p]; exact mapsTo_univ _ _)
    (extension_metric_identity g hEnorm p G hmetric) hz

/-- Joining through the origin gives an intrinsic two-point distance bound. -/
theorem riemannianEDistOf_le_norm_add_norm_of_intrinsic_extension
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      G.inner z v w = intrinsicFrameMetric g hEnorm p z v w)
    {x y : E} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    riemannianEDistOf G x y ≤ ENNReal.ofReal (‖x‖ + ‖y‖) := by
  exact riemannianEDistOf_le_norm_add_norm_of_pullback_extension g p G
    (by rw [expDomain_eq_univ_of_completeSpace g hEnorm p]; exact mapsTo_univ _ _)
    (extension_metric_identity g hEnorm p G hmetric) hx hy

/-- A curve shorter than the radial escape budget stays in the controlled ball.
Length is computed in the actual extension metric. -/
theorem mapsTo_ball_of_pathELength_lt_of_intrinsic_extension
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B a b : ℝ}
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      G.inner z v w = intrinsicFrameMetric g hEnorm p z v w)
    {γ : ℝ → E} (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hlen : let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
        ⟨G.toRiemannianMetric⟩
      Manifold.pathELength 𝓘(ℝ, E) γ a b < ENNReal.ofReal (B - ‖γ a‖)) :
    MapsTo γ (Icc a b) (Metric.ball (0 : E) B) := by
  exact mapsTo_ball_of_pathELength_lt_of_pullback_extension g p G
    (by rw [expDomain_eq_univ_of_completeSpace g hEnorm p]; exact mapsTo_univ _ _)
    (extension_metric_identity g hEnorm p G hmetric) hab hγ hlen

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
