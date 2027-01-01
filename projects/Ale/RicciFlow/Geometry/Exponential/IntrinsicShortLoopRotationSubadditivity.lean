/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationEstimate

/-! # Subadditivity of actual rotation deviation

Actual product rotation has deviation at most the two input deviations plus
the proved two-length curvature error. This is the rotation bootstrap for a
length-controlled product output.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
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

/-- Actual product rotation is subadditive up to its true two-length
curvature defect. Forward holonomy retains its chronological anti-order. -/
theorem norm_intrinsicShortLoopRotation_mul_sub_id_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let δ := fun z => ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
    δ c ≤ δ a + δ b + 108 * K * ‖(a : E)‖ * ‖(b : E)‖ := by
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun z => ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  have hcomp : ‖(A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ ≤ δ a + δ b := by
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    change ‖A b (A a v) - v‖ ≤ _
    calc
      _ ≤ ‖A b (A a v) - A b v‖ + ‖A b v - v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖A a v - v‖ + ‖A b v - v‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
      _ ≤ δ a * ‖v‖ + δ b * ‖v‖ := add_le_add
        (((A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm v)
        (((A b).toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm v)
      _ = _ := (add_mul _ _ _).symm
  have herr := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab hbudget
  have htri := norm_sub_le_norm_sub_add_norm_sub (A c).toContinuousLinearMap
    ((A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap)
    (ContinuousLinearMap.id ℝ E)
  change δ c ≤ _
  exact htri.trans ((add_le_add herr hcomp).trans_eq (by ring))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
