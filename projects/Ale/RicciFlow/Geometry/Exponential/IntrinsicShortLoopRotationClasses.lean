/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationDifference

/-! # Actual rotation classes of short loops

On the half-radius loop set, the fixed rotation-distance threshold is an
actual equivalence relation. Transitivity follows from the geometric rotation
gap applied to actual differences; it is not imposed on an arbitrary cluster.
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

/-- Rotation-close half-radius loops have improved rotation distance by
applying the actual gap to their actual short difference. -/
theorem norm_intrinsicShortLoopRotation_sub_lt_of_close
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
    {ρ θ : ℝ} (hbudget : 3 * ρ < R) (hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2)
    (hgap : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < θ)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (ha : ‖(a : E)‖ < ρ / 2) (hb : ‖(b : E)‖ < ρ / 2)
    (hclose : ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap‖ <
      3 / 4000) :
    ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap‖ <
      θ + 27 * K * ρ ^ 2 := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  have hρ : 0 < ρ := by linarith [norm_nonneg (a : E)]
  obtain ⟨bi, _, _, _, hab, hcn, hcδ, hdiff⟩ := exists_intrinsicShortLoop_rotation_difference
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b (by linarith)
  let c := intrinsicShortLoopMul g hEnorm p hloc a bi hab
  have herr : 108 * K * ‖(a : E)‖ * ‖(b : E)‖ ≤ 27 * K * ρ ^ 2 := by
    calc
      _ ≤ 108 * K * (ρ / 2) * (ρ / 2) := by gcongr
      _ = _ := by ring
  have hsmall : ‖(A c).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < 1 / 1000 := by
    change ‖(A c).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ _ at hcδ
    change ‖(A a).toContinuousLinearMap - (A b).toContinuousLinearMap‖ < _ at hclose
    nlinarith
  have hcgood := hgap c (by change ‖(c : E)‖ ≤ _ at hcn; linarith) hsmall
  change ‖(A a).toContinuousLinearMap - (A b).toContinuousLinearMap‖ ≤ _ at hdiff
  exact hdiff.trans_lt (by linarith)

/-- Canonical actual rotation classes on half-radius short loops. The fixed
threshold is 3/4000, while each class has the much smaller diameter controlled
by theta and the actual curvature-radius error. No group law is asserted. -/
def intrinsicShortLoopRotationSetoid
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
    {ρ θ : ℝ} (hbudget : 3 * ρ < R) (hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2)
    (hgap : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < θ)
    (hθsmall : θ ≤ 1 / 4000) :
    Setoid {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2} where
  r a b :=
    ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val).toContinuousLinearMap -
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b.val).toContinuousLinearMap‖ <
      3 / 4000
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      simp only [sub_self, norm_zero]
      norm_num
    · intro a b h
      rwa [norm_sub_rev]
    · intro a b c hab hbc
      have h1 := norm_intrinsicShortLoopRotation_sub_lt_of_close
        g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad hbudget hKρ hgap
        a.val b.val a.property b.property hab
      have h2 := norm_intrinsicShortLoopRotation_sub_lt_of_close
        g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad hbudget hKρ hgap
        b.val c.val b.property c.property hbc
      have hh := norm_sub_le_norm_sub_add_norm_sub
        (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val).toContinuousLinearMap
        (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b.val).toContinuousLinearMap
        (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric c.val).toContinuousLinearMap
      nlinarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
