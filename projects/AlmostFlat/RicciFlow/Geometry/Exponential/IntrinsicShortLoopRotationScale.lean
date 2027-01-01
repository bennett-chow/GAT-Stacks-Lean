/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationDensity
import RicciFlow.Geometry.LieGroup.Orthogonal.NestedApproximation

/-! # A common scale with actual almost-translational loop density

A uniform compactness bound for nested orthogonal sets is applied to the actual
rotations of actual loops. At one index, every larger-scale rotation is close
to a smaller-scale rotation. Correcting the dense loop by its shorter partner
produces the same scale's almost-translational density for all admissible vectors.
The bound on the number of scales is obtained from the dimension-only orthogonal
compactness theorem; no finite class group or rotational-gap conclusion is used.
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

/-- One bounded index in any increasing sequence of admissible radii gives
actual almost-translational loops near every vector in its inner radial ball.
The index bound in the conclusion depends only on dimension and accuracy. -/
theorem exists_intrinsicShortLoop_rotation_scale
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
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D)
    (hdist : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D) :
    ∀ ρ : ℕ → ℝ, Monotone ρ → D < ρ 0 →
      (∀ i < LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) ε,
        3 * (ρ (i + 1) + ρ i) < R) →
      ∃ i < LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) ε,
        ∀ v : E, ‖v‖ + D < ρ (i + 1) →
        ∃ c : IntrinsicShortLoop g hEnorm p R,
          ‖(c : E)‖ ≤ ‖v‖ + D + ρ i ∧ ‖(c : E) - v‖ ≤ 2 * (D + ρ i) ∧
          ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric c).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E‖ ≤ ε + 108 * K * ρ (i + 1) * ρ i := by
  intro ρ hρ hρ0 hbudget
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let S : ℕ → Set (E ≃ₗᵢ[ℝ] E) := fun j => A '' {a | ‖(a : E)‖ < ρ j}
  have hS : Monotone S := by
    intro j k hjk B hB
    obtain ⟨a, ha, rfl⟩ := hB
    exact ⟨a, ha.trans_le (hρ hjk), rfl⟩
  obtain ⟨i, hi, hnear⟩ := LinearIsometryEquiv.nested_opNorm_approximation
    (Module.finrank ℝ E) hε E (stdOrthonormalBasis ℝ E).repr S hS
  refine ⟨i, hi, ?_⟩
  intro v hv
  apply exists_intrinsicShortLoop_smallRotation_near g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric hrad hcomp (hD.trans (hρ0.le.trans (hρ (Nat.zero_le i)))) hD
    (hbudget i hi) ?_ hv (hdist _)
  intro a ha
  obtain ⟨B, ⟨b, hb, rfl⟩, hAB⟩ := hnear (A a) (mem_image_of_mem A ha)
  refine ⟨b, hb, ?_⟩
  have hmaps (L : E ≃ₗᵢ[ℝ] E) :
      L.toContinuousLinearMap = L.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext w
    rfl
  change ‖(A a).toContinuousLinearMap - (A b).toContinuousLinearMap‖ ≤ ε
  rw [hmaps, hmaps]
  exact hAB.le

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
