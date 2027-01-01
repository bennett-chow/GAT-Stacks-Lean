/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationClasses
import RicciFlow.Geometry.Exponential.IntrinsicFiberCount
import RicciFlow.Geometry.LieGroup.Orthogonal.SeparatedCard
import Mathlib.Data.Quot

/-! # Dimension-bounded actual rotation classes

The actual half-radius fiber is finite. One actual loop is selected from each
proved rotation class, and distinct classes have separated orthogonal rotations.
The fixed dimension-only approximation count therefore bounds the quotient.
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

/-- The quotient by actual rotation classes is finite with a bound selected
before the geometry. The bound is the existing compact orthogonal approximation
count at the fixed class-separation threshold 3/4000. -/
theorem intrinsicShortLoopRotationClasses_finite_card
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
    {ρ θ : ℝ} (hρ : 0 < ρ) (hbudget : 3 * ρ < R) (hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2)
    (hgap : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < θ)
    (hθsmall : θ ≤ 1 / 4000) :
    let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
      G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
    Finite (Quotient S) ∧ Nat.card (Quotient S) <
      LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000) := by
  classical
  let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
  let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
  let Q := Quotient S
  have hf := (finite_intrinsicFramedExp_fiber_ball g hEnorm p p
    (show ρ / 2 < R by linarith) hloc).preimage
      (f := fun a : IntrinsicShortLoop g hEnorm p R => (a : E))
      Subtype.val_injective.injOn
  have hT : {a : IntrinsicShortLoop g hEnorm p R | ‖(a : E)‖ < ρ / 2}.Finite := by
    apply hf.subset
    intro a ha
    change ‖(a : E)‖ < ρ / 2 at ha
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using ha, a.property.2⟩
  let : Fintype T := hT.fintype
  let : Fintype Q := Fintype.ofFinite Q
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let U : Q → E ≃ₗᵢ[ℝ] E := fun q => A q.out.val
  have hCLM (V : E ≃ₗᵢ[ℝ] E) :
      V.toContinuousLinearMap = V.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext v
    rfl
  have hsep : ∀ q r : Q, q ≠ r → (3 / 4000 : ℝ) ≤
      ‖(U q).toContinuousLinearEquiv.toContinuousLinearMap -
        (U r).toContinuousLinearEquiv.toContinuousLinearMap‖ := by
    intro q r hne
    by_contra hnot
    have hclose := lt_of_not_ge hnot
    apply hne
    apply Quotient.out_equiv_out.mp
    change ‖(A q.out.val).toContinuousLinearMap - (A r.out.val).toContinuousLinearMap‖ < _
    simpa only [hCLM] using hclose
  have hcard := LinearIsometryEquiv.card_lt_nestedApproximationCount_of_separated
    (Module.finrank ℝ E) (show (0 : ℝ) < 3 / 4000 by norm_num)
    E (stdOrthonormalBasis ℝ E).repr U hsep
  exact ⟨inferInstance, by simpa only [Nat.card_eq_fintype_card] using hcard⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
