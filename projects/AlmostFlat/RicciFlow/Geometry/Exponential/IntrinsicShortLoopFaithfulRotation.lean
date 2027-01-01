/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClassApproximation
import RicciFlow.Geometry.LieGroup.Orthogonal.IsometryHomStability

/-! # Faithful finite rotations correcting actual short-loop classes

A uniform stability threshold is selected before all geometric inputs.
Actual rotation classes then form a genuine finite group, whose opposite has
a faithful orthogonal representation approximating every half-radius loop.
The opposite is essential: actual geometric products have reversed holonomy
composition order.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
universe u v w
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A dimension-and-accuracy threshold corrects actual loop rotations to a
faithful representation of the opposite finite rotation-class group. The
actual identity and controlled-sum multiplication formulas are retained. -/
theorem exists_uniform_intrinsicShortLoop_faithful_rotation (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0,
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (_ : Module.finrank ℝ E = n)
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
      (_ : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
      (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
        (fun s => e (s • x) w) univ t = 0)
      {ρ θ : ℝ} (hρ : 0 < ρ) (hbudget : 3 * ρ < R) (hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2)
      (hgap : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
        ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
        ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E‖ < θ)
      (hθsmall : θ ≤ 1 / 4000) {D : ℝ} (_ : 0 < D)
      (_ : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D)
      (_ : 128 *
        (LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000) : ℝ) * D ≤ ρ),
      θ + 29 * K * ρ ^ 2 < ε →
    let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
      G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
    let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
    let Q := Quotient S
    ∃ group : Group Q, letI : Group Q := group;
      group.one = Quotient.mk S
        (⟨intrinsicShortLoopUnit g hEnorm p (by linarith), by
          change ‖(0 : E)‖ < ρ / 2
          rw [norm_zero]
          positivity⟩ : T) ∧
      (∀ a b : T, ∀ hab : ‖(a.val : E)‖ + ‖(b.val : E)‖ < ρ / 2,
        group.mul (Quotient.mk S a) (Quotient.mk S b) = Quotient.mk S
          (⟨intrinsicShortLoopMul g hEnorm p hloc a.val b.val (by linarith),
            (intrinsicShortLoopMul_norm_le g hEnorm p hloc a.val b.val
              (by linarith)).trans_lt hab⟩ : T)) ∧
      ∃ j : Qᵐᵒᵖ →* (E ≃ₗᵢ[ℝ] E), Function.Injective j ∧
        ∀ a : T,
          ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val).toContinuousLinearMap -
            (j (MulOpposite.op (Quotient.mk S a))).toContinuousLinearMap‖ <
              δ + θ + 27 * K * ρ ^ 2 := by
  obtain ⟨ε, hε, hstability⟩ := LinearIsometryEquiv.exists_uniform_near_isometryHom.{u, u}
    n (LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)) hδ
    (show (0 : ℝ) < 3 / 4000 by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ _ _ _ hn
    g hEnorm K hK hsec p R hR hloc G e he ho hframe hmetric hcomp hrad
    ρ θ hρ hbudget hKρ hgap hθsmall D hD hdist hsize hsmall
  subst n
  let W := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000)
  let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
  let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
  let Q := Quotient S
  let q : T → Q := Quotient.mk S
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  obtain ⟨group, hone, hmul, rep, hrepq, _, hnear, hsep, hdef⟩ :=
    exists_intrinsicShortLoop_rotation_class_approximation
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hcomp hrad
      hρ hbudget hKρ hgap hθsmall hD hdist hsize
  let : Group Q := group
  obtain ⟨hfinite, hcard⟩ := intrinsicShortLoopRotationClasses_finite_card
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad
    hρ hbudget hKρ hgap hθsmall
  let : Finite Q := hfinite
  let : Finite Qᵐᵒᵖ := Finite.of_equiv Q MulOpposite.opEquiv
  have hcardop : Nat.card Qᵐᵒᵖ ≤ W := by
    rw [← Nat.card_congr (MulOpposite.opEquiv : Q ≃ Qᵐᵒᵖ)]
    exact hcard.le
  let f : Qᵐᵒᵖ → E ≃ₗᵢ[ℝ] E := fun x => A (rep x.unop).val
  have hs : ∀ x y : Qᵐᵒᵖ, x ≠ y → (3 / 4000 : ℝ) ≤
      ‖(f x).toContinuousLinearEquiv.toContinuousLinearMap -
        (f y).toContinuousLinearEquiv.toContinuousLinearMap‖ := by
    intro x y hxy
    exact hsep x.unop y.unop (fun hh => hxy (MulOpposite.unop_injective hh))
  have hd : ∀ x y : Qᵐᵒᵖ,
      ‖(f (x * y)).toContinuousLinearEquiv.toContinuousLinearMap -
        (f x * f y).toContinuousLinearEquiv.toContinuousLinearMap‖ < ε := by
    intro x y
    have hh := (hdef y.unop x.unop).trans hsmall
    exact hh
  obtain ⟨j, hinj, hj⟩ := hstability E (stdOrthonormalBasis ℝ E).repr
    Qᵐᵒᵖ hcardop f hs hd
  refine ⟨group, hone, hmul, j, hinj, ?_⟩
  intro a
  have hja := hj (MulOpposite.op (q a))
  have hna := hnear a
  have ht := norm_sub_le_norm_sub_add_norm_sub (A a.val).toContinuousLinearMap
    (A (rep (q a)).val).toContinuousLinearMap
    (j (MulOpposite.op (q a))).toContinuousLinearMap
  change ‖(A (rep (q a)).val).toContinuousLinearMap -
    (j (MulOpposite.op (q a))).toContinuousLinearMap‖ < δ at hja
  change ‖(A a.val).toContinuousLinearMap -
    (j (MulOpposite.op (q a))).toContinuousLinearMap‖ < _
  linarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
