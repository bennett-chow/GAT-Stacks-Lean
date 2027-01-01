/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClassGroup

/-! # Actual separated approximate rotations of the finite quotient

The finite group has a section by actual short loops. The rotations of that
section are separated, approximate every loop in its class, and have a genuine
curvature-controlled reversed multiplicative defect. They therefore give an
almost homomorphism on the opposite group.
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

/-- The actual rotation quotient has uniformly short representatives whose
rotations are separated and approximate every loop in their class. The actual
group law has reversed multiplicative defect less than `θ + 29 K ρ²`. -/
theorem exists_intrinsicShortLoop_rotation_class_approximation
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
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hbudget : 3 * ρ < R) (hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2)
    (hgap : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < θ)
    (hθsmall : θ ≤ 1 / 4000) {D : ℝ} (hD : 0 < D)
    (hdist : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D)
    (hsize : 128 *
      (LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000) : ℝ) * D ≤ ρ)
    :
    let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
      G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
    let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
    let Q := Quotient S
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ∃ group : Group Q,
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
      ∃ rep : Q → T,
        (∀ x, Quotient.mk S (rep x) = x) ∧
        (∀ x, ‖((rep x).val : E)‖ < ρ / 8) ∧
        (∀ a : T, ‖(A a.val).toContinuousLinearMap -
          (A (rep (Quotient.mk S a)).val).toContinuousLinearMap‖ < θ + 27 * K * ρ ^ 2) ∧
        (∀ x y : Q, x ≠ y → (3 / 4000 : ℝ) ≤
          ‖(A (rep x).val).toContinuousLinearMap - (A (rep y).val).toContinuousLinearMap‖) ∧
        (∀ x y : Q,
          ‖(A (rep (group.mul x y)).val).toContinuousLinearMap -
            (A (rep y).val).toContinuousLinearMap.comp
              (A (rep x).val).toContinuousLinearMap‖ < θ + 29 * K * ρ ^ 2) := by
  classical
  let W := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000)
  change 128 * (W : ℝ) * D ≤ ρ at hsize
  let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
  let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
  let Q := Quotient S
  let q : T → Q := Quotient.mk S
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  obtain ⟨group, hone, hmul⟩ := exists_intrinsicShortLoopRotationGroup
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hcomp hrad
    hρ hbudget hKρ hgap hθsmall hD hdist hsize
  have hrep (x : Q) : ∃ a : T, q a = x ∧ ‖(a.val : E)‖ < ρ / 8 := by
    obtain ⟨a, han, hahalf, har⟩ := exists_intrinsicShortLoop_short_rotation_representative
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hcomp hrad
      hρ hbudget hKρ hgap hθsmall hD hdist hsize x.out.val x.out.property
    refine ⟨⟨a, hahalf⟩, ?_, ?_⟩
    · apply Eq.trans _ (Quotient.out_eq x)
      apply Quotient.sound
      exact S.symm har
    · change ‖(a : E)‖ < 10 * (W : ℝ) * D at han
      have hWD : 0 ≤ (W : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD.le
      nlinarith
  choose rep hrepq hrepn using hrep
  have hnear (a : T) : ‖(A a.val).toContinuousLinearMap -
      (A (rep (q a)).val).toContinuousLinearMap‖ < θ + 27 * K * ρ ^ 2 :=
    norm_intrinsicShortLoopRotation_sub_lt_of_close
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad hbudget hKρ hgap
      a.val (rep (q a)).val a.property (rep (q a)).property
      (Quotient.exact (hrepq (q a)).symm)
  refine ⟨group, hone, hmul, rep, hrepq, hrepn, hnear, ?_, ?_⟩
  · intro x y hne
    by_contra hnot
    have hrel : S.r (rep x) (rep y) := lt_of_not_ge hnot
    exact hne ((hrepq x).symm.trans ((Quotient.sound hrel).trans (hrepq y)))
  · intro x y
    let a := (rep x).val
    let b := (rep y).val
    have ha : ‖(a : E)‖ < ρ / 8 := hrepn x
    have hb : ‖(b : E)‖ < ρ / 8 := hrepn y
    have hab : ‖(a : E)‖ + ‖(b : E)‖ < R := by linarith
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
      intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
    let c' : T := ⟨c, by linarith⟩
    have hcq : q c' = group.mul x y := by
      have hh := hmul (rep x) (rep y) (by linarith)
      change group.mul (q (rep x)) (q (rep y)) = q c' at hh
      rw [hrepq, hrepq] at hh
      exact hh.symm
    have hclose := hnear c'
    rw [hcq] at hclose
    have hp := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab (by linarith)
    change ‖(A c).toContinuousLinearMap -
      (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ ≤ _ at hp
    have hprod : ‖(a : E)‖ * ‖(b : E)‖ ≤ (ρ / 8) * (ρ / 8) := by gcongr
    have herr : 108 * K * ‖(a : E)‖ * ‖(b : E)‖ ≤ 2 * K * ρ ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 108 * K by positivity)
      nlinarith [sq_nonneg ρ]
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (A (rep (group.mul x y)).val).toContinuousLinearMap (A c).toContinuousLinearMap
      ((A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap)
    rw [norm_sub_rev] at hclose
    change ‖(A (rep (group.mul x y)).val).toContinuousLinearMap -
      (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ < _
    nlinarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
