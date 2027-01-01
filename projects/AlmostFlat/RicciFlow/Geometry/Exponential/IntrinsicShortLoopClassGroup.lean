/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClassRepresentatives
import Mathlib.Algebra.Group.MinimalAxioms

/-! # The actual finite rotation-class group

Uniformly short representatives make every required product and reassociation
geometrically meaningful. The constructed group acts on the existing quotient
by the proved rotation relation. Its multiplication agrees with actual short
loop multiplication whenever the sum of the two lengths is less than the
half-radius cutoff.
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

/-- The actual rotation-class quotient admits a group structure compatible
with every actual product whose summed length remains below the half-radius
cutoff. The identity is the actual constant loop class. -/
theorem exists_intrinsicShortLoopRotationGroup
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
    ∃ group : Group (Quotient S),
      group.one = Quotient.mk S
        (⟨intrinsicShortLoopUnit g hEnorm p (by linarith), by
          change ‖(0 : E)‖ < ρ / 2
          rw [norm_zero]
          positivity⟩ : T) ∧
      ∀ a b : T, ∀ hab : ‖(a.val : E)‖ + ‖(b.val : E)‖ < ρ / 2,
        group.mul (Quotient.mk S a) (Quotient.mk S b) = Quotient.mk S
          (⟨intrinsicShortLoopMul g hEnorm p hloc a.val b.val (by linarith),
            (intrinsicShortLoopMul_norm_le g hEnorm p hloc a.val b.val
              (by linarith)).trans_lt hab⟩ : T) := by
  classical
  let W := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000)
  change 128 * (W : ℝ) * D ≤ ρ at hsize
  have hRp : 0 < R := by linarith
  let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
  let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
  let Q := Quotient S
  let q : T → Q := Quotient.mk S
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
  let pmul (a b : T) (hab : ‖(a.val : E)‖ + ‖(b.val : E)‖ < ρ / 2) : T :=
    ⟨intrinsicShortLoopMul g hEnorm p hloc a.val b.val (by linarith),
      (intrinsicShortLoopMul_norm_le g hEnorm p hloc a.val b.val
        (by linarith)).trans_lt hab⟩
  have hpn (a b : T) (hab : ‖(a.val : E)‖ + ‖(b.val : E)‖ < ρ / 2) :
      ‖((pmul a b hab).val : E)‖ ≤ ‖(a.val : E)‖ + ‖(b.val : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a.val b.val (by linarith)
  let mul (x y : Q) : Q := q (pmul (rep x) (rep y) (by linarith [hrepn x, hrepn y]))
  have hmul (a b : T) (hab : ‖(a.val : E)‖ + ‖(b.val : E)‖ < ρ / 2) :
      mul (q a) (q b) = q (pmul a b hab) := by
    apply Quotient.sound
    exact norm_intrinsicShortLoopRotation_products_sub_lt_of_related
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad
      hbudget hKρ hgap hθsmall (rep (q a)).val (rep (q b)).val a.val b.val
      (rep (q a)).property (rep (q b)).property a.property b.property
      (by linarith [hrepn (q a), hrepn (q b)]) (by linarith)
      (Quotient.exact (hrepq (q a))) (Quotient.exact (hrepq (q b)))
  have hassoc (x y z : Q) : mul (mul x y) z = mul x (mul y z) := by
    let a := rep x
    let b := rep y
    let c := rep z
    have ha : ‖(a.val : E)‖ < ρ / 8 := hrepn x
    have hb : ‖(b.val : E)‖ < ρ / 8 := hrepn y
    have hc : ‖(c.val : E)‖ < ρ / 8 := hrepn z
    let ab := pmul a b (by linarith)
    let bc := pmul b c (by linarith)
    have habn : ‖(ab.val : E)‖ ≤ ‖(a.val : E)‖ + ‖(b.val : E)‖ := hpn a b (by linarith)
    have hbcn : ‖(bc.val : E)‖ ≤ ‖(b.val : E)‖ + ‖(c.val : E)‖ := hpn b c (by linarith)
    have hl := hmul ab c (by linarith)
    have hr := hmul a bc (by linarith)
    have heq : pmul ab c (by linarith) = pmul a bc (by linarith) := by
      apply Subtype.ext
      exact intrinsicShortLoopMul_assoc g hEnorm p hloc a.val b.val c.val (by linarith)
    have habq : q ab = mul x y := rfl
    have hbcq : q bc = mul y z := rfl
    have haq : q a = x := hrepq x
    have hcq : q c = z := hrepq z
    rw [habq, hcq] at hl
    rw [haq, hbcq] at hr
    exact hl.trans ((congrArg q heq).trans hr.symm)
  let zero : T := ⟨intrinsicShortLoopUnit g hEnorm p hRp, by
    change ‖(0 : E)‖ < ρ / 2
    rw [norm_zero]
    positivity⟩
  have hzero : ‖(zero.val : E)‖ = 0 := norm_zero
  have hone (x : Q) : mul (q zero) x = x := by
    have hzx : ‖(zero.val : E)‖ + ‖((rep x).val : E)‖ < ρ / 2 := by
      rw [hzero]
      linarith [hrepn x]
    have hp := hmul zero (rep x) hzx
    have hz : pmul zero (rep x) hzx = rep x := by
      apply Subtype.ext
      exact intrinsicShortLoopUnit_mul g hEnorm p hloc hRp (rep x).val
    rw [hz, hrepq x] at hp
    exact hp
  have hinverse (x : Q) : ∃ y : Q, mul y x = q zero := by
    obtain ⟨b, hbn, _, _, hba⟩ := exists_intrinsicShortLoop_inverse_eq_norm
      g hEnorm p hloc (rep x).val (by linarith [hrepn x])
    let b' : T := ⟨b, by rw [hbn]; exact (rep x).property⟩
    have hbx : ‖(b'.val : E)‖ + ‖((rep x).val : E)‖ < ρ / 2 := by
      change ‖(b : E)‖ + _ < _
      rw [hbn]
      linarith [hrepn x]
    refine ⟨q b', ?_⟩
    have hp := hmul b' (rep x) hbx
    have hz : pmul b' (rep x) hbx = zero := by
      apply Subtype.ext
      exact Subtype.ext hba
    rw [hz, hrepq x] at hp
    exact hp
  choose inv hinv using hinverse
  let : Mul Q := ⟨mul⟩
  let : One Q := ⟨q zero⟩
  let : Inv Q := ⟨inv⟩
  let group : Group Q := Group.ofLeftAxioms hassoc hone hinv
  exact ⟨group, rfl, hmul⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
