/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationProduct
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationLaws
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopPower

/-! # Rotation of actual bounded short-loop powers

The actual deck iterates have rotations uniformly close to powers of the
actual first rotation. The cubic bound in the exponent suffices when the
exponent is bounded in advance; no commutator contraction is claimed here.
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

/-- The actual n-fold short loop has rotation within a cubic-in-n curvature
error of the n-th power of the actual first rotation. -/
theorem norm_intrinsicShortLoopRotation_pow_sub_pow_le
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
    (a : IntrinsicShortLoop g hEnorm p R) (n : ℕ)
    (hmargin : (2 * (n : ℝ) + 1) * ‖(a : E)‖ < R) :
    let hn : (n : ℝ) * ‖(a : E)‖ < R := by
      nlinarith [norm_nonneg (a : E), Nat.cast_nonneg (α := ℝ) n]
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ‖(A (intrinsicShortLoopPow g hEnorm p hloc a n hn)).toContinuousLinearMap -
      ((A a)^n).toContinuousLinearMap‖ ≤ 36 * K * (n : ℝ)^3 * ‖(a : E)‖^2 := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  induction n with
  | zero =>
    dsimp only
    have hpos : 0 < R := (norm_nonneg (a : E)).trans_lt a.property.1
    have hz : intrinsicShortLoopPow g hEnorm p hloc a 0 (by simpa using hpos) =
        intrinsicShortLoopUnit g hEnorm p hpos := Subtype.ext rfl
    rw [hz, intrinsicShortLoopRotation_unit, pow_zero]
    simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul]
    change ‖(ContinuousLinearMap.id ℝ E) - ContinuousLinearMap.id ℝ E‖ ≤ 0
    simp only [sub_self, norm_zero, le_refl]
  | succ n ih =>
    have hnmargin : (2 * (n : ℝ) + 1) * ‖(a : E)‖ < R := by
      push_cast at hmargin
      nlinarith [norm_nonneg (a : E)]
    have hn : (n : ℝ) * ‖(a : E)‖ < R := by
      nlinarith [norm_nonneg (a : E), Nat.cast_nonneg (α := ℝ) n]
    have hsucc : ((n + 1 : ℕ) : ℝ) * ‖(a : E)‖ < R := by
      push_cast at hmargin ⊢
      nlinarith [norm_nonneg (a : E), Nat.cast_nonneg (α := ℝ) n]
    let b := intrinsicShortLoopPow g hEnorm p hloc a n hn
    let c := intrinsicShortLoopPow g hEnorm p hloc a (n + 1) hsucc
    have hb : ‖(b : E)‖ ≤ (n : ℝ) * ‖(a : E)‖ :=
      intrinsicShortLoopPow_norm_le g hEnorm p hloc a n hn
    have hc : ‖(c : E)‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖(a : E)‖ :=
      intrinsicShortLoopPow_norm_le g hEnorm p hloc a (n + 1) hsucc
    have hab : ‖(a : E)‖ + ‖(b : E)‖ < R := by
      push_cast at hsucc
      linarith
    have hbudget : ‖(a : E)‖ + 2 * ‖(b : E)‖ < R := by
      push_cast at hmargin
      nlinarith [norm_nonneg (a : E)]
    have hprod : intrinsicShortLoopMul g hEnorm p hloc a b hab = c := by
      apply Subtype.ext
      exact (Function.iterate_succ_apply' (intrinsicShortLoopDeck g hEnorm p hloc a) n 0).symm
    obtain ⟨U, _, hU, heq⟩ := exists_intrinsicShortLoopRotation_mul_error
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab hbudget
    rw [hprod] at hU heq
    have hih : ‖(A b).toContinuousLinearMap - ((A a)^n).toContinuousLinearMap‖ ≤
        36 * K * (n : ℝ)^3 * ‖(a : E)‖^2 := ih hnmargin
    dsimp only
    change ‖(A c).toContinuousLinearMap - ((A a)^(n + 1)).toContinuousLinearMap‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖A c v - ((A a)^(n + 1)) v‖ ≤ _
    rw [heq v, pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hfirst : ‖A b (A a (U v)) - A b (A a v)‖ ≤
        (36 * K * (‖(c : E)‖ + ‖(b : E)‖) * ‖(b : E)‖) * ‖v‖ := by
      rw [← map_sub, ← map_sub, (A b).norm_map, (A a).norm_map]
      exact ((U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hU (norm_nonneg v))
    have hsecond : ‖A b (A a v) - ((A a)^n) (A a v)‖ ≤
        (36 * K * (n : ℝ)^3 * ‖(a : E)‖^2) * ‖v‖ := by
      have hh := ((A b).toContinuousLinearMap - ((A a)^n).toContinuousLinearMap).le_opNorm
        (A a v)
      rw [(A a).norm_map] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hih (norm_nonneg v))
    have hscale : 36 * K * (‖(c : E)‖ + ‖(b : E)‖) * ‖(b : E)‖ +
        36 * K * (n : ℝ)^3 * ‖(a : E)‖^2 ≤
        36 * K * ((n + 1 : ℕ) : ℝ)^3 * ‖(a : E)‖^2 := by
      have hmul : (‖(c : E)‖ + ‖(b : E)‖) * ‖(b : E)‖ ≤
          ((((n + 1 : ℕ) : ℝ) + (n : ℝ)) * ‖(a : E)‖) *
            ((n : ℝ) * ‖(a : E)‖) := by
        apply mul_le_mul
        · nlinarith
        · exact hb
        · exact norm_nonneg _
        · positivity
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast at hmul ⊢
      nlinarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 36 * K by positivity),
        mul_nonneg (show 0 ≤ 36 * K * ‖(a : E)‖^2 by positivity)
          (sq_nonneg ((n : ℝ) + 1))]
    exact (norm_sub_le_norm_sub_add_norm_sub
      (A b (A a (U v))) (A b (A a v)) (((A a)^n) (A a v))).trans
      ((add_le_add hfirst hsecond).trans (by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hscale (norm_nonneg v)))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
