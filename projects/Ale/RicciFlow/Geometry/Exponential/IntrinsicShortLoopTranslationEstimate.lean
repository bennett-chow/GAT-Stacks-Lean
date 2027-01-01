/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicDeckTranslation
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverseVector
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationEstimate

/-! # Two-length affine error for actual short-loop products

Exact reversal and the reversed inverse-product law allow the shorter loop
to be the second leg. The sharp rotation estimate controls the change of
affine coordinates under this reversal. No commutator cancellation is claimed.
-/

noncomputable section
open Bundle Set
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

/-- The actual short-loop product has affine error bounded by curvature
times both lengths and their sum. The linear part is inverse forward holonomy. -/
theorem norm_intrinsicShortLoopMul_sub_affine_le_mul_norm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hcomp : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ‖(c : E) - (a : E) - (A a).symm (b : E)‖ ≤
      540 * K * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖) := by
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  by_cases hba : ‖(b : E)‖ ≤ ‖(a : E)‖
  · have hh := norm_intrinsicShortLoopDeck_sub_affine_le
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad a
      (x := (b : E)) (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    apply hh.trans
    calc
      _ = 216 * K * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖) *
          (‖(a : E)‖ + ‖(b : E)‖) := by ring
      _ ≤ 216 * K * ‖(b : E)‖ * (2 * ‖(a : E)‖) *
          (‖(a : E)‖ + ‖(b : E)‖) := by gcongr; linarith
      _ = 432 * K * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖) := by ring
      _ ≤ _ := by gcongr; norm_num
  · have hab' : ‖(a : E)‖ ≤ ‖(b : E)‖ := (not_le.mp hba).le
    obtain ⟨ai, hai, hrai, _, hia⟩ := exists_intrinsicShortLoop_inverse_eq_norm g hEnorm p
      hloc a (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    obtain ⟨bi, hbi, hrbi, _, hib⟩ := exists_intrinsicShortLoop_inverse_eq_norm g hEnorm p
      hloc b (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    obtain ⟨ci, hci, hrci, hcci, _⟩ := exists_intrinsicShortLoop_inverse_eq_norm g hEnorm p
      hloc c (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have hibai : ‖(bi : E)‖ + ‖(ai : E)‖ < R := by rw [hai, hbi]; linarith
    have hprod : intrinsicShortLoopMul g hEnorm p hloc bi ai hibai = ci :=
      intrinsicShortLoopMul_inverse g hEnorm p hloc a b ai bi ci hai.le hbi.le
        (hci.le.trans hcn) hia hib hab hcci hbudget
    have haiV : (ai : E) = -A a (a : E) :=
      intrinsicShortLoop_reverse_eq_neg_rotation_apply g hEnorm p hloc G e he ho hmetric
        he0 hrad a ai hrai
    have hbiV : (bi : E) = -A b (b : E) :=
      intrinsicShortLoop_reverse_eq_neg_rotation_apply g hEnorm p hloc G e he ho hmetric
        he0 hrad b bi hrbi
    have hciV : (ci : E) = -A c (c : E) :=
      intrinsicShortLoop_reverse_eq_neg_rotation_apply g hEnorm p hloc G e he ho hmetric
        he0 hrad c ci hrci
    have hbA : A bi = (A b).symm :=
      intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad b bi hrbi
    let r := (c : E) - (a : E) - (A a).symm (b : E)
    let ri := (ci : E) - (bi : E) - A b (ai : E)
    have hri : ‖ri‖ ≤ 216 * K * (‖(a : E)‖ + ‖(b : E)‖) ^ 2 * ‖(a : E)‖ := by
      have hh := norm_intrinsicShortLoopDeck_sub_affine_le
        g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad bi
        (x := (ai : E)) (by rw [hai, hbi]; linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
      have hp : intrinsicShortLoopDeck g hEnorm p hloc bi ai = (ci : E) :=
        congrArg Subtype.val hprod
      change ‖intrinsicShortLoopDeck g hEnorm p hloc bi ai - (bi : E) -
        (A bi).symm (ai : E)‖ ≤ _ at hh
      rw [hp, hbA, LinearIsometryEquiv.symm_symm, hai, hbi, add_comm ‖(b : E)‖] at hh
      exact hh
    have heq : A b (A a r) + ri = A b (A a (c : E)) - A c (c : E) := by
      dsimp only [r, ri]
      rw [haiV, hbiV, hciV]
      simp only [map_sub, map_neg, LinearIsometryEquiv.apply_symm_apply]
      abel
    have hrot := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab hbudget
    have hrpoint : ‖A b (A a (c : E)) - A c (c : E)‖ ≤
        (108 * K * ‖(a : E)‖ * ‖(b : E)‖) * ‖(c : E)‖ := by
      rw [norm_sub_rev]
      exact (((A c).toContinuousLinearMap -
        (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap).le_opNorm (c : E)).trans
        (mul_le_mul_of_nonneg_right hrot (norm_nonneg (c : E)))
    change ‖r‖ ≤ _
    calc
      ‖r‖ = ‖A b (A a (c : E)) - A c (c : E) - ri‖ := by
        rw [← heq, add_sub_cancel_right, (A b).norm_map, (A a).norm_map]
      _ ≤ ‖A b (A a (c : E)) - A c (c : E)‖ + ‖ri‖ := norm_sub_le _ _
      _ ≤ (108 * K * ‖(a : E)‖ * ‖(b : E)‖) * ‖(c : E)‖ +
          216 * K * (‖(a : E)‖ + ‖(b : E)‖) ^ 2 * ‖(a : E)‖ := add_le_add hrpoint hri
      _ = (108 * K * ‖(a : E)‖ * ‖(b : E)‖) * ‖(c : E)‖ +
          216 * K * ‖(a : E)‖ * (‖(a : E)‖ + ‖(b : E)‖) *
            (‖(a : E)‖ + ‖(b : E)‖) := by ring
      _ ≤ (108 * K * ‖(a : E)‖ * ‖(b : E)‖) * (‖(a : E)‖ + ‖(b : E)‖) +
          216 * K * ‖(a : E)‖ * (2 * ‖(b : E)‖) *
            (‖(a : E)‖ + ‖(b : E)‖) := by gcongr; linarith
      _ = _ := by ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
