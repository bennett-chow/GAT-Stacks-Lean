/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopTranslationEstimate
import RicciFlow.Analysis.Normed.Operator.IsometryDeviation

/-! # Affine approximation of an actual four-leg commutator

The approximation is `(1 - A_b⁻¹) a` when the first loop is nearly a
translation. The error records its actual rotation defect and the actual
curvature. All inverse endpoints and partial-product domains are retained.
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

/-- An actual commutator approximates the translation defect of the second
loop's inverse rotation. No smallness of either rotation is required. -/
theorem norm_intrinsicShortLoop_commutator_sub_rotation_defect_le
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
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hbudget : 20 * ρ < R)
    (a b ai bi k : IntrinsicShortLoop g hEnorm p R)
    (ha : ‖(a : E)‖ ≤ ρ) (hb : ‖(b : E)‖ ≤ ρ)
    (hai : ‖(ai : E)‖ = ‖(a : E)‖) (hbi : ‖(bi : E)‖ = ‖(b : E)‖)
    (haai : intrinsicShortLoopDeck g hEnorm p hloc a ai = 0)
    (hbbi : intrinsicShortLoopDeck g hEnorm p hloc b bi = 0)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hk : (k : E) = intrinsicShortLoopDeck g hEnorm p hloc
      (intrinsicShortLoopMul g hEnorm p hloc a b hab)
      (intrinsicShortLoopDeck g hEnorm p hloc ai bi)) :
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ‖(k : E) - ((a : E) - (A b).symm (a : E))‖ ≤
      5 * ρ * ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ +
        10800 * K * ρ ^ 3 := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hreverse (c ci : IntrinsicShortLoop g hEnorm p R)
      (hc : ‖(c : E)‖ ≤ ρ) (hci : ‖(ci : E)‖ = ‖(c : E)‖)
      (hinv : intrinsicShortLoopDeck g hEnorm p hloc c ci = 0) :
      ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (ci : E)) =
        intrinsicFramedExp g hEnorm p ((1 - t) • (c : E)) := by
    obtain ⟨d, hd, hrev, _, hdc⟩ := exists_intrinsicShortLoop_inverse_eq_norm
      g hEnorm p hloc c (by linarith)
    have heq : d = ci := intrinsicShortLoop_inverse_eq g hEnorm p hloc c ci d
      hinv hdc (by rw [hd, hci]; linarith)
    rwa [heq] at hrev
  have hrai := hreverse a ai ha hai haai
  have hrbi := hreverse b bi hb hbi hbbi
  have haiV : (ai : E) = -A a (a : E) :=
    intrinsicShortLoop_reverse_eq_neg_rotation_apply g hEnorm p hloc G e he ho hmetric
      he0 hrad a ai hrai
  have hbiV : (bi : E) = -A b (b : E) :=
    intrinsicShortLoop_reverse_eq_neg_rotation_apply g hEnorm p hloc G e he ho hmetric
      he0 hrad b bi hrbi
  have haiA : A ai = (A a).symm :=
    intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad a ai hrai
  have hdev (v : E) : ‖A a v - v‖ ≤ δ * ‖v‖ :=
    ((A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm v
  have hidev (v : E) : ‖(A a).symm v - v‖ ≤ δ * ‖v‖ := by
    rw [← (A a).norm_map ((A a).symm v - v), map_sub,
      LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    exact hdev v
  have haibi : ‖(ai : E)‖ + ‖(bi : E)‖ < R := by rw [hai, hbi]; linarith
  let x := intrinsicShortLoopMul g hEnorm p hloc ai bi haibi
  have hxn : ‖(x : E)‖ ≤ 2 * ρ := by
    have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc ai bi haibi
    change ‖(x : E)‖ ≤ _ at hh
    rw [hai, hbi] at hh
    linarith
  have hbx : ‖(b : E)‖ + ‖(x : E)‖ < R := by linarith
  let y := intrinsicShortLoopMul g hEnorm p hloc b x hbx
  have hyn : ‖(y : E)‖ ≤ 3 * ρ :=
    (intrinsicShortLoopMul_norm_le g hEnorm p hloc b x hbx).trans (by linarith)
  have hay : ‖(a : E)‖ + ‖(y : E)‖ < R := by linarith
  have hk' : (k : E) = (intrinsicShortLoopMul g hEnorm p hloc a y hay : E) := by
    have hh := intrinsicShortLoopDeck_mul g hEnorm p hloc a b hab
      (show (x : E) ∈ Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(b : E)‖)) by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith)
    exact hk.trans hh.symm
  have hx : ‖(x : E) - (ai : E) - (A ai).symm (bi : E)‖ ≤ 1080 * K * ρ ^ 3 := by
    have hh := norm_intrinsicShortLoopMul_sub_affine_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad
      ai bi haibi (by rw [hai, hbi]; linarith)
    apply hh.trans
    rw [hai, hbi]
    calc
      _ ≤ 540 * K * ρ * ρ * (ρ + ρ) := by gcongr
      _ = _ := by ring
  have hy : ‖(y : E) - (b : E) - (A b).symm (x : E)‖ ≤ 3240 * K * ρ ^ 3 := by
    have hh := norm_intrinsicShortLoopMul_sub_affine_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad
      b x hbx (by linarith)
    apply hh.trans
    calc
      _ ≤ 540 * K * ρ * (2 * ρ) * (ρ + 2 * ρ) := by gcongr
      _ = _ := by ring
  have hz : ‖(k : E) - (a : E) - (A a).symm (y : E)‖ ≤ 6480 * K * ρ ^ 3 := by
    rw [hk']
    have hh := norm_intrinsicShortLoopMul_sub_affine_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad
      a y hay (by linarith)
    apply hh.trans
    calc
      _ ≤ 540 * K * ρ * (3 * ρ) * (ρ + 3 * ρ) := by gcongr
      _ = _ := by ring
  have hxi : ‖(x : E) - (-(a : E) + (bi : E))‖ ≤ 1080 * K * ρ ^ 3 + 2 * δ * ρ := by
    have heq : (x : E) - (-(a : E) + (bi : E)) =
        ((x : E) - (ai : E) - (A ai).symm (bi : E)) +
        ((ai : E) + (a : E)) + ((A ai).symm (bi : E) - (bi : E)) := by abel
    have hu : ‖(ai : E) + (a : E)‖ ≤ δ * ρ := by
      rw [haiV, neg_add_eq_sub, norm_sub_rev]
      exact (hdev a).trans (mul_le_mul_of_nonneg_left ha hδ)
    have hv : ‖(A ai).symm (bi : E) - (bi : E)‖ ≤ δ * ρ := by
      rw [haiA, LinearIsometryEquiv.symm_symm]
      exact (hdev bi).trans (mul_le_mul_of_nonneg_left (by rwa [hbi]) hδ)
    rw [heq]
    calc
      _ ≤ (‖(x : E) - (ai : E) - (A ai).symm (bi : E)‖ +
          ‖(ai : E) + (a : E)‖) + ‖(A ai).symm (bi : E) - (bi : E)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1080 * K * ρ ^ 3 + δ * ρ) + δ * ρ := add_le_add (add_le_add hx hu) hv
      _ = _ := by ring
  have heq : (k : E) - ((a : E) - (A b).symm (a : E)) =
      ((k : E) - (a : E) - (A a).symm (y : E)) +
      ((A a).symm (y : E) - (y : E)) +
      ((y : E) - (b : E) - (A b).symm (x : E)) +
      (A b).symm ((x : E) - (-(a : E) + (bi : E))) := by
    rw [hbiV]
    simp only [map_sub, map_add, map_neg, LinearIsometryEquiv.symm_apply_apply]
    abel
  have hyd : ‖(A a).symm (y : E) - (y : E)‖ ≤ 3 * δ * ρ := by
    exact (hidev y).trans ((mul_le_mul_of_nonneg_left hyn hδ).trans_eq (by ring))
  change ‖(k : E) - ((a : E) - (A b).symm (a : E))‖ ≤ _
  rw [heq]
  calc
    _ ≤ ((‖(k : E) - (a : E) - (A a).symm (y : E)‖ +
        ‖(A a).symm (y : E) - (y : E)‖) +
        ‖(y : E) - (b : E) - (A b).symm (x : E)‖) +
        ‖(A b).symm ((x : E) - (-(a : E) + (bi : E)))‖ :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = ((‖(k : E) - (a : E) - (A a).symm (y : E)‖ +
        ‖(A a).symm (y : E) - (y : E)‖) +
        ‖(y : E) - (b : E) - (A b).symm (x : E)‖) +
        ‖(x : E) - (-(a : E) + (bi : E))‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ((6480 * K * ρ ^ 3 + 3 * δ * ρ) + 3240 * K * ρ ^ 3) +
        (1080 * K * ρ ^ 3 + 2 * δ * ρ) := add_le_add (add_le_add (add_le_add hz hyd) hy) hxi
    _ = _ := by dsimp only [δ]; ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
