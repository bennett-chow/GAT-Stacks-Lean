/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationProduct
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationInverse
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopInverseLaws

/-! # Two-length curvature control of actual short-loop rotations

Exact reversal allows the shorter factor to be the second radial leg in the
proved transport estimate. The resulting bound vanishes when either loop is
constant. This does not assert a corresponding sharp translation estimate.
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

/-- The actual rotation defect is bounded by curvature times the two loop lengths. -/
theorem norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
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
    ‖(A c).toContinuousLinearMap -
      (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ ≤
      108 * K * ‖(a : E)‖ * ‖(b : E)‖ := by
  dsimp only
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  by_cases hba : ‖(b : E)‖ ≤ ‖(a : E)‖
  · have hh := norm_intrinsicShortLoopRotation_mul_sub_comp_le g hEnorm hK hsec p hR
      hloc G e he ho hframe hmetric hrad a b hab (by
        linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    apply hh.trans
    calc
      36 * K * (‖(c : E)‖ + ‖(b : E)‖) * ‖(b : E)‖ ≤
          36 * K * (3 * ‖(a : E)‖) * ‖(b : E)‖ := by gcongr; linarith
      _ = 108 * K * ‖(a : E)‖ * ‖(b : E)‖ := by ring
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
    have haA : A ai = (A a).symm :=
      intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad a ai hrai
    have hbA : A bi = (A b).symm :=
      intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad b bi hrbi
    have hcA : A ci = (A c).symm :=
      intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad c ci hrci
    have hi := norm_intrinsicShortLoopRotation_mul_sub_comp_le g hEnorm hK hsec p hR
      hloc G e he ho hframe hmetric hrad bi ai hibai (by
        rw [hai, hbi]; linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    dsimp only at hi
    rw [hprod, hai, hci] at hi
    have hi' : ‖(A ci).toContinuousLinearMap -
        (A ai).toContinuousLinearMap.comp (A bi).toContinuousLinearMap‖ ≤
        108 * K * ‖(a : E)‖ * ‖(b : E)‖ := by
      apply hi.trans
      calc
        36 * K * (‖(c : E)‖ + ‖(a : E)‖) * ‖(a : E)‖ ≤
            36 * K * (3 * ‖(b : E)‖) * ‖(a : E)‖ := by gcongr; linarith
        _ = 108 * K * ‖(a : E)‖ * ‖(b : E)‖ := by ring
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hh := ((A ci).toContinuousLinearMap -
      (A ai).toContinuousLinearMap.comp (A bi).toContinuousLinearMap).le_opNorm (A b (A a v))
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hi' (norm_nonneg (A b (A a v))))
    change ‖A ci (A b (A a v)) - A ai (A bi (A b (A a v)))‖ ≤ _ at hh'
    rw [haA, hbA, hcA, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply, (A b).norm_map, (A a).norm_map] at hh'
    change ‖A c v - A b (A a v)‖ ≤ _
    rw [← (A c).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply, norm_sub_rev]
    exact hh'

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
