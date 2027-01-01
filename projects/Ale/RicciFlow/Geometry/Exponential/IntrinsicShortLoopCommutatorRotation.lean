/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationEstimate
import RicciFlow.Analysis.NormedRing.AdditiveCommutator

/-! # Rotation control with restricted commutator cancellation

For `c=a*b`, `d=b*a`, and `k=d⁻¹*c`, the actual restricted law `c=d*k`
retains the small commutator length in the final rotation defect. The error
therefore involves `K|a||b| + K(|a|+|b|)|k|`, not a bare common-scale square.
The orientation is `a⁻¹*b⁻¹*a*b`, the inverse-input version of BK (2.2.6).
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

/-- Actual restricted reassociation retains the commutator length in the
rotation error, with no global group structure or commutator estimate assumed. -/
theorem norm_intrinsicShortLoop_inverse_product_rotation_sub_id_le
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
    (a b di : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hdi : ‖(di : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖)
    (hinv : intrinsicShortLoopDeck g hEnorm p hloc
      (intrinsicShortLoopMul g hEnorm p hloc b a (by simpa only [add_comm] using hab)) di = 0)
    (hbudget : 10 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let k := intrinsicShortLoopMul g hEnorm p hloc di c (by
      have hc := intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
      change ‖(c : E)‖ ≤ _ at hc
      linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let δ := fun z => ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
    δ k ≤ 2 * δ a * δ b + 216 * K * ‖(a : E)‖ * ‖(b : E)‖ +
      108 * K * (‖(a : E)‖ + ‖(b : E)‖) * ‖(k : E)‖ := by
  dsimp only
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let d := intrinsicShortLoopMul g hEnorm p hloc b a (by simpa only [add_comm] using hab)
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  have hdn : ‖(d : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    simpa only [add_comm] using intrinsicShortLoopMul_norm_le g hEnorm p hloc b a
      (by simpa only [add_comm] using hab)
  have hdic : ‖(di : E)‖ + ‖(c : E)‖ < R := by
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]
  let k := intrinsicShortLoopMul g hEnorm p hloc di c hdic
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun z => ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  have hkn : ‖(k : E)‖ ≤ 2 * (‖(a : E)‖ + ‖(b : E)‖) := by
    have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc di c hdic
    change ‖(k : E)‖ ≤ _ at hh
    linarith
  have hdk : ‖(d : E)‖ + ‖(k : E)‖ < R := by
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]
  have hdkc : intrinsicShortLoopMul g hEnorm p hloc d k hdk = c := by
    apply Subtype.ext
    exact intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc di d hinv (by
      linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  have hsmall : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R := by
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]
  have hc := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab hsmall
  change ‖(A c).toContinuousLinearMap -
    (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ ≤ _ at hc
  have hd := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad b a
    (by simpa only [add_comm] using hab) (by simpa only [add_comm] using hsmall)
  change ‖(A d).toContinuousLinearMap -
    (A a).toContinuousLinearMap.comp (A b).toContinuousLinearMap‖ ≤ _ at hd
  have hdkrot := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad d k hdk (by
      linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  change ‖(A (intrinsicShortLoopMul g hEnorm p hloc d k hdk)).toContinuousLinearMap -
    (A k).toContinuousLinearMap.comp (A d).toContinuousLinearMap‖ ≤ _ at hdkrot
  rw [hdkc] at hdkrot
  have hcomm : ‖(A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap -
      (A a).toContinuousLinearMap.comp (A b).toContinuousLinearMap‖ ≤ 2 * δ a * δ b := by
    have hh := norm_mul_sub_mul_le_two_mul_norm_sub_one
      (A b).toContinuousLinearMap (A a).toContinuousLinearMap
    change _ ≤ 2 * δ b * δ a at hh
    exact hh.trans_eq (by ring)
  have hcd : ‖(A c).toContinuousLinearMap - (A d).toContinuousLinearMap‖ ≤
      2 * δ a * δ b + 216 * K * ‖(a : E)‖ * ‖(b : E)‖ := by
    calc
      _ ≤ ‖(A c).toContinuousLinearMap -
          (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ +
          ‖(A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap -
            (A d).toContinuousLinearMap‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ ‖(A c).toContinuousLinearMap -
          (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ +
          (‖(A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap -
            (A a).toContinuousLinearMap.comp (A b).toContinuousLinearMap‖ +
            ‖(A a).toContinuousLinearMap.comp (A b).toContinuousLinearMap -
              (A d).toContinuousLinearMap‖) :=
        add_le_add (le_refl _) (norm_sub_le_norm_sub_add_norm_sub ..)
      _ ≤ (108 * K * ‖(a : E)‖ * ‖(b : E)‖) +
          (2 * δ a * δ b + 108 * K * ‖(b : E)‖ * ‖(a : E)‖) := by
        exact add_le_add hc (add_le_add hcomm ((norm_sub_rev _ _).le.trans hd))
      _ = _ := by ring
  change δ k ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖A k v - v‖ ≤ _
  have heq : A k v - v =
      (A k (A d ((A d).symm v)) - A c ((A d).symm v)) +
        (A c ((A d).symm v) - A d ((A d).symm v)) := by
    rw [(A d).apply_symm_apply]
    abel
  rw [heq]
  have hfirst : ‖A k (A d ((A d).symm v)) - A c ((A d).symm v)‖ ≤
      (108 * K * ‖(d : E)‖ * ‖(k : E)‖) * ‖v‖ := by
    rw [norm_sub_rev]
    exact (((A c).toContinuousLinearMap -
      (A k).toContinuousLinearMap.comp (A d).toContinuousLinearMap).le_opNorm
        ((A d).symm v)).trans
      ((mul_le_mul_of_nonneg_right hdkrot (norm_nonneg _)).trans_eq
        (by rw [(A d).symm.norm_map]))
  have hsecond : ‖A c ((A d).symm v) - A d ((A d).symm v)‖ ≤
      (2 * δ a * δ b + 216 * K * ‖(a : E)‖ * ‖(b : E)‖) * ‖v‖ :=
    (((A c).toContinuousLinearMap - (A d).toContinuousLinearMap).le_opNorm
      ((A d).symm v)).trans
      ((mul_le_mul_of_nonneg_right hcd (norm_nonneg _)).trans_eq
        (by rw [(A d).symm.norm_map]))
  apply ((norm_add_le _ _).trans (add_le_add hfirst hsecond)).trans
  calc
    _ ≤ (108 * K * (‖(a : E)‖ + ‖(b : E)‖) * ‖(k : E)‖) * ‖v‖ +
        (2 * δ a * δ b + 216 * K * ‖(a : E)‖ * ‖(b : E)‖) * ‖v‖ := by gcongr
    _ = _ := by ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
