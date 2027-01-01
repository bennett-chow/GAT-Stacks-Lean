/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationEstimate
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopDensity
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopMetric

/-! # Almost-translational density from actual rotational approximation

An actual dense loop is corrected by a shorter loop with nearby rotation.
Exact reversal, the two-length rotation defect, and the actual deck metric
bound control the corrected loop. The rotation approximation is a separate
compactness input; no class group or rotational gap is assumed.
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

/-- Correcting an actual dense loop by an actually shorter loop with nearby
rotation produces an actual almost-translational loop near the prescribed vector. -/
theorem exists_intrinsicShortLoop_smallRotation_near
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
    {s r ε D : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hbudget : 3 * (s + r) < R)
    (hnear : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < s →
      ∃ b : IntrinsicShortLoop g hEnorm p R, ‖(b : E)‖ < r ∧
        ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
          (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap‖ ≤ ε)
    {v : E} (hv : ‖v‖ + D < s)
    (hdist : Manifold.riemannianEDist I p (intrinsicFramedExp g hEnorm p v) ≤ ENNReal.ofReal D) :
    ∃ c : IntrinsicShortLoop g hEnorm p R,
      ‖(c : E)‖ ≤ ‖v‖ + D + r ∧ ‖(c : E) - v‖ ≤ 2 * (D + r) ∧
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric c).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ ≤ ε + 108 * K * s * r := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  have hs : 0 < s := by linarith [norm_nonneg v]
  obtain ⟨a, han, hav⟩ := exists_intrinsicShortLoop_near g hEnorm hK hsec p hR hD hdist
    (show ‖v‖ + D < R by linarith)
  have ha : ‖(a : E)‖ < s := han.trans_lt hv
  obtain ⟨b, hb, hrot⟩ := hnear a ha
  change ‖(A a).toContinuousLinearMap - (A b).toContinuousLinearMap‖ ≤ ε at hrot
  obtain ⟨bi, hbi, hrbi, _, _⟩ := exists_intrinsicShortLoop_inverse_eq_norm g hEnorm p hloc b
    (by linarith)
  have habi : ‖(a : E)‖ + ‖(bi : E)‖ < R := by rw [hbi]; linarith
  let c := intrinsicShortLoopMul g hEnorm p hloc a bi habi
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc a bi habi
    simpa only [hbi] using hh
  refine ⟨c, by linarith, ?_, ?_⟩
  · have ht := norm_intrinsicShortLoopDeck_sub_loop_le g hEnorm p hloc G hmetric hcomp a habi
    change ‖(c : E) - (a : E)‖ ≤ 2 * ‖(bi : E)‖ at ht
    rw [hbi] at ht
    exact (norm_sub_le_norm_sub_add_norm_sub (c : E) (a : E) v).trans (by linarith)
  · have hAi : A bi = (A b).symm :=
      intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad b bi hrbi
    have hp := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a bi habi
      (by rw [hbi]; linarith)
    change ‖(A c).toContinuousLinearMap -
      (A bi).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ ≤ _ at hp
    rw [hAi, hbi] at hp
    have hl : ‖(A b).symm.toContinuousLinearMap.comp (A a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ ≤ ε := by
      apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hrot)
      intro w
      change ‖(A b).symm (A a w) - w‖ ≤ ε * ‖w‖
      rw [← (A b).norm_map ((A b).symm (A a w) - w), map_sub,
        LinearIsometryEquiv.apply_symm_apply]
      exact ((A a).toContinuousLinearMap - (A b).toContinuousLinearMap).le_opNorm w |>.trans
        (mul_le_mul_of_nonneg_right hrot (norm_nonneg w))
    have herr : 108 * K * ‖(a : E)‖ * ‖(b : E)‖ ≤ 108 * K * s * r := by gcongr
    exact (norm_sub_le_norm_sub_add_norm_sub (A c).toContinuousLinearMap
      ((A b).symm.toContinuousLinearMap.comp (A a).toContinuousLinearMap)
      (ContinuousLinearMap.id ℝ E)).trans (by linarith)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
