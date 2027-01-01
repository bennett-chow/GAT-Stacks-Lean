/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationPower

/-! # Actual small-rotation powers from a uniform orthogonal return bound

The uniform return bound is the closed compact-group dependency proved in
`Orthogonal.SmallPowerIsometry`. The returned loop is an actual deck iterate,
not a power of an unrelated abstract matrix.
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

/-- A uniform return bound for orthogonal operators produces an actual
small-rotation loop power, with all intermediate length and error budgets checked. -/
theorem exists_intrinsicShortLoopPow_small_rotation_of_uniform_return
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
    {ε : ℝ} (N : ℕ)
    (hreturn : ∀ A : E ≃ₗᵢ[ℝ] E, ∃ k : ℕ, 0 < k ∧ k ≤ N ∧
      ‖(A ^ k).toContinuousLinearEquiv.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < ε / 2)
    (a : IntrinsicShortLoop g hEnorm p R)
    (hmargin : (2 * (N : ℝ) + 1) * ‖(a : E)‖ < R)
    (hsmall : 36 * K * (N : ℝ)^3 * ‖(a : E)‖^2 ≤ ε / 2) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ∃ hk : (k : ℝ) * ‖(a : E)‖ < R,
      let b := intrinsicShortLoopPow g hEnorm p hloc a k hk
      ‖(b : E)‖ ≤ (N : ℝ) * ‖(a : E)‖ ∧
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < ε := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  obtain ⟨k, hkpos, hkN, hkrot⟩ := hreturn (A a)
  have hkle : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hkmargin : (2 * (k : ℝ) + 1) * ‖(a : E)‖ < R :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt hmargin
  have hk : (k : ℝ) * ‖(a : E)‖ < R := by
    nlinarith [norm_nonneg (a : E), Nat.cast_nonneg (α := ℝ) k]
  let b := intrinsicShortLoopPow g hEnorm p hloc a k hk
  have hb : ‖(b : E)‖ ≤ (N : ℝ) * ‖(a : E)‖ :=
    (intrinsicShortLoopPow_norm_le g hEnorm p hloc a k hk).trans
      (mul_le_mul_of_nonneg_right hkle (norm_nonneg _))
  have happrox : ‖(A b).toContinuousLinearMap - ((A a)^k).toContinuousLinearMap‖ ≤ ε / 2 := by
    apply (norm_intrinsicShortLoopRotation_pow_sub_pow_le
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a k hkmargin).trans
    apply le_trans _ hsmall
    gcongr
  refine ⟨k, hkpos, hkN, hk, hb, ?_⟩
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (A b).toContinuousLinearMap
    ((A a)^k).toContinuousLinearMap (ContinuousLinearMap.id ℝ E)
  exact htriangle.trans_lt ((add_lt_add_of_le_of_lt happrox hkrot).trans_eq (by ring))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
