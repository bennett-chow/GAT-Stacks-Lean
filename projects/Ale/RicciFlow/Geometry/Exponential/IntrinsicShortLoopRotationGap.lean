/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationDefectPower
import RicciFlow.Geometry.Exponential.RotationGapScale
import RicciFlow.Analysis.Normed.Operator.IsometryDeviation

/-! # The actual rotation gap from dense near-translation launches

The test weight eta/rho is distinct from the carrier weight sigma. All actual
curvature and chart data are retained, and the compact orthogonal-group input
is the dimension-uniform numerical implication constructed separately.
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

/-- The dimension-uniform orthogonal gap applies to actual short loops
once dense near-translation launches and actual finite-depth vanishing are
available. The carrier weight sigma and the test weight eta/rho remain distinct;
no curvature radius is changed. -/
theorem intrinsicShortLoop_rotation_gap_of_dense_launches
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
    {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ)
    (hbudget : 20 * ρ < R) (hweight : σ * ρ = 1 / 1000)
    {η θ : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 1000) (hKη : K * ρ ^ 2 ≤ η ^ 2)
    (D : ℕ)
    (hscale : ∀ U : E ≃ₗᵢ[ℝ] E, ∀ d : ℕ, 1 ≤ d → d ≤ D →
      ‖(ContinuousLinearMap.id ℝ E - U.toContinuousLinearEquiv.toContinuousLinearMap) ^ d‖ ≤
        4 * ((2 : ℝ) ^ d - 1) * (5 * η + 10800 * η ^ 2) →
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < θ)
    (hdense : ∀ v : E, ‖v‖ < ρ / 2 → ∃ a : IntrinsicShortLoop g hEnorm p R,
      ‖(a : E)‖ < ρ ∧
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < η ∧ ‖(a : E) - v‖ ≤ ρ / 8)
    (d : ℕ) (hd : 1 ≤ d) (hdD : d ≤ D) (b : IntrinsicShortLoop g hEnorm p R)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b < 1 / 1000)
    (hvanish : ∀ a : IntrinsicShortLoop g hEnorm p R,
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a < 1 / 1000 →
      ∀ k, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k → (k : E) = 0) :
    ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ < θ := by
  let τ := η / ρ
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun a => ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let mt := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (τ ^ 2)
  change m b < 1 / 1000 at hb
  have hτ : 0 < τ := div_pos hη hρ
  have hτρ : τ * ρ = η := div_mul_cancel₀ η hρ.ne'
  have hτle : τ ≤ σ := (mul_le_mul_iff_left₀ hρ).mp (by rw [hτρ, hweight]; exact hηsmall)
  have hKτ : K ≤ τ ^ 2 := by
    dsimp only [τ]
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos hρ)).mpr hKη
  have hm (a : IntrinsicShortLoop g hEnorm p R) :
      m a = max (δ a) (σ * ‖(a : E)‖) := by
    simp only [m, intrinsicShortLoopSize, Real.sqrt_sq hσ.le, δ, A]
  have hmt (a : IntrinsicShortLoop g hEnorm p R) :
      mt a = max (δ a) (τ * ‖(a : E)‖) := by
    simp only [mt, intrinsicShortLoopSize, Real.sqrt_sq hτ.le, δ, A]
  have hsmall_length (a : IntrinsicShortLoop g hEnorm p R) (ha : mt a < τ * ρ) :
      ‖(a : E)‖ < ρ := by
    rw [hmt] at ha
    exact (mul_lt_mul_iff_right₀ hτ).mp (max_lt_iff.mp ha).2
  have hcarrier (a : IntrinsicShortLoop g hEnorm p R) (ha : mt a < τ * ρ) :
      m a < 1 / 1000 := by
    rw [hm]
    refine max_lt_iff.mpr ⟨?_, ?_⟩
    · have hh := (max_lt_iff.mp (hmt a ▸ ha)).1
      exact hh.trans_le (by rw [hτρ]; exact hηsmall)
    · rw [← hweight]
      exact mul_lt_mul_of_pos_left (hsmall_length a ha) hσ
  have hbshort : ‖(b : E)‖ < ρ := by
    have hh : σ * ‖(b : E)‖ < 1 / 1000 := (max_lt_iff.mp (hm b ▸ hb)).2
    rw [← hweight] at hh
    exact (mul_lt_mul_iff_right₀ hσ).mp hh
  have hbt : mt b ≤ 1 / 1000 := by
    rw [hmt]
    have hh := max_lt_iff.mp (hm b ▸ hb)
    exact max_le hh.1.le ((mul_le_mul_of_nonneg_right hτle (norm_nonneg _)).trans hh.2.le)
  have hdenset : ∀ v : E, ‖v‖ < ρ / 2 → ∃ a : IntrinsicShortLoop g hEnorm p R,
      mt a < τ * ρ ∧ ‖(a : E) - v‖ ≤ ρ / 8 := by
    intro v hv
    obtain ⟨a, han, haδ, hav⟩ := hdense v hv
    refine ⟨a, ?_, hav⟩
    rw [hmt]
    exact max_lt_iff.mpr ⟨by simpa only [hτρ] using haδ,
      mul_lt_mul_of_pos_left han hτ⟩
  have hpower := norm_intrinsicShortLoop_rotation_defect_pow_le_of_commutator_vanishes
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hτ hKτ
    hρ hbudget (by rw [hτρ]; exact hηsmall) b hbt hbshort d hdenset
    (fun a ha k hk => hvanish a (hcarrier a ha) k hk)
  change ‖(ContinuousLinearMap.id ℝ E - (A b).symm.toContinuousLinearMap) ^ d‖ ≤
    4 * ((2 : ℝ) ^ d - 1) * (5 * τ * ρ + 10800 * K * ρ ^ 2) at hpower
  have hCLM (U : E ≃ₗᵢ[ℝ] E) :
      U.toContinuousLinearMap = U.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext v
    rfl
  have hbound : ‖(ContinuousLinearMap.id ℝ E -
      (A b).symm.toContinuousLinearEquiv.toContinuousLinearMap) ^ d‖ ≤
      4 * ((2 : ℝ) ^ d - 1) * (5 * η + 10800 * η ^ 2) := by
    rw [← hCLM]
    apply hpower.trans
    have hpow : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have ht : 5 * τ * ρ = 5 * η := by rw [mul_assoc, hτρ]
    rw [ht]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [hKη]
  have hh := hscale (A b).symm d hd hdD hbound
  rw [LinearIsometryEquiv.norm_symm_sub_id, ← hCLM] at hh
  exact hh

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
