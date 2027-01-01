/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopDenseVanishing
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopDenseScale

/-! # A geometric radius with an actual rotation gap

Nested orthogonal compactness produces dense actual launches at one radius.
The finite controlled-generation induction then forces an actual rotation gap
and finite-depth commutator vanishing there. The radius is bounded both above
and below by dimension-controlled multiples of the given base distance bound.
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

/-- One actual radius between 128D and the dimension-controlled candidate
radius has a genuine rotation gap: every loop of that length with rotation
error below 1/1000 has error below the prescribed theta at most 1/4000. On the
same carrier, actual repeated
commutators have a common finite vanishing depth. The orthogonal numerical
input is supplied by the scale producer before geometry is chosen. -/
theorem exists_intrinsicShortLoop_rotation_gap_radius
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
    {η θ D : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 1000)
    (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 4000) (hD : 0 < D)
    (hdist : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D)
    (hscale : ∀ U : E ≃ₗᵢ[ℝ] E, ∀ d : ℕ, 1 ≤ d →
      d ≤ 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E) →
      ‖(ContinuousLinearMap.id ℝ E - U.toContinuousLinearEquiv.toContinuousLinearMap) ^ d‖ ≤
        4 * ((2 : ℝ) ^ d - 1) * (5 * η + 10800 * η ^ 2) →
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < θ) :
    let N := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (η / 2)
    let L := 2 * (64 : ℝ) ^ N * D
    20 * L < R → K * L ^ 2 ≤ η ^ 2 →
    ∃ ρ : ℝ, 0 < ρ ∧ 128 * D ≤ ρ ∧ ρ ≤ L ∧ 20 * ρ < R ∧ K * ρ ^ 2 ≤ η ^ 2 ∧
      ∃ d : ℕ, d ≤ 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E) ∧
        ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
          ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
          ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E‖ < θ ∧
          ∀ b : IntrinsicShortLoop g hEnorm p R, ‖(b : E)‖ < ρ →
            ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap -
              ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
            ∀ k, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k →
              (k : E) = 0 := by
  dsimp only
  intro hbudget hcurv
  obtain ⟨ρ, hρ, hρlower, hρupper, hρbudget, hKρ, hdense⟩ :=
    exists_intrinsicShortLoop_dense_scale g hEnorm hK hsec p hR hloc G e he ho hframe
      hmetric hrad hcomp hη hηsmall hD hdist hbudget hcurv
  let σ := (1 / 1000 : ℝ) / ρ
  have hσ : 0 < σ := div_pos (by norm_num) hρ
  have hweight : σ * ρ = 1 / 1000 := div_mul_cancel₀ _ hρ.ne'
  have hηsq : η ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hη.le hηsmall 2
  have hrotation : 2 * θ + 108 * K * ρ ^ 2 < σ * ρ := by
    rw [hweight]
    nlinarith
  obtain ⟨d, hd, hresult⟩ := exists_intrinsicShortLoop_vanishing_depth_of_dense_launches
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad
    hσ hρ hρbudget hweight hη hηsmall hKρ hθ hrotation hscale hdense
  have hsize (a : IntrinsicShortLoop g hEnorm p R) (han : ‖(a : E)‖ < ρ)
      (haδ : ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 1000) :
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a < 1 / 1000 := by
    unfold intrinsicShortLoopSize
    rw [Real.sqrt_sq hσ.le]
    refine max_lt_iff.mpr ⟨haδ, ?_⟩
    rw [← hweight]
    exact mul_lt_mul_of_pos_left han hσ
  refine ⟨ρ, hρ, hρlower, hρupper, hρbudget, hKρ, d, hd, ?_⟩
  intro a han haδ
  have hh := hresult a (hsize a han haδ)
  exact ⟨hh.1, fun b hbn hbδ k hk => hh.2 b (hsize b hbn hbδ) k hk⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
