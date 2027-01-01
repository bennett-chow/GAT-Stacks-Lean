/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopFiniteHolonomy
import RicciFlow.Geometry.Exponential.IntrinsicRadialFrameOrbit

/-! # A finite orthogonal orbit approximating actual projected radial frames

All smallness constants are selected from dimension and target accuracy before
geometry. The actual short-loop finite group and reverse radial lift prove the
orbit approximation; neither a finite group nor an orbit comparison is assumed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
universe u v w
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Dimension and accuracy determine a scale where projected radial frames
over the same base point are close to one finite orthogonal orbit. The finite
group has a dimensional order bound and a quantitative separation bound. -/
theorem exists_uniform_intrinsicRadialFrame_finite_orbit (n : ℕ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ η > 0, ∃ κ > 0, κ ≤ η ^ 2 ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (_ : Module.finrank ℝ E = n)
      (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
      {K : ℝ} (_ : 0 < K)
      (_ : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K) (p : M)
      {R : ℝ} (_ : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
      (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
        (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
      (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
      (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (_ : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
        (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
      (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
      (_ : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
        let Z := (LeviCivita G) (fun y => e y w) x
            ((NormedSpace.fromTangentSpace x).symm X)
        Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
      (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
        G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
      (_ : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
      (_ : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
      (_ : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
        (fun s => e (s • x) w) univ t = 0)
      {D : ℝ} (_ : 0 < D)
      (_ : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D),
      let W := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
      let N := LinearIsometryEquiv.nestedApproximationCount n (η / 2)
      let L := 2 * (64 : ℝ) ^ N * ((W : ℝ) * D)
      20 * L < R → K * L ^ 2 ≤ κ →
      ∃ (ρ : ℝ) (_ : 0 < ρ) (_ : 20 * ρ < R),
        128 * (W : ℝ) * D ≤ ρ ∧ ρ ≤ L ∧ K * ρ ^ 2 ≤ κ ∧
        ∃ J : Subgroup (E ≃ₗᵢ[ℝ] E), Finite J ∧ Nat.card J < W ∧
          (∀ a b : J, a ≠ b → (3 / 4000 : ℝ) - τ ≤
            ‖(a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap -
              (b : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap‖) ∧
          ∀ (y z : Metric.ball (0 : E) R), ‖(y : E)‖ < ρ / 4 → ‖(z : E)‖ < ρ / 4 →
            ∀ himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z,
              ∃ a : J,
                ‖(intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z himage
                  ).toContinuousLinearMap - (a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap‖ < τ := by
  obtain ⟨η, hη, κ₀, hκ₀, hκ₀η, hfinite⟩ :=
    exists_uniform_intrinsicShortLoop_finite_holonomy.{u, v, w} n
      (show 0 < τ / 2 by positivity)
  let κ : ℝ := min κ₀ (τ / 144)
  have hκ : 0 < κ := lt_min hκ₀ (by positivity)
  have hκ₀le : κ ≤ κ₀ := min_le_left _ _
  have hκτ : κ ≤ τ / 144 := min_le_right _ _
  refine ⟨η, hη, κ, hκ, hκ₀le.trans hκ₀η, ?_⟩
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ _ _ _ hn
    g hEnorm K hK hsec p R hR hloc G e he ho hframe hmetric he0 hcomp hrad D hD hdist
  let W := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
  let N := LinearIsometryEquiv.nestedApproximationCount n (η / 2)
  let L := 2 * (64 : ℝ) ^ N * ((W : ℝ) * D)
  change 20 * L < R → K * L ^ 2 ≤ κ → _
  intro hLR hKL
  have hfinite' := hfinite E H I M hn g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric he0 hcomp hrad hD hdist
  change 20 * L < R → K * L ^ 2 ≤ κ₀ → _ at hfinite'
  obtain ⟨ρ, hρ, hρR, hρlow, hρL, _, J, hJfinite, hJcard, B, _, hB, _, _, _, hsep⟩ :=
    hfinite' hLR (hKL.trans hκ₀le)
  have hρK : K * ρ ^ 2 ≤ κ := by
    apply le_trans _ hKL
    gcongr
  refine ⟨ρ, hρ, hρR, hρlow, hρL, hρK, J, hJfinite, hJcard, ?_, ?_⟩
  · intro a b hab
    have hh := hsep a b hab
    linarith
  · intro y z hy hz himage
    have hsum : ‖(y : E)‖ + ‖(z : E)‖ < ρ / 2 := by linarith
    have hsumR : ‖(y : E)‖ + ‖(z : E)‖ < R := by linarith
    obtain ⟨a, hlen, ha⟩ := exists_intrinsicRadialFrameTransition_rotation
      g hEnorm p hloc G e ho hmetric hK hsec hR he hframe hrad y z hsumR himage
    let a' : {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2} :=
      ⟨a, hlen.trans_lt hsum⟩
    refine ⟨B a', ?_⟩
    have hb := hB a'
    have herr : 36 * K * (‖(y : E)‖ + ‖(z : E)‖) * ‖(z : E)‖ ≤ 36 * K * ρ ^ 2 := by
      calc
        _ ≤ 36 * K * ρ * ρ := by gcongr <;> linarith
        _ = _ := by ring
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z himage
        ).toContinuousLinearMap
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap
      (B a' : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap
    change ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
      ).toContinuousLinearMap - (B a' : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap‖ < τ / 2 at hb
    nlinarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
