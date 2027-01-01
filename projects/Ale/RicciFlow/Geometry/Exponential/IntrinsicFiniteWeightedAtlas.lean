/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicWeightedCoframeAtlas
import RicciFlow.Geometry.Exponential.IntrinsicRadialFiniteOrbit

/-! # Actual finite weighted coframe data from almost-flat geometry

The constants precede the metric and manifold. Actual short-loop geometry
constructs the finite orthogonal subgroup, and actual exponential cutoff
charts construct the weighted family. The same chart and label witnesses
are retained for the quantitative derivative estimate.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
universe v w
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Construct coherent weighted coframes from actual compact sectional geometry.
The accuracy and dimension determine the smallness constants before any geometric
data. No finite subgroup, orbit approximation, cutoff chart, or corrected
transition law is assumed. The original chart radius and metric remain explicit.
The model is the Euclidean model used by the polar averaging API. -/
theorem exists_uniform_intrinsicWeightedCoframeData (n : ℕ)
    {τ : ℝ} (hτ : 0 < τ) (hsepτ : 4 * τ ≤ 3 / 4000)
    (hcluster : Real.sqrt n * τ < 1) :
    ∃ η > 0, ∃ κ > 0, κ ≤ η ^ 2 ∧
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
        (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
          [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [PseudoEMetricSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [CompleteSpace M] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M =>
          TangentSpace I x)]
      (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
      {K : ℝ} (_ : 0 < K)
      (_ : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K) (p : M)
      {R : ℝ} (_ : R ≤ sectionalControlRadius (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) /
        Real.sqrt K)
      (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) I ∞
        (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R))
      (G : SmoothRiemannianMetric 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)))
      (e : ∀ x : (EuclideanSpace ℝ (Fin n)), (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] TangentSpace 𝓘(ℝ,
        (EuclideanSpace ℝ (Fin n))) x)
      (_ : ∀ w, ContMDiff 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, (EuclideanSpace ℝ (Fin
        n)))).tangent ∞
        (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ
          (Fin n)))))
      (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
      (_ : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R, ∀ X w : (EuclideanSpace ℝ (Fin n)),
        let Z := (LeviCivita G) (fun y => e y w) x
            ((NormedSpace.fromTangentSpace x).symm X)
        Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
      (hmetric : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R, ∀ v w : (EuclideanSpace ℝ
        (Fin n)),
        G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
      (_ : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : (EuclideanSpace ℝ (Fin n)))).symm w)
      (_ : ∀ y ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R, ∀ v : (EuclideanSpace ℝ (Fin n)),
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
      (_ : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
        (fun s => e (s • x) w) univ t = 0)
      {D : ℝ} (_ : 0 < D)
      (_ : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal D),
      let W := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
      let N := LinearIsometryEquiv.nestedApproximationCount n (η / 2)
      let L := 2 * (64 : ℝ) ^ N * ((W : ℝ) * D)
      20 * L < R → K * L ^ 2 ≤ κ →
      ∃ (ρ : ℝ) (hcutR : ρ / 4 ≤ R), 0 < ρ ∧ 20 * ρ < R ∧
        128 * (W : ℝ) * D ≤ ρ ∧ ρ ≤ L ∧ K * ρ ^ 2 ≤ κ ∧
        ∃ J : Subgroup ((EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))), Finite J ∧
          Nat.card J < W ∧
          (∀ a b : J, a ≠ b → (3 / 4000 : ℝ) - τ ≤
            ‖(a : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) - (b :
              (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖) ∧
        ∃ C : ∀ q : M, IntrinsicCutoffChart g hEnorm p (ρ / 4) (ρ / 8) q,
          ∃ lab : ∀ q, (C q).branches → M → J,
            ∃ A : FiberBundle.WeightedCoframeData I (Fin n) (TangentSpace I)
                (fun q => (C q).branches),
              (∀ q i, IsLocallyConstant (fun x : (C q).domain => lab q i x)) ∧
              (∀ q, A.domain q = (C q).domain) ∧
              (∀ q i x, A.weight q i x = (C q).weight i x) ∧
              (∀ q i x, A.sample q i x =
                ((C q).coframe hloc G e ho hmetric hcutR i x).trans
                  (lab q i x : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))) ∧
              (∀ q x, A.radius q x = Real.sqrt n * τ) ∧ A.HasSubgroupOverlap J := by
  classical
  obtain ⟨η, hη, κ, hκ, hκη, horbit⟩ :=
    exists_uniform_intrinsicRadialFrame_finite_orbit.{0, v, w} n hτ
  refine ⟨η, hη, κ, hκ, hκη, ?_⟩
  intro _ H _ I _ M _ _ _ _ _ _ _ _ _ _ _ g hEnorm K hK hsec p R hR hloc
    G e he ho hframe hmetric he0 hcomp hrad D hD hdiam
  let W := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
  let N := LinearIsometryEquiv.nestedApproximationCount n (η / 2)
  let L := 2 * (64 : ℝ) ^ N * ((W : ℝ) * D)
  change 20 * L < R → K * L ^ 2 ≤ κ → _
  intro hLR hKL
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  obtain ⟨ρ, hρ, hρR, hρlow, hρL, hρK, J, hJ, hJcard, hsep, hnear⟩ :=
    horbit (EuclideanSpace ℝ (Fin n)) H I M hn g hEnorm hK hsec p hR hloc
      G e he ho hframe hmetric he0 hcomp hrad hD (hdiam p) hLR hKL
  have hW : 1 ≤ (W : ℝ) := by
    exact_mod_cast LinearIsometryEquiv.nestedApproximationCount_pos n (3 / 4000)
  have hDρ : 128 * D ≤ ρ := by nlinarith
  have hcutR : ρ / 4 ≤ R := by linarith
  have hloc' : IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞
      (intrinsicFramedExp g hEnorm p)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ / 4)) :=
    fun x => hloc ⟨x, Metric.ball_subset_ball hcutR x.property⟩
  have hcharts (q : M) :
      Nonempty (IntrinsicCutoffChart g hEnorm p (ρ / 4) (ρ / 8) q) :=
    exists_intrinsicCutoffChart g hEnorm G p hD.le (by positivity)
      (by linarith) (by linarith) hdiam hloc'
      (fun x hx => hmetric x (Metric.ball_subset_ball hcutR hx))
      (fun x hx => hcomp x (Metric.ball_subset_ball hcutR hx)) q
  let C (q : M) : IntrinsicCutoffChart g hEnorm p (ρ / 4) (ρ / 8) q :=
    Classical.choice (hcharts q)
  obtain ⟨lab, A, hLC, hdom, hw, hs, hr, hA⟩ :=
    exists_intrinsicWeightedCoframeData_of_charts g hEnorm p hcutR hloc G e he ho
      hmetric C J hτ.le hsep (by linarith) hcluster hnear
  exact ⟨ρ, hcutR, hρ, hρR, hρlow, hρL, hρK, J, hJ, hJcard, hsep,
    C, lab, A, hLC, hdom, hw, hs, hr, hA⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
