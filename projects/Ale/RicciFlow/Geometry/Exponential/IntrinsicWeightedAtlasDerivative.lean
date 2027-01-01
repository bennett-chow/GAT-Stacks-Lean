/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicCutoffDerivative
import RicciFlow.Geometry.Metric.OrthonormalFrame.ManifoldWeightedBound

/-! # Actual derivative bound for the constructed intrinsic weighted atlas

The same retained inverse charts, normalized weights, and locally constant
labels enter the center estimate. Both derivative slots use an actual tangent
parametrization contracting for the original metric. No noncollapse estimate
or branch-count factor enters the bound.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
variable {n : ℕ}
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)))
  (e : ∀ x : (EuclideanSpace ℝ (Fin n)), (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] TangentSpace 𝓘(ℝ,
    (EuclideanSpace ℝ (Fin n))) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R, ∀ v w : (EuclideanSpace ℝ (Fin
    n)),
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)

/-- Full two-slot Levi-Civita derivative estimate for the same weighted atlas
assembled from actual exponential inverse branches and their correction labels. -/
theorem sqrt_sum_norm_covariantDerivative_intrinsicWeightedAtlas_le
    {r c : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (he : ∀ w, ContMDiff 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, (EuclideanSpace ℝ (Fin
      n)))).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ
        (Fin n)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hframe : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R, ∀ X w : (EuclideanSpace ℝ
      (Fin n)),
      let Z := (LeviCivita G) (fun y => e y w) x ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hlower : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R, ∀ v : (EuclideanSpace ℝ (Fin
      n)),
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v)
    (C : ∀ q : M, IntrinsicCutoffChart g hEnorm p r c q)
    (J : Subgroup ((EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))) (L : ∀ q, (C
      q).branches → M → J)
    (hL : ∀ q i, IsLocallyConstant (fun x : (C q).domain => L q i x))
    (A : FiberBundle.WeightedCoframeData I (Fin n) (TangentSpace I)
      (fun q => (C q).branches))
    (hdom : ∀ q, A.domain q = (C q).domain)
    (hweight : ∀ q i x, A.weight q i x = (C q).weight i x)
    (hsample : ∀ q i x, A.sample q i x =
      ((C q).coframe hloc G e ho hmetric hrR i x).trans (L q i x : (EuclideanSpace ℝ (Fin n))
        ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))))
    {δ : ℝ} (hδ : 0 ≤ δ) (hradius : ∀ q x, A.radius q x = δ)
    (q : M) {x : M} (hx : x ∈ (C q).domain)
    (T : (EuclideanSpace ℝ (Fin n)) →L[ℝ] TangentSpace I x)
    (hT : ∀ v : (EuclideanSpace ℝ (Fin n)), g.inner x (T v) (T v) ≤ ‖v‖^2) :
    letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
    Real.sqrt (∑ j, ∑ k, ‖(LeviCivita g)
      (fun y => (A.centerAtlas.coframe q y).symm (EuclideanSpace.single k 1))
        x (T (EuclideanSpace.single j 1))‖ ^ 2) ≤
      (1 - δ)⁻¹ * ((n : ℝ) * (36 * K * r) + δ *
        (4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ)^n / c)) := by
  classical
  let : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
  have hmc : (LeviCivita g).IsMetricCompatible := by
    apply (CovariantDerivative.isMetricCompatible_iff _).mpr
    intro y X σ τ _ hσ hτ
    simp only [hEnorm.inner_eq]
    exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X y)
  have hnorm (y : M) (z : TangentSpace I y) : Real.sqrt (g.inner y z z) = ‖z‖ := by
    rw [← hEnorm.inner_eq, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have hs (i : (C q).branches) (v w : (EuclideanSpace ℝ (Fin n))) :
      ‖(LeviCivita g) (fun y => (A.sample q i y).symm w) x (T v)‖ ≤
        36 * K * r * ‖v‖ * ‖w‖ := by
    have hh := (C q).sqrt_inner_covariantDerivative_corrected_coframe_le
      hloc G e ho hmetric hrR he hK hframe hlower i J (L q i) (hL q i) hx T hT v w
    dsimp only at hh
    rw [hnorm] at hh
    simpa only [hsample] using hh
  have hw : ∑ i, ‖(mvfderiv I (A.weight q i) x).comp T‖ ≤
      4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ)^n / c := by
    have hh := (C q).weight_derivative x hx T hT
    have heq (i : (C q).branches) : A.weight q i = (C q).weight i :=
      funext (hweight q i)
    simp only [heq]
    convert hh using 1
    · rfl
    · simp only [finrank_euclideanSpace_fin]
  have hh := A.sqrt_sum_norm_covariantDerivative_centerAtlas_le_of_bounds hmc q
    (by simpa only [hdom] using hx) T (mul_nonneg (mul_nonneg (by norm_num) hK) hr)
    (by simpa only [hradius] using hδ) hs hw
  simpa only [Fintype.card_fin, hradius] using hh

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
