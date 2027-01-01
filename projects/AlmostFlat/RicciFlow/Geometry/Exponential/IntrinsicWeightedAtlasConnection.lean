/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicWeightedAtlasDerivative
import RicciFlow.Geometry.Connection.CoframeFlatness
import RicciFlow.Geometry.Connection.TorsionNorm

/-! # Flat metric connection with the actual intrinsic weighted-atlas torsion bound

The finite orthogonal overlap constructs one smooth metric-compatible flat
connection. Its local center frames are parallel, and their actual Levi-Civita
derivative controls its ordered full torsion norm with the exact factor two.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection Curvature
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

/-- The same actual weighted atlas produces a smooth flat metric connection
with a quantitative ordered full torsion estimate in its orthonormal frames. -/
theorem exists_flat_metric_connection_intrinsicWeightedAtlas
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
    (hJ : (J : Set (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n))).Finite)
    (hL : ∀ q i, IsLocallyConstant (fun x : (C q).domain => L q i x))
    (A : FiberBundle.WeightedCoframeData I (Fin n) (TangentSpace I)
      (fun q => (C q).branches))
    (hdom : ∀ q, A.domain q = (C q).domain)
    (hweight : ∀ q i x, A.weight q i x = (C q).weight i x)
    (hsample : ∀ q i x, A.sample q i x =
      ((C q).coframe hloc G e ho hmetric hrR i x).trans (L q i x : (EuclideanSpace ℝ (Fin n))
        ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))))
    {δ : ℝ} (hδ : 0 ≤ δ) (hradius : ∀ q x, A.radius q x = δ)
    (hoverlap : A.HasSubgroupOverlap J) :
    letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
    ∃ D : CovariantDerivative I (EuclideanSpace ℝ (Fin n)) (TangentSpace I : M → Type _),
      ∃ hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞,
        letI := hD
        D = A.centerAtlas.covariantDerivative ∧
        D.IsMetricCompatible ∧ (∀ x, riemannOp D x = 0) ∧
        (∀ q w x, x ∈ (C q).domain →
          D (fun y => (A.centerAtlas.coframe q y).symm w) x = 0) ∧
        ∀ q x, x ∈ (C q).domain →
          Real.sqrt (∑ j, ∑ k, ‖D.torsion x
            ((A.centerAtlas.coframe q x).symm (EuclideanSpace.single j 1))
            ((A.centerAtlas.coframe q x).symm (EuclideanSpace.single k 1))‖ ^ 2) ≤
            2 * ((1 - δ)⁻¹ * ((n : ℝ) * (36 * K * r) + δ *
              (4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ)^n / c))) := by
  classical
  let : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
  have hA := A.centerAtlas.hasLocallyConstantTransitions_of_finite J hJ
    (fun q q' x hx hx' => A.centerAtlas_transition_mem J hoverlap q q' hx hx')
  let D := A.centerAtlas.covariantDerivative
  have hD := A.centerAtlas.contMDiffCovariantDerivative hA
  let := hD
  have hparallel := A.centerAtlas.covariantDerivative_frame_eq_zero hA
  refine ⟨D, hD, rfl, A.centerAtlas.isMetricCompatible_covariantDerivative,
    A.centerAtlas.riemannOp_covariantDerivative_eq_zero hA, ?_, ?_⟩
  · intro q w x hx
    exact hparallel q w (by change x ∈ A.domain q; rw [hdom]; exact hx)
  intro q x hx
  have hxA : x ∈ A.domain q := by simpa only [hdom] using hx
  let X (j : Fin n) (y : M) := (A.centerAtlas.coframe q y).symm (EuclideanSpace.single j 1)
  have hX (j : Fin n) : MDifferentiableAt I I.tangent (T% (X j)) x :=
    ((A.centerAtlas.smooth q _).contMDiffAt
      ((A.isOpen_domain q).mem_nhds hxA)).mdifferentiableAt (by simp)
  have hp (j : Fin n) : D (X j) x = 0 := hparallel q _ hxA
  have hN : (LeviCivita g).torsion x = 0 := by
    rw [LeviCivita_torsion_eq_zero]
    rfl
  have hnorm (z : TangentSpace I x) :
      (∑ k : Fin n, (inner ℝ z (X k x)) ^ 2) = ‖z‖ ^ 2 := by
    simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, X] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).map (A.centerAtlas.coframe q x).symm).sum_sq_inner_left z
  have htor := D.sqrt_sum_sq_torsion_le_two_mul_sqrt_sum_sq_of_parallel (LeviCivita g)
    x (innerSL ℝ) X (fun k => X k x) hX hp hN
  change Real.sqrt (∑ j, ∑ k, ∑ l, (inner ℝ (D.torsion x (X j x) (X k x)) (X l x)) ^ 2) ≤
    2 * Real.sqrt (∑ j, ∑ k, ∑ l,
      (inner ℝ ((LeviCivita g) (X k) x (X j x)) (X l x)) ^ 2) at htor
  simp_rw [hnorm] at htor
  have hT (v : EuclideanSpace ℝ (Fin n)) :
      g.inner x ((A.centerAtlas.coframe q x).symm v)
        ((A.centerAtlas.coframe q x).symm v) ≤ ‖v‖ ^ 2 := by
    rw [← hEnorm.inner_eq, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have hb := sqrt_sum_norm_covariantDerivative_intrinsicWeightedAtlas_le
    g hEnorm p hloc G e ho hmetric hr hrR he hK hframe hlower C J L hL A
      hdom hweight hsample hδ hradius q hx
      (A.centerAtlas.coframe q x).symm.toContinuousLinearEquiv.toContinuousLinearMap hT
  exact htor.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
