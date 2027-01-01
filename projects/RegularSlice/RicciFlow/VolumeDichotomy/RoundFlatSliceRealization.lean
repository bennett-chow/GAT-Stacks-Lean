/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RoundFlatCurvature
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
import DifferentialGeometry.Geometry.Metric.Pullback.Product
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition

/-! # Recovering the round-surface times flat-plane metric on the actual ambient slice -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- A positive multiple of the unit round sphere metric times two Euclidean
lines is locally isometric to the slice at every point via one surjective map. -/
def HasRoundSurfaceFlatPlaneRealization
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]
    (G : SmoothRiemannianMetric I P) : Prop :=
  ∃ c : ℝ, ∃ hc : 0 < c, ∃ φ : (SphereTwo × ℝ) × ℝ → P,
    ∃ hφ : IsLocalDiffeomorph (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ φ,
      Function.Surjective φ ∧ localPullMetric G φ hφ =
        (((scaleMetric c hc (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
          (euclideanMetric (E := ℝ))).prod (euclideanMetric (E := ℝ)))

set_option backward.isDefEq.respectTransparency false in
/-- Crossing a local metric isometry with the identity on the Euclidean line
preserves the complete product inner product, including mixed tangent vectors. -/
theorem localPullMetric_product_map_real
    {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric J N) (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) :
    localPullMetric (g.prod (euclideanMetric (E := ℝ))) (Prod.map φ id)
      (isLocalDiffeomorph_prod_real φ hφ) =
      (localPullMetric g φ hφ).prod (euclideanMetric (E := ℝ)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner,SmoothRiemannianMetric.prod_inner,
    SmoothRiemannianMetric.prod_inner]
  erw [localPullMetric_inner g φ hφ x.1 v.1 w.1,
    mfderiv_prodMap (hφ.contMDiff.mdifferentiable (by simp) x.1) mdifferentiableAt_id,
    mfderiv_id]
  rfl

/-- The round-cylinder realization of the classified three-factor and the
specified Gaussian splitting together realize the round-flat ambient metric. -/
theorem roundFlatSlice_of_roundCylinder_factor
    {E H P V K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V K}
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
    (G : SmoothRiemannianMetric I P) (q : SmoothRiemannianMetric J N)
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ P)
    (hprod : Diffeomorph.pullbackMetricCross G Φ = q.prod (euclideanMetric (E := ℝ)))
    {c : ℝ} (hc : 0 < c) (φ : SphereTwo × ℝ → N)
    (hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) J ∞ φ) (hs : Function.Surjective φ)
    (hq : localPullMetric q φ hφ = (scaleMetric c hc
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod (euclideanMetric (E := ℝ))) :
    HasRoundSurfaceFlatPlaneRealization G := by
  let e := Prod.map φ (id : ℝ → ℝ)
  have he := isLocalDiffeomorph_prod_real φ hφ
  have hall := isLocalDiffeomorph_comp Φ.isLocalDiffeomorph he
  refine ⟨c,hc,Φ ∘ e,hall,Φ.surjective.comp (hs.prodMap Function.surjective_id),?_⟩
  rw [← localPullMetric_comp G Φ e Φ.isLocalDiffeomorph he hall,
    ← Diffeomorph.pullbackMetricCross_eq_localPullMetric,hprod,
    localPullMetric_product_map_real q φ hφ,hq]

/-- Vanishing at every point of every positive-order curvature derivative
follows from the surjective local round-flat realization. -/
theorem HasRoundSurfaceFlatPlaneRealization.curvature_norms_zero
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]
    {G : SmoothRiemannianMetric I P} (Hflat : HasRoundSurfaceFlatPlaneRealization G)
    (j : ℕ) (x : P) : curvDerivNorm (j+1) G x = 0 := by
  obtain ⟨c,hc,φ,hφ,honto,he⟩ := Hflat
  obtain ⟨⟨⟨y,z⟩,w⟩,rfl⟩ := honto x
  rw [← curvDerivNorm_localPullMetric G φ hφ,he,curvDerivNorm_prod_real,curvDerivNorm_prod_real,
    curvDerivNorm_scaleMetric]
  have hz := curvDerivNorm_roundFlatMetric_eq_zero (euclideanMetric (E := ℝ))
    (euclideanMetric (E := ℝ)) j ((y,z),w)
  rw [roundFlatMetric,curvDerivNorm_prod_real,curvDerivNorm_prod_real] at hz
  rw [hz,zero_div]

end RicciFlow.VolumeDichotomy

