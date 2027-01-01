/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Soul.PositiveEuclidean
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! Positive complete noncompact surfaces are diffeomorphic to the plane.
The source model may be any two-dimensional real normed space.
No orientability assumption or choice of orientation is needed. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.VolumeDichotomy

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N]
  [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

/-- Total convexity expressed using the metric connection, without a separately
chosen ambient distance instance. -/
def SurfaceTotallyConvex
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (S : Set N) : Prop :=
  ∀ {γ : ℝ → N} {a b : ℝ}, a ≤ b →
    Geodesic.IsGeodesicOn (I := 𝓘(ℝ, E))
      g γ (Icc a b) → ContinuousOn γ (Icc a b) →
    γ a ∈ S → γ b ∈ S → MapsTo γ (Icc a b) S

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The exact positive-scalar, complete, noncompact surface hypotheses imply
an actual smooth diffeomorphism with Euclidean two-space. -/
private theorem positive_surface_plane_and_exhaustion
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hdim : Module.finrank ℝ E = 2)
    (hcomplete : RiemannianMetricComplete g)
    (hpos : ∀ x, 0 < metricScalarAt g x)
    (hnoncompact : ¬ IsCompact (univ : Set N)) :
    ∃ p : N, ∃ e : N ≃ₘ⟮𝓘(ℝ, E),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2), e p = 0 ∧
      ∃ K : CompactExhaustion N, ∀ n, SurfaceTotallyConvex g (K n) := by
  classical
  let I := 𝓘(ℝ, E)
  let : NeZero (Module.finrank ℝ E) :=
    ⟨by rw [hdim]; norm_num⟩
  let : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let : T3Space N := inferInstance
  let : T2Space (TangentBundle I N) := inferInstance
  let : NoncompactSpace N := ⟨hnoncompact⟩
  let : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : N => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let : PseudoEMetricSpace N :=
    (EMetricSpace.ofRiemannianMetric I N).toPseudoEMetricSpace
  let : MetricSpace N := EMetricSpace.toMetricSpace (fun x y => by
    change riemannianEDistOf g x y ≠ (⊤ : ENNReal)
    exact riemannianEDistOf_ne_top g x y)
  let : PseudoEMetricSpace N :=
    (inferInstance : MetricSpace N).toEMetricSpace.toPseudoEMetricSpace
  let : IsRiemannianManifold I N := ⟨fun _ _ => rfl⟩
  let : CompleteSpace N := hcomplete.complete
  have hmetric : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have hsec : HasPositiveSectionalCurvature g := by
    intro x v w hvw
    rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two g hdim]
    rw [g.symm x w v, ← pow_two]
    exact mul_pos (div_pos (hpos x) (by norm_num)) (gram_determinant_pos g x v w hvw)
  obtain ⟨p, e, he⟩ := exists_diffeomorph_euclidean_of_positiveSectionalCurvature
    g hmetric hsec hdim
  have hnsec := hsec.toNonnegative
  let K : CompactExhaustion N :=
    { toFun := fun n => rayBusemannSublevel p (n : ℝ)
      isCompact' := fun n => isCompact_rayBusemannSublevel g hmetric hnsec p n
      subset_interior_succ' := fun n => rayBusemannSublevel_subset_interior p (by
        exact_mod_cast Nat.lt_succ_self n)
      iUnion_eq' := iUnion_rayBusemannSublevel p }
  exact ⟨p, e, he, K, fun n => isTotallyConvex_rayBusemannSublevel g hmetric hnsec p n⟩

/-- A complete positive noncompact surface is smoothly diffeomorphic to the plane. -/
theorem positive_surface_diffeomorph_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hdim : Module.finrank ℝ E = 2)
    (hcomplete : RiemannianMetricComplete g)
    (hpos : ∀ x, 0 < metricScalarAt g x)
    (hnoncompact : ¬ IsCompact (univ : Set N)) :
    ∃ p : N, ∃ e : N ≃ₘ⟮𝓘(ℝ, E),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2), e p = 0 := by
  obtain ⟨p, e, he, _⟩ := positive_surface_plane_and_exhaustion g hdim hcomplete hpos hnoncompact
  exact ⟨p, e, he⟩

/-- Intrinsic totally convex compact exhaustion; no boundary regularity is asserted. -/
theorem positive_surface_totallyConvex_compactExhaustion
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hdim : Module.finrank ℝ E = 2)
    (hcomplete : RiemannianMetricComplete g)
    (hpos : ∀ x, 0 < metricScalarAt g x)
    (hnoncompact : ¬ IsCompact (univ : Set N)) :
    ∃ K : CompactExhaustion N, ∀ n, SurfaceTotallyConvex g (K n) := by
  obtain ⟨_, _, _, K, hK⟩ := positive_surface_plane_and_exhaustion g hdim hcomplete hpos hnoncompact
  exact ⟨K, hK⟩

end RicciFlow.VolumeDichotomy
