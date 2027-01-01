/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RoundFlatSliceRealization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelWitnesses

/-! # The normalization determines the radius of the round two-sphere -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The native scalar-one normalization fixes the two-sphere metric at twice
the unit round metric. The two line factors have their usual Euclidean metrics. -/
theorem HasRoundSurfaceFlatPlaneRealization.normalized_at_scalar_one
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]
    {G : SmoothRiemannianMetric I P} (Hflat : HasRoundSurfaceFlatPlaneRealization G)
    (x : P) (hx : metricScalarAt G x = 1) :
    ∃ φ : (SphereTwo × ℝ) × ℝ → P,
      ∃ hφ : IsLocalDiffeomorph (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ φ,
        Function.Surjective φ ∧ localPullMetric G φ hφ =
          (((scaleMetric 2 (by norm_num)
            (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
            (euclideanMetric (E := ℝ))).prod (euclideanMetric (E := ℝ))) := by
  obtain ⟨c,hc,φ,hφ,hs,he⟩ := Hflat
  obtain ⟨⟨⟨y,z⟩,w⟩,hx'⟩ := hs x
  have hval := (metricScalarAt_localPull G φ hφ ((y,z),w)).trans (hx' ▸ hx)
  rw [he,metricScalarAt_productMetric,metricScalarAt_productMetric] at hval
  simp only [metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp),
    add_zero,metricScalarAt_scaleMetric,metricScalarAt_roundMetric_eq (by decide : 0 < 2)] at hval
  norm_num at hval
  have htwo : c = 2 := by
    field_simp [hc.ne'] at hval
    linarith
  subst c
  exact ⟨φ,hφ,hs,he⟩

end RicciFlow.VolumeDichotomy

