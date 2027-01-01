/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.NormalizedRoundFlatSlice

/-! # The scalar-one center fixes the extinction time of a fixed cylinder family -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- For the family with sphere scale 2(T-t), scalar one at time zero forces
T=1. The map realizes the actual target metric and is onto. -/
theorem roundCylinder_extinction_time_eq_one
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]
    (q : SmoothRiemannianMetric I P) {T : ℝ} (hT : 0 < T)
    (φ : SphereTwo × ℝ → P)
    (hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) I ∞ φ)
    (hs : Function.Surjective φ)
    (he : localPullMetric q φ hφ =
      (scaleMetric (2 * (T - 0)) (by linarith)
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
          (euclideanMetric (E := ℝ)))
    (x : P) (hx : metricScalarAt q x = 1) : T = 1 := by
  obtain ⟨⟨y,z⟩,hx'⟩ := hs x
  have hval := (metricScalarAt_localPull q φ hφ (y,z)).trans (hx' ▸ hx)
  rw [he,metricScalarAt_productMetric] at hval
  simp only [metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp),
    add_zero,metricScalarAt_scaleMetric,metricScalarAt_roundMetric_eq (by decide : 0 < 2)] at hval
  norm_num at hval
  field_simp [hT.ne'] at hval
  linarith

end RicciFlow.VolumeDichotomy
