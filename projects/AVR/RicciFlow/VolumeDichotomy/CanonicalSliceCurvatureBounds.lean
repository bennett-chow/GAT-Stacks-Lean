/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OriginalCurvatureControls
import RicciFlow.VolumeDichotomy.RegularSliceCurvatureOperator

/-! # Intrinsic all-order curvature estimates for every point of the canonical slice metric -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold
namespace RicciFlow.VolumeDichotomy
universe u

/-- The same constants from the original shrinker bound all spatial covariant
derivatives in the entire canonical metric of every interior slice. -/
theorem HasRegularCurvatureEstimates.slice_bounds {h : ℝ} {F : MetricFlow.{u} (Iio h)}
    (H : HasRegularCurvatureEstimates F) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧ ∀ (t : ℝ) (n : ℕ) (y : SliceManifold F t n) (j : ℕ),
      curvDerivNorm j (SliceManifold.metric F t n) y ≤
        Cj j * (metricScalarAt (SliceManifold.metric F t n) y)^((1 : ℝ)+(j : ℝ)/2) := by
  obtain ⟨Cj,_,hCj,_,hb⟩ := H
  refine ⟨Cj,hCj,?_⟩
  intro t n y j
  obtain ⟨φ,⟨ht,hd⟩,x,rfl⟩ := y.exists_eq_toSliceManifold
  let G := SliceManifold.metric F t n
  let e := φ.toSliceManifold ht hd
  have he := φ.isLocalDiffeomorph_toSliceManifold ht hd
  have hs := metricScalarAt_localPull G e he x
  have hj := curvDerivNorm_localPullMetric G e he j x
  rw [φ.localPullMetric_sliceMetric ht hd] at hs hj
  exact hj ▸ hs ▸ (hb φ t ht x).1 j

end RicciFlow.VolumeDichotomy
