/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.StaticCurvatureJetConvergence
import RicciFlow.VolumeDichotomy.RegularComparisonProbes
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! All intrinsic curvature derivative norms on actual regular comparison charts. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
  [IsManifold (𝓡 d) ∞ D] [T2Space D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable
  {g : SmoothRiemannianMetric (𝓡 d) D} {p : D}
  {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set D → ℝ}

/-- The actual closed-source curvature norms at embedded points converge to
the intrinsic norm on the original regular chart, at every derivative order. -/
theorem RegularSliceComparison.curvDerivNorm_tendsto
    (c : RegularSliceComparison g p G ν m) (r : ℕ) :
    Tendsto (fun i => curvDerivNorm r (G (c.seq i)) (c.embed i ⟨p,c.contains⟩)) atTop
      (𝓝 (curvDerivNorm r (g.restrictOpen c.domain) ⟨p,c.contains⟩)) := by
  let x : c.domain := ⟨p,c.contains⟩
  have hc := curvDerivNorm_tendsto_of_metricCInf
    (g.restrictOpen c.domain) (g.restrictOpen c.domain)
    (fun i => localPullMetric (G (c.seq i)) (c.embed i) (c.localDiffeo i)) c.metric r x
  simpa only [curvDerivNorm_localPullMetric] using hc

omit [FiniteDimensional ℝ E] [T2Space N] in
/-- The comparison uses actual local diffeomorphisms, so its regular chart
has exactly the dimension of the closed source. -/
theorem RegularSliceComparison.dimension_eq
    (c : RegularSliceComparison g p G ν m) : d = Module.finrank ℝ E := by
  let e := (c.localDiffeo 0 ⟨p,c.contains⟩).mfderivToContinuousLinearEquiv (by simp)
  have h := e.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E at h
  simpa only [finrank_euclideanSpace_fin] using h
end RicciFlow.VolumeDichotomy
