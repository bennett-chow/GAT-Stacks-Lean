/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalSliceShrinker
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalEntropyThreshold
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPairAll

/-! # The shrinker equation on any marked slice of positive original radius -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ

/-- Positive original curvature radius at a negative time supplies an interior
convergence chart at that very time through each point. -/
theorem RadiusAtlas.exists_interior_chart_of_radius_pos {t : ℝ} (ht : t < 0)
    (y : (V).flow.Slice ⟨t, mem_Iic.mpr ht.le⟩) (hy : 0 < D.radius ⟨⟨t, ht.le⟩, y⟩) :
    ∃ (i : D.chartIndex) (hi : t ∈ interior (D.chart i).lim.times)
      (z : (D.chart i).lim.Carrier), (D.chart i).lim.slice ⟨t,interior_subset hi⟩ z = y := by
  obtain ⟨i,⟨z,⟨w,hw⟩⟩,h⟩ := D.mem_chart_of_positive_radius ⟨⟨t, ht.le⟩, y⟩ ht hy
  have hw' : w = t := congrArg (fun q : (V).flow.SpaceTime => (q.time : ℝ)) h
  subst w
  exact ⟨i,(D.chart i).mem_interior_times D.setting z hw (mem_Iic.mpr le_rfl) ht,
    z,eq_of_heq (SpaceTime.mk.inj h).2⟩

/-- A smooth model of the whole regular slice inherits the shrinking equation
with coefficient (1/(-2t)) from the actual four-dimensional physical tangent. -/
theorem RadiusAtlas.shrinker_of_regular_slice_marking
    {Y H : Type*} {N : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NeZero (Module.finrank ℝ Y)] [TopologicalSpace H] {I : ModelWithCorners ℝ Y H}
    [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric I N) (t : Iio (0 : ℝ))
    (e : (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩ ≃ₜ N)
    (he : ∀ x y, edist x y = riemannianEDistOf g (e x) (e y))
    (hr : ∀ x, 0 < D.radius ⟨⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩, x⟩) :
    ∃ k : C^∞⟮I, N; ℝ⟯, gradientRicciSoliton g k (1 / (-(t : ℝ))) := by
  obtain ⟨k,_,hk⟩ := D.shrinker_on_smooth_slice g t e he (by
    intro y
    obtain ⟨i,hi,z,hz⟩ := D.exists_interior_chart_of_radius_pos t.2 (e.symm y) (hr _)
    exact ⟨i,hi,z,(congrArg e hz).trans (e.apply_symm_apply _)⟩)
  exact ⟨k,hk⟩

end BryantBlueprint.PhysicalSourceSlabs
