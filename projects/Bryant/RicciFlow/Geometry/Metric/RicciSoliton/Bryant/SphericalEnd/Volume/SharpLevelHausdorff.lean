/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.SharpLevelArea
import RicciFlow.Analysis.Integration.Measure.RiemannianImmersionArea

/-! # Ambient three-dimensional Hausdorff measure of spherical potential levels -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Topology ContDiff Manifold ENNReal
namespace BryantBlueprint.NormalEndChart
private abbrev V := Euc 4
private abbrev S := sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩

/-- The normalized ambient Hausdorff measure of the actual physical hypersurface
equals the volume of its induced metric, including its precise dimensional constant. -/
theorem hausdorff_level_eq_induced (s : Ioi C.start) :
    riemannianHausdorffMeasure g 3 {x | f x = s} =
      riemannianVolumeMeasure (𝓡 3) S (C.inducedLevelMetric s) univ := by
  let m := riemannianVolumeMeasure (𝓡 3) S (C.inducedLevelMetric s)
  have hf := C.levelSphereMap_smooth s.2
  have hi : Function.Injective (C.levelSphereMap s) := by
    intro q w h
    have H := C.chart.injOn (C.ray_mem s.2 (norm_eq_of_mem_sphere q))
      (C.ray_mem s.2 (norm_eq_of_mem_sphere w)) h
    exact Subtype.ext (smul_right_injective V (C.start_pos.trans s.2).ne' H)
  have h := map_riemannianVolumeMeasure_eq_hausdorff_restrict (C.inducedLevelMetric s) g hf
    ((hf.continuous.isClosedEmbedding hi).isEmbedding)
    (fun q v w => (C.inducedLevelMetric_inner s q v w).symm)
  have hv := congrArg (fun μ : Measure M => μ univ) h
  rw [Measure.restrict_apply_univ, C.range_levelSphereMap_eq s.2,
    Measure.map_apply hf.continuous.measurable MeasurableSet.univ, preimage_univ] at hv
  exact hv.symm

/-- Sharp two-sided area comparison, read in the ambient soliton metric on the entire level. -/
theorem UniformRoundLimit.hausdorff_area_three_halves (hr : C.UniformRoundLimit) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      c * s ^ (3 / 2 : ℝ) ≤ (riemannianHausdorffMeasure g 3).real {x | f x = s} ∧
      (riemannianHausdorffMeasure g 3).real {x | f x = s} ≤ K * s ^ (3 / 2 : ℝ) := by
  obtain ⟨c,hc,K,hK,h⟩ := hr.level_area_three_halves C
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop C.start] with s hs ht
  simpa only [measureReal_def,C.hausdorff_level_eq_induced ⟨s,ht⟩] using hs ht

end BryantBlueprint.NormalEndChart
