/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the affine reference gauge.
-/
import ClassDensity

/-! # The logarithm represents the adapted measure

The exponential recovers the density near the point, where it is positive.
Everything is differentiated in one fixed preferred chart.
-/

noncomputable section
open Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "J" => canonicalRealTangentJ (E := F) (M := V)

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- Recover a local density from its logarithm. The calculation is local
since there is no assertion about positivity outside the chart target. -/
theorem class_log_germ (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    {R : V → ℝ} (hc : Continuous R) (hp : ∀ y, 0 < R y) (v : V) :
    HasVolumeGerm (adaptedVolume h R) E v (Real.exp ∘ (Real.log ∘ adaptedDensity E h R v)) := by
  let c := chartAt F v
  let D := adaptedDensity E h R v
  have hd : ContinuousAt D (c v) := by
    have ht := c.map_source (mem_chart_source F v)
    exact (hc.continuousAt.comp (c.continuousAt_symm ht)).mul
      (continuousAt_const.mul ((MixedTrace.chartGramDensity_continuousOn h c
        (IsManifold.chart_mem_maximalAtlas v) (complexRealBasis (E := F) E)).continuousAt
          (c.open_target.mem_nhds ht)))
  have hv : 0 < D (c v) := by
    unfold D c
    rw [adapted_density_center]
    exact mul_pos (hp v) (klt_coefficient_pos E h v)
  have hi : D =ᶠ[𝓝 (c v)] Real.exp ∘ (Real.log ∘ D) := by
    filter_upwards [hd.eventually (lt_mem_nhds hv)] with y hy
    exact (Real.exp_log hy).symm
  obtain ⟨s, hsub, ho, hvs⟩ := mem_nhds_iff.mp hi.eventually
  refine ⟨s, ho, hvs, ?_⟩
  have hmap := map_adapted_density E h hc v
  dsimp only at hmap
  rw [hmap, restrict_withDensity ho.measurableSet, restrict_withDensity ho.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  exact congrArg ENNReal.ofReal (hsub hz)

end MMPCheck
end
