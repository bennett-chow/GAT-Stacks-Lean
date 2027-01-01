/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the local laws of the prescribed volume.
-/
import CanonicalMeasure

/-! # Shrinking a chart neighborhood in the local measure test -/

noncomputable section
open Manifold ComplexManifold MeasureTheory Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- Only the germ of the density at the chart center matters. -/
theorem volume_germ_change {μ : Measure V} {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {v : V} {D D' : F → ℝ} (h : HasVolumeGerm μ E v D)
    (he : D =ᶠ[𝓝 (chartAt F v v)] D') : HasVolumeGerm μ E v D' := by
  obtain ⟨s, hs, hv, hm⟩ := h
  obtain ⟨t, ht, ho, hv'⟩ := mem_nhds_iff.mp he.eventually
  have heq := congrArg (fun ρ : Measure F => ρ.restrict t) hm
  rw [Measure.restrict_restrict ho.measurableSet, Measure.restrict_restrict ho.measurableSet] at heq
  refine ⟨t ∩ s, ho.inter hs, ⟨hv', hv⟩, heq.trans ?_⟩
  have hts := (ho.inter hs).measurableSet
  rw [restrict_withDensity hts, restrict_withDensity hts]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hts] with z hz
  exact congrArg ENNReal.ofReal (ht hz.1)

end MMPCheck
end
