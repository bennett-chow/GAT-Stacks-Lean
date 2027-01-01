/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialWeyl
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffPointwiseHeat

/-! # Recovering the actual slice-continuous field from the potential Weyl representative -/

noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)

/-- The smooth representative is the actual field, including every point of
the closed deleted set, by spatial-slice continuity and density of its complement. -/
theorem contDiffOn_of_stationaryPotentialDistributionalEquation {Ω : Set X} (op : IsOpen Ω)
    {C : Set E} (closed : IsClosed C) (dense : Dense Cᶜ)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {c u : X → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (weak : StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω)
    (off : ContinuousOn u (Ω \ (Prod.snd ⁻¹' C)))
    (slices : ∀ t, ContinuousOn (fun x => u (t, x)) (Prod.mk t ⁻¹' Ω)) :
    ContDiffOn ℝ ∞ u Ω := by
  intro z hz
  obtain ⟨W,w,openW,inside,sub,smooth,ae⟩ :=
    euclideanPotentialParabolicWeyl op sA sB sc pos weak z hz
  have same := eqOn_of_spatial_continuity_off_dense_complement
    (μ := (volume : Measure ℝ).prod (modelHaar (E := E))) openW closed dense
    smooth.continuousOn (off.mono (sdiff_subset_sdiff_left sub))
    (fun t => (slices t).mono (preimage_mono sub)) ae
  exact ((smooth.congr same).contDiffAt (openW.mem_nhds inside)).contDiffWithinAt

end RicciFlow.VolumeDichotomy.Closing
