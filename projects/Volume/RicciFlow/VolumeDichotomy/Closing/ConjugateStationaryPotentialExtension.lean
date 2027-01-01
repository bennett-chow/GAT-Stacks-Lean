/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialWeyl
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffPointwiseHeat

/-! # Smooth extension without prescribing values on the deleted set -/

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "I" => Fin (Module.finrank ℝ E)
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

/-- A smooth local representative agrees with the original density at every
regular point. No continuity of arbitrarily assigned values on the deleted
set is needed to construct this extension of the actual regular density. -/
theorem exists_smooth_potential_extension_on_regular_complement
    {Ω : Set X} (op : IsOpen Ω) {C : Set E} (closed : IsClosed C)
    {A : X → Matrix I I ℝ} {β : X → I → ℝ} {c u : X → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (weak : StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω)
    (off : ContinuousOn u (Ω \ (Prod.snd ⁻¹' C))) (z : X) (hz : z ∈ Ω) :
    ∃ (W : Set X) (w : X → ℝ), IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ ∞ w W ∧ u =ᵐ[(μ).restrict W] w ∧
      EqOn u w (W \ (Prod.snd ⁻¹' C)) := by
  obtain ⟨W,w,openW,inside,sub,smooth,ae⟩ :=
    euclideanPotentialParabolicWeyl op sA sB sc pos weak z hz
  refine ⟨W,w,openW,inside,sub,smooth,ae,?_⟩
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset ae)
    (openW.sdiff (closed.preimage continuous_snd))
    (off.mono (sdiff_subset_sdiff_left sub)) (smooth.continuousOn.mono sdiff_subset)

end RicciFlow.VolumeDichotomy.Closing
