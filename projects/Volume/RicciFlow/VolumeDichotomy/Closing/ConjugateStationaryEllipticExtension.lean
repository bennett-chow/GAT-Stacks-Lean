/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialCubic
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialExtension

/-! # Bounded stationary weak solutions extend smoothly in the spatial chart -/

noncomputable section
open Set MeasureTheory Metric
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
private abbrev V := EuclideanSpace ℝ (Fin 4)
local notation "I" => Fin (Module.finrank ℝ V)

/-- An artificial stationary time variable permits reuse of the checked
variable-coefficient Weyl theorem. The returned spatial representative agrees
at every original regular point, without prescribing values on the deleted set. -/
theorem exists_spatial_extension_of_bounded_stationary_weak_equation_and_cubic_tubes
    {O S : Set V} (openO : IsOpen O) (closedS : IsClosed S)
    {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ} {u : V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) (univ ×ˢ O))
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) (univ ×ˢ O))
    (pos : ∀ z ∈ univ ×ˢ O, (A z).PosDef)
    (meas : letI : MeasurableSpace V := borel V
      AEStronglyMeasurable (fun z : ℝ × V => u z.2)
        ((volume : Measure ℝ).prod (modelHaar (E := V))))
    (bounded : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ x ∈ K, ‖u x‖ ≤ B)
    (weak : letI : MeasurableSpace V := borel V
      StationaryPotentialDistributionalEquation (modelHaar (E := V)) A β 0
        (fun z => u z.2) ((univ ×ˢ O) \ (Prod.snd ⁻¹' S)))
    (off : ContinuousOn u (O \ S)) {p : V} (hp : p ∈ O) :
    ∃ (U : Set V) (v : V → ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ContDiffOn ℝ ∞ v U ∧ EqOn u v (U \ S) := by
  have op : IsOpen (univ ×ˢ O : Set (ℝ × V)) := isOpen_univ.prod openO
  have bound : ∀ K : Set (ℝ × V), IsCompact K → K ⊆ univ ×ˢ O →
      ∃ B, ∀ z ∈ K, ‖u z.2‖ ≤ B := by
    intro K compact sub
    obtain ⟨B, bound⟩ := bounded (Prod.snd '' K) (compact.image continuous_snd)
      (by rintro x ⟨z, hz, rfl⟩; exact (sub hz).2)
    exact ⟨B, fun z hz => bound z.2 ⟨z, hz, rfl⟩⟩
  have full := stationaryPotentialDistributionalEquation_of_cubic_spatial_tubes
    (c := (0 : ℝ × V → ℝ)) (u := fun z => u z.2)
    op hR tube sA sB contDiffOn_const meas bound
    (by simpa only [closedS.closure_eq] using weak)
  have offSpace : ContinuousOn (fun z : ℝ × V => u z.2)
      ((univ ×ˢ O) \ (Prod.snd ⁻¹' S)) := by
    exact off.comp continuous_snd.continuousOn (fun z hz => ⟨hz.1.2, hz.2⟩)
  obtain ⟨W, w, openW, center, sub, smooth, _, equal⟩ :=
    exists_smooth_potential_extension_on_regular_complement
      (c := (0 : ℝ × V → ℝ)) (u := fun z => u z.2) op closedS sA sB
      contDiffOn_const pos full offSpace ((0 : ℝ), p) ⟨mem_univ 0, hp⟩
  let U := (fun x : V => ((0 : ℝ), x)) ⁻¹' W
  refine ⟨U, fun x => w ((0 : ℝ), x), openW.preimage (by fun_prop), center,
    (fun x hx => (sub hx).2), ?_, ?_⟩
  · exact smooth.comp (by fun_prop : ContDiffOn ℝ ∞ (fun x : V => ((0 : ℝ), x)) U)
      (fun x hx => hx)
  · intro x hx
    exact equal ⟨hx.1, hx.2⟩

end RicciFlow.VolumeDichotomy.Closing
