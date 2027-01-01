/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceForwardInverseJets
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalPullback

/-! # Metric coefficients after inversion of a physical comparison chart -/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Pull the actual row metrics through the forward inverse in an adapted gauge.
All forward metric derivatives then converge on compacts of the fixed neighborhood. -/
theorem closedForward_metric_jets_on_physical_core
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V Z : Set E} (uOpen : IsOpen U) (vOpen : IsOpen V) (zOpen : IsOpen Z)
    (uCompact : IsCompact (closure U)) (vCompact : IsCompact (closure V))
    (uz : U ⊆ Z) (vz : closure V ⊆ Z)
    (π Φ : ℕ → E → E) (smooth : ∀ i, ContDiffOn ℝ ∞ (π i) Z)
    (backward : MapCInfConvergenceOnCompacts Z π id)
    (inverse : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (Φ i) U ∧ MapsTo (Φ i) U V ∧
      ∀ x ∈ U, π i (Φ i x) = x)
    (G : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (sG : ∀ i, ContDiffOn ℝ ∞ (G i) Z) (sg : ContDiffOn ℝ ∞ g Z)
    (metric : MapCInfConvergenceOnCompacts Z G g) :
    MapCInfConvergenceOnCompacts U
      (fun i z => pullbackForm (G i (Φ i z), fderiv ℝ (Φ i) z)) g := by
  have forward := closedRegularSlice_forward_inverse_jets_of_retraction uOpen vOpen zOpen
    uCompact vCompact vz π Φ smooth backward inverse
  have mapped := forward.pullbackForm_comp_fderiv_locally zOpen metric
    (fun _ _ inc => ⟨U,uOpen,inc,Subset.rfl,inverse.mono fun _ h =>
      ⟨h.1,fun _ hx => vz (subset_closure (h.2.1 hx))⟩⟩)
    contDiffOn_id sG sg (fun _ hx => uz hx)
  apply mapped.congr uOpen (fun _ _ _ => rfl)
  intro z _
  ext v w
  simp only [id_eq,fderiv_id,pullbackForm_apply,ContinuousLinearMap.id_apply]

end RicciFlow.VolumeDichotomy
