/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffSpacetimePairing
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The smooth potential term in stationary singular-set cutoff removal -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- A smooth zeroth-order potential introduces no derivative cutoff cost. Local
boundedness of the field and vanishing spatial cutoff mass suffice, with the
same compact spacetime test and the literal product measure. -/
theorem spatial_cutoff_potential_pairing_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [SFinite ν]
    {Ω : Set (ℝ × E)} (op : IsOpen Ω) {c φ u : ℝ × E → ℝ}
    (sc : ContDiffOn ℝ ∞ c Ω) (sφ : ContDiff ℝ ∞ φ)
    (compact : HasCompactSupport φ) (sub : tsupport φ ⊆ Ω)
    (meas : AEStronglyMeasurable u ((volume : Measure ℝ).prod ν))
    (bounded : ∃ B, ∀ z ∈ tsupport φ, ‖u z‖ ≤ B)
    {h : ℕ → E → ℝ} (mh : ∀ n, Measurable (h n))
    (integrable : ∀ᶠ n in atTop, Integrable (fun x => ‖h n x‖) ν)
    (small : Tendsto (fun n => ∫ x, ‖h n x‖ ∂ν) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, Integrable (fun z => u z * c z * (φ z * h n z.2))
      ((volume : Measure ℝ).prod ν)) ∧
    Tendsto (fun n => ∫ z, u z * c z * (φ z * h n z.2)
      ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0) := by
  let a := fun z => c z * φ z
  have sa : ContDiff ℝ ∞ a :=
    (sc.mul sφ.contDiffOn).contDiff_of_tsupport_subset op
      (tsupport_mul_subset_right.trans sub)
  have ha : tsupport a ⊆ tsupport φ := tsupport_mul_subset_right
  have result := spatial_cutoff_pairing_tendsto_zero sa.continuous
    (compact.of_isClosed_subset (isClosed_tsupport _) ha) meas
    (by obtain ⟨B,hB⟩ := bounded; exact ⟨B,fun z hz => hB z (ha hz)⟩)
    mh (fun _ _ => le_rfl) integrable small
  simpa only [a,mul_assoc] using result

end RicciFlow.VolumeDichotomy.Closing
