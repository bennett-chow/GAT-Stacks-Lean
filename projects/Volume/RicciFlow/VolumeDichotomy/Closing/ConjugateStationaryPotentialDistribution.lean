/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryAdjointRemoval
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialOperator
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialAdjoint

/-! # The full distributional equation after smooth-potential cutoff removal -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "I" => Fin (Module.finrank ℝ E)

/-- Distributional equation for the literal forward operator
`∂t − A:D² + β·D + c`, with compactly supported smooth tests. -/
def StationaryPotentialDistributionalEquation (ν : Measure E)
    (A : ℝ × E → Matrix I I ℝ) (β : ℝ × E → I → ℝ)
    (c u : ℝ × E → ℝ) (Ω : Set (ℝ × E)) : Prop :=
  LocallyIntegrableOn u Ω ((volume : Measure ℝ).prod ν) ∧
    ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z, u z * stationaryPotentialAdjoint A β c φ z
        ∂(volume : Measure ℝ).prod ν) = 0

/-- A smooth zeroth-order potential is retained exactly when the stationary
singular set is removed. No new gradient or cutoff cost is assumed. -/
theorem stationaryPotentialDistributionalEquation_of_spatial_cutoffs
    {ν : Measure E} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {Ω : Set (ℝ × E)} (op : IsOpen Ω) {S : Set E}
    {A : ℝ × E → Matrix I I ℝ} {β : ℝ × E → I → ℝ} {c u : ℝ × E → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω)
    (meas : AEStronglyMeasurable u ((volume : Measure ℝ).prod ν))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (weak : StationaryPotentialDistributionalEquation ν A β c u
      (Ω \ (Prod.snd ⁻¹' closure S)))
    {h : ℕ → E → ℝ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (sh : ∀ n, ContDiff ℝ ∞ (h n))
    (one : ∀ n x, x ∈ thickening (r n) S → h n x = 1)
    (jets : ∀ v w : E,
      let cost n x := ‖h n x‖ + ‖fderiv ℝ (h n) x v‖ +
        ‖fderiv ℝ (fderiv ℝ (h n)) x v w‖
      (∀ᶠ n in atTop, Integrable (cost n) ν) ∧
        Tendsto (fun n => ∫ x, cost n x ∂ν) atTop (𝓝 0)) :
    StationaryPotentialDistributionalEquation ν A β c u Ω := by
  have localInt : LocallyIntegrableOn u Ω ((volume : Measure ℝ).prod ν) := by
    apply (locallyIntegrableOn_iff op.isLocallyClosed).mpr
    intro K sub compact
    obtain ⟨B,bd⟩ := bounded K compact sub
    exact (integrableOn_const compact.measure_lt_top.ne (C := B)).mono'
      (meas.mono_measure Measure.restrict_le_self)
      (ae_restrict_of_forall_mem compact.measurableSet bd)
  refine ⟨localInt,?_⟩
  apply weak_adjoint_test_extension_of_stationary_cutoffs
    (stationaryPotentialAdjoint A β c) meas bounded
    (fun ψ sψ sub => continuous_stationaryPotentialAdjoint op sA sB sc sψ sub)
    (fun ψ _ _ => stationaryPotentialAdjoint_support A β c ψ)
    ?_ hr sh one ?_ weak.2
  · intro φ η sφ sη sub
    have prod : (fun z => φ z * (1 - η z)) =
        fun z => φ z - φ z * η z := by funext z; ring
    rw [prod]
    exact stationaryPotentialAdjoint_sub op c sA sB sφ (sφ.mul sη) sub
      (tsupport_mul_subset_left.trans sub)
  · intro φ sφ compact sub
    exact spatial_cutoff_full_potential_adjoint_tendsto_zero op sA sB sc sφ compact sub meas
      (bounded _ compact.isCompact sub) sh jets

end RicciFlow.VolumeDichotomy.Closing
