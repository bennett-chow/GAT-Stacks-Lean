/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialDistribution

/-! # The conjugate equation for a mixture of ordinary pole densities -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace P]
local notation "I" => Fin (Module.finrank ℝ V)

open Closing in
/-- A common weak equation can be integrated over the later poles. The hypothesis on the
densities is joint local integrability against the pole law and spacetime measure. The
pointwise density bounds used to remove singularities may vary with the pole. -/
theorem stationaryPotentialDistributionalEquation_pole_mixture
    (poleLaw : Measure P) [SFinite poleLaw] (ν : Measure V) [SFinite ν]
    {Ω : Set (ℝ × V)} (op : IsOpen Ω)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ} {c : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (sc : ContDiffOn ℝ ∞ c Ω)
    (u : P → ℝ × V → ℝ)
    (localMass : ∀ K : Set (ℝ × V), IsCompact K → K ⊆ Ω →
      Integrable (Function.uncurry u) (poleLaw.prod (((volume : Measure ℝ).prod ν).restrict K)))
    (weak : ∀ᵐ p ∂poleLaw, StationaryPotentialDistributionalEquation ν A β c (u p) Ω) :
    StationaryPotentialDistributionalEquation ν A β c (fun z => ∫ p, u p z ∂poleLaw) Ω := by
  let m := (volume : Measure ℝ).prod ν
  constructor
  · apply (locallyIntegrableOn_iff op.isLocallyClosed).mpr
    intro K sub compact
    exact (localMass K compact sub).integral_prod_right
  intro φ sφ compact sub
  let K := tsupport φ
  let L := stationaryPotentialAdjoint A β c φ
  have cont : Continuous L := continuous_stationaryPotentialAdjoint op sA sB sc sφ sub
  have vanish (z : ℝ × V) (hz : z ∉ K) : L z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (stationaryPotentialAdjoint_support A β c φ h))
  have ⟨B, bound⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  have bd (z : ℝ × V) : ‖L z‖ ≤ max B 0 := by
    by_cases hz : z ∈ K
    · exact (bound z hz).trans (le_max_left _ _)
    · simpa only [vanish z hz, norm_zero] using (le_max_right B 0)
  have hprod : Integrable (Function.uncurry (fun p z => u p z * L z))
      (poleLaw.prod (m.restrict K)) :=
    (localMass K compact sub).mul_bdd
      (cont.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
      (.of_forall fun y => bd y.2)
  have localize (f : ℝ × V → ℝ) :
      ∫ z in K, f z * L z ∂m = ∫ z, f z * L z ∂m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [vanish z hz, mul_zero]
  change (∫ z, (∫ p, u p z ∂poleLaw) * L z ∂m) = 0
  rw [← localize]
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hprod]
  apply integral_eq_zero_of_ae
  filter_upwards [weak] with p hp
  exact (localize (u p)).trans (hp.2 φ sφ compact sub)

end RicciFlow.VolumeDichotomy
