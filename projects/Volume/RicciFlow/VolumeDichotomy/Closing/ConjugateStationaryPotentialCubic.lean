/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialPointwise
import RicciFlow.VolumeDichotomy.ClosedSpatialTubeCutoffCost
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Smooth-potential heat regularity across cubic spatial tubes -/

noncomputable section
open Set Filter Metric MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
private abbrev V := EuclideanSpace ℝ (Fin 4)
local notation "I" => Fin (Module.finrank ℝ V)

private theorem vanishing_cost_of_two_haar_measures
    {m₁ m₂ : MeasurableSpace V} (b₁ : m₁ = borel V) (b₂ : m₂ = borel V)
    (μ : @Measure V m₁) (ν : @Measure V m₂)
    [@Measure.IsAddHaarMeasure V _ _ m₁ μ] [@Measure.IsAddHaarMeasure V _ _ m₂ ν]
    (f : ℕ → V → ℝ) (finite : letI := m₁; ∀ᶠ n in atTop, Integrable (f n) μ)
    (limit : letI := m₁; Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    letI := m₂
    (∀ᶠ n in atTop, Integrable (f n) ν) ∧ Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 0) := by
  subst m₁
  subst m₂
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let c := Measure.addHaarScalarFactor ν μ
  have same : ν = c • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  change (∀ᶠ n in atTop, Integrable (f n) ν) ∧ Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 0)
  rw [same]
  refine ⟨finite.mono (fun n hn => hn.smul_measure_nnreal),?_⟩
  simpa only [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,mul_zero] using
    limit.const_mul (c : ℝ)

theorem dense_compl_closure_of_cubic_tubes {S : Set V} {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3) :
    Dense (closure S)ᶜ := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have small : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have limit : Tendsto (fun n => C * (r n)^3) atTop (𝓝 0) := by
    simpa using (small.pow 3).const_mul C
  have le : volume.real (closure S) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
    filter_upwards [small.eventually (gt_mem_nhds hR)] with n near
    obtain ⟨finite,bound⟩ := tube _ (hr n) near
    exact (ENNReal.toReal_mono finite.ne (measure_mono (closure_subset_thickening (hr n) S))).trans
      bound
  have finite := lt_of_le_of_lt (measure_mono (closure_subset_thickening (half_pos hR) S))
    (tube _ (half_pos hR) (half_lt_self hR)).1
  have zero : volume (closure S) = 0 := by
    apply (ENNReal.toReal_eq_toReal_iff' finite.ne ENNReal.zero_ne_top).mp
    exact le_antisymm le measureReal_nonneg
  apply (volume : Measure V).dense_of_ae
  simpa only [ae_iff,notMem_compl_iff,not_not,Set.ofPred_mem_eq] using zero

/-- Cubic ambient spatial tube volume removes the deleted set in the
actual full smooth-potential weak equation. The potential is not discarded. -/
theorem stationaryPotentialDistributionalEquation_of_cubic_spatial_tubes
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V}
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ} {c u : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω)
    (meas : (letI : MeasurableSpace V := borel V
      AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V)))))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (weak : letI : MeasurableSpace V := borel V
      StationaryPotentialDistributionalEquation (modelHaar (E := V)) A β c u
        (Ω \ (Prod.snd ⁻¹' closure S))) :
    letI : MeasurableSpace V := borel V
    StationaryPotentialDistributionalEquation (modelHaar (E := V)) A β c u Ω := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have small : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨h,sm,_,one,_,jets⟩ := exists_cutoffs_with_vanishing_spatial_jet_cost S hR tube r hr small
  have transferred (v w : V) :
      letI : MeasurableSpace V := borel V
      let cost n x := ‖h n x‖ + ‖fderiv ℝ (h n) x v‖ +
        ‖fderiv ℝ (fderiv ℝ (h n)) x v w‖
      (∀ᶠ n in atTop, Integrable (cost n) (modelHaar (E := V))) ∧
        Tendsto (fun n => ∫ x, cost n x ∂modelHaar (E := V)) atTop (𝓝 0) := by
    obtain ⟨finite,vanish⟩ := jets v w
    exact vanishing_cost_of_two_haar_measures (BorelSpace.measurable_eq (α := V)) rfl volume
      (modelHaar (E := V)) _ finite vanish
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  refine stationaryPotentialDistributionalEquation_of_spatial_cutoffs op sA sB sc
    meas bounded weak hr sm one ?_
  intro v w cost
  exact transferred v w

/-- With slice continuity, the smooth-potential representative equals the actual
field even on the deleted set. No extra derivative hypothesis on the field is added. -/
theorem contDiffOn_potential_of_cubic_spatial_tubes
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V}
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ} {c u : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (meas : (letI : MeasurableSpace V := borel V
      AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V)))))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (weak : letI : MeasurableSpace V := borel V
      StationaryPotentialDistributionalEquation (modelHaar (E := V)) A β c u
        (Ω \ (Prod.snd ⁻¹' closure S)))
    (off : ContinuousOn u (Ω \ (Prod.snd ⁻¹' closure S)))
    (slices : ∀ t, ContinuousOn (fun x => u (t, x)) (Prod.mk t ⁻¹' Ω)) :
    ContDiffOn ℝ ∞ u Ω := by
  have eqn := stationaryPotentialDistributionalEquation_of_cubic_spatial_tubes op hR tube
    sA sB sc meas bounded weak
  exact contDiffOn_of_stationaryPotentialDistributionalEquation op isClosed_closure
    (dense_compl_closure_of_cubic_tubes hR tube) sA sB sc pos eqn off slices

end RicciFlow.VolumeDichotomy.Closing
