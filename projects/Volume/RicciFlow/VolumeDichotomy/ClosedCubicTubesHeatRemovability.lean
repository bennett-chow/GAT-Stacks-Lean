/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffDistribution
import RicciFlow.VolumeDichotomy.ClosedSpatialTubeCutoffCost
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Bounded heat solutions across spatial sets with cubic tube volume -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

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

/-- A cubic volume bound on an ambient spatial tube removes the exceptional set in the
exact unpunctured Euclidean Weyl equation. The open cylinder may have arbitrary shape. -/
theorem regularityHormanderEuclideanEquation_of_cubic_spatial_tubes
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V}
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) {u : ℝ × V → ℝ}
    (meas : (letI : MeasurableSpace V := borel V
      AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V)))))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (weak : RegularityHormanderEuclideanEquation A β u (Ω \ (Prod.snd ⁻¹' closure S))) :
    RegularityHormanderEuclideanEquation A β u Ω := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have small : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨h,sm,_,one,_,jets⟩ := exists_cutoffs_with_vanishing_spatial_jet_cost S hR tube r hr small
  refine regularityHormanderEuclideanEquation_of_spatial_cutoffs op sA sB meas bounded weak
    hr sm one ?_
  intro v w cost
  obtain ⟨finite,vanish⟩ := jets v w
  exact vanishing_cost_of_two_haar_measures (BorelSpace.measurable_eq (α := V)) rfl volume
    (modelHaar (E := V)) cost finite vanish

end RicciFlow.VolumeDichotomy
