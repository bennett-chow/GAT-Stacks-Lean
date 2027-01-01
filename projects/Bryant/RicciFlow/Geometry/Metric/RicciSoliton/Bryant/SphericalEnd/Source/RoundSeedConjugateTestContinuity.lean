/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedConstantCenter
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedGaussianContinuity

/-! # Continuity of the actual distinguished law in the synchronized marking -/
noncomputable section
open Set Filter Topology MeasureTheory Manifold DifferentialGeometry Bamler ProbabilityTheory
open Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace BryantBlueprint.RoundWorldlineChart
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

/-- The closed-slab initial estimate gives the same Lipschitz bound for the
distinguished probability evaluated on any fixed compact smooth angular-axial test. -/
theorem conjugate_test_slope {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    {a b : ℝ} (hab : a < b) (hb : b < 0) {f : RoundCylinder → ℝ}
    (hf : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ f) (hK : HasCompactSupport f) :
    ∃ L ≥ (0 : ℝ), ∀ (s t : Iio (0 : ℝ)), (s : ℝ) ∈ Icc a b → (t : ℝ) ∈ Icc (s : ℝ) b →
      |(∫ x, f x ∂C.law s) - ∫ x, f x ∂C.law t| ≤ L * ((t : ℝ) - s) := by
  obtain ⟨L, hL, hE⟩ := C.initial_heat_error hV hI hl hab hb hf hK
  refine ⟨L, hL, ?_⟩
  intro s t hs ht
  let A : V.times := ⟨s, C.negative_subset s.2⟩
  let B : V.times := ⟨t, C.negative_subset t.2⟩
  let ν := (V.conjugate.probability B).toMeasure
  let : IsProbabilityMeasure ν := (V.conjugate.probability B).property
  let κ := V.flow.kernel A B ht.1
  let ψ (r : Iio (0 : ℝ)) (y : V.flow.Slice ⟨r, C.negative_subset r.2⟩) :=
    f ((C.coordinates r).symm y)
  have hψ (r : Iio (0 : ℝ)) : Measurable (ψ r) :=
    hf.continuous.measurable.comp (C.coordinates r).symm.measurable
  have hmap (r : Iio (0 : ℝ)) : (∫ x, f x ∂C.law r) =
      ∫ y, ψ r y ∂(V.conjugate.probability ⟨r, C.negative_subset r.2⟩).toMeasure :=
    integral_map (C.coordinates r).symm.measurable.aemeasurable hf.continuous.aestronglyMeasurable
  rw [hmap s, hmap t]
  have he : (V.conjugate.probability A).toMeasure = (κ ∘ₖ Kernel.const Unit ν) () :=
    (V.conjugate.reproduction A B ht.1).trans Measure.comp_eq_comp_const_apply
  obtain ⟨K, hF⟩ := hK.exists_bound_of_continuous hf.continuous
  have hfi (r : Iio (0 : ℝ)) : Integrable (ψ r)
      (V.conjugate.probability ⟨r, C.negative_subset r.2⟩).toMeasure :=
    Integrable.of_bound (hψ r).aestronglyMeasurable K (Eventually.of_forall fun _ => hF _)
  have hii := he ▸ hfi s
  have hrep := Kernel.integral_comp hii
  rw [← he] at hrep
  change (∫ y, ψ s y ∂(V.conjugate.probability A).toMeasure) =
    ∫ y, (∫ q, ψ s q ∂κ y) ∂ν at hrep
  rw [hrep]
  have hini := hii.integral_comp
  change Integrable (fun y => ∫ q, ψ s q ∂κ y) ν at hini
  rw [← integral_sub hini (hfi t), ← Real.norm_eq_abs]
  have hbnd : ∀ᵐ y ∂ν, ‖(∫ q, ψ s q ∂κ y) - ψ t y‖ ≤ L * ((t : ℝ) - s) := by
    apply Eventually.of_forall
    intro y
    obtain ⟨x, rfl⟩ := (C.coordinates t).surjective y
    have h := hE s hs t ht x
    change |kernelEvolutionIn C.coordinates s f t x - f x| ≤ _ at h
    rw [kernelEvolutionIn, dite_eq_left (show (t : ℝ) ∈ Iio (0 : ℝ) ∧ (s : ℝ) ≤ t
      from ⟨t.2, ht.1⟩)] at h
    change |(∫ q, ψ s q ∂κ ((C.coordinates t) x)) - f ((C.coordinates t).symm
      ((C.coordinates t) x))| ≤ _
    rw [(C.coordinates t).symm_apply_apply x]
    exact h
  simpa using norm_integral_le_of_norm_le_const hbnd

end BryantBlueprint.RoundWorldlineChart
