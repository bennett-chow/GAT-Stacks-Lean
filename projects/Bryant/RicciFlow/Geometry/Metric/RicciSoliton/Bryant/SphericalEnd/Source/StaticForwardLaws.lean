/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ClosedHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.TestConvergence

/-! # Weak continuity when moving the terminal time of an actual kernel row -/
open Set Filter MeasureTheory Bamler MetricFlow TopologicalSpace
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates X F)

/-- Fix the initial time, initial coordinates, and the coordinate of the pole.
Use the point mass outside the time domain, as in the definition of kernel evolution. -/
def forwardTestLaw (s : Iio (0 : ℝ)) (x : X) (r : ℝ) : ProbabilityMeasure X := by
  classical
  exact if h : r < 0 ∧ (s : ℝ) ≤ r then transitionProbabilityIn e s ⟨r, h.1⟩ h.2 x
    else ⟨Measure.dirac x, inferInstance⟩

/-- Representation on every real time for continuous initial data. -/
theorem integral_forwardTestLaw (s : Iio (0 : ℝ)) (x : X) (r : ℝ) {φ : X → ℝ}
    (hφ : Continuous φ) :
    ∫ y, φ y ∂(forwardTestLaw e s x r : Measure X) = kernelEvolutionIn e s φ r x := by
  classical
  by_cases h : r < 0 ∧ (s : ℝ) ≤ r
  · have hh : forwardTestLaw e s x r = transitionProbabilityIn e s ⟨r, h.1⟩ h.2 x := by
      unfold forwardTestLaw
      exact dite_eq_left h
    exact (congrArg (fun μ : ProbabilityMeasure X => ∫ y, φ y ∂(μ : Measure X)) hh).trans
      (integral_transitionProbabilityIn e s ⟨r, h.1⟩ h.2 x hφ)
  have hh : forwardTestLaw e s x r = ⟨Measure.dirac x, inferInstance⟩ := by
    unfold forwardTestLaw
    exact dite_eq_right h
  have hK : kernelEvolutionIn e s φ r x = φ x := by
    unfold kernelEvolutionIn
    exact dite_eq_right h
  exact (congrArg (fun μ : ProbabilityMeasure X => ∫ y, φ y ∂(μ : Measure X)) hh).trans
    ((integral_dirac' φ x hφ.stronglyMeasurable).trans hK.symm)

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace D] {I : ModelWithCorners ℝ E D}
  [ChartedSpace D X] [IsManifold I ∞ X] [T2Space X]

/-- Only the source's separate heat presentation is used for weak terminal-time
continuity. No smoothness or bounds on the generator are needed. -/
theorem continuousAt_forwardTestLaw {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
    {L : ℝ → (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e d (ContMDiff I 𝓘(ℝ, ℝ) ∞) L) (s : Iio (0 : ℝ))
    (x : X) {r : ℝ} (hr : r ∈ Ioo (s : ℝ) 0) : ContinuousAt (forwardTestLaw e s x) r := by
  let : SecondCountableTopology X := (e s).isEmbedding.secondCountableTopology
  let : MetrizableSpace X := (e s).isEmbedding.metrizableSpace
  let : LocallyCompactSpace D := I.locallyCompactSpace
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace D X
  let t : Iio (0 : ℝ) := ⟨r / 2, div_neg_of_neg_of_pos hr.2 two_pos⟩
  have hrt : r < (t : ℝ) := by dsimp [t]; linarith [hr.2]
  apply tendsto_probabilityMeasure_of_contMDiff_tests I
  intro φ hφ hC hp
  simp_rw [integral_forwardTestLaw e s x _ hφ.continuous]
  have H := he.solves s t (hr.1.trans hrt) (fun z hz => hz.2.trans_lt t.property) φ hφ hC hp
  have hh := H.1.comp (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo (fun a : ℝ => (a, x)) (Icc (s : ℝ) t) (Icc (s : ℝ) t ×ˢ univ)
      from fun a ha => ⟨ha, mem_univ _⟩)
  exact (hh.continuousAt (Icc_mem_nhds hr.1 hrt)).tendsto

end
end BryantBlueprint.SphericalEnd
