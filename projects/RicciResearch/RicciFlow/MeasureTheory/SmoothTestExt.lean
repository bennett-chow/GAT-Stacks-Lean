/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Smooth scalar tests determine a probability measure on a compact manifold. -/

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff

namespace MeasureTheory.ProbabilityMeasure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Equality against all smooth scalar functions implies equality of the
actual Borel probabilities. Uniform smooth approximation closes the test class. -/
theorem eq_of_integral_contMDiff_eq {μ ν : ProbabilityMeasure M}
    (h : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, f x ∂(μ : Measure M)) = ∫ x, f x ∂(ν : Measure M)) : μ = ν := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  apply (toFiniteMeasure_isEmbedding M).injective
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨u, hu, _⟩ := f.continuous.exists_contMDiff_approx I (⊤ : ℕ∞)
    (continuous_const : Continuous (fun _ : M => ε / 2)) (fun _ => half_pos hε)
  have hi (η : ProbabilityMeasure M) {v : M → ℝ} (hv : Continuous v) :
      Integrable v (η : Measure M) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound (η : ProbabilityMeasure M) :
      dist (∫ x, f x ∂(η : Measure M)) (∫ x, u x ∂(η : Measure M)) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub (hi η f.continuous) (hi η u.contMDiff.continuous)]
    have hb := norm_integral_le_of_norm_le_const (μ := (η : Measure M))
      (Filter.Eventually.of_forall (fun x => show ‖f x - u x‖ ≤ ε / 2 from by
        simpa only [← dist_eq_norm, dist_comm] using (hu x).le))
    simpa using hb
  calc
    _ ≤ dist (∫ x, f x ∂(μ : Measure M)) (∫ x, u x ∂(μ : Measure M)) +
        dist (∫ x, u x ∂(μ : Measure M)) (∫ x, f x ∂(ν : Measure M)) := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := by
      exact add_le_add (hbound μ) (by rw [h u, dist_comm]; exact hbound ν)
    _ = ε := add_halves ε

end MeasureTheory.ProbabilityMeasure
