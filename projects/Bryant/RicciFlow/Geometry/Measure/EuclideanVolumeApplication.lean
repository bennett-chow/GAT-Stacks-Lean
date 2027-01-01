/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Euclidean Riemannian volume in any compatible Borel measurable structure -/
noncomputable section
open MeasureTheory DifferentialGeometry Manifold
open scoped Manifold
namespace DifferentialGeometry.Integral.Measure

theorem riemannianVolumeMeasure_euclideanMetric_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [m : MeasurableSpace X] [BorelSpace X]
    (D : Set X) :
    riemannianVolumeMeasure (𝓘(ℝ, X)) X (euclideanMetric (E := X)) D = volume D := by
  have h : m = borel X := BorelSpace.measurable_eq
  subst m
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact congrArg (fun v : Measure X => v D) riemannianVolumeMeasure_euclideanMetric

end DifferentialGeometry.Integral.Measure
