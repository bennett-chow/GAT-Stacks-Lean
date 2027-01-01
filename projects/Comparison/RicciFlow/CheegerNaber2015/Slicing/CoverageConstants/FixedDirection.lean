/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.WedgeMeasure
import RicciFlow.CheegerNaber2015.Slicing.ImageVolume

/-! The fixed-direction hitting estimate used to derive equation (1.34). -/

noncomputable section

open Bundle Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For each permitted translation direction, the source mass of initial
points whose translate misses the unit-ball image is small. -/
def HasFixedDirectionImageBound (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (u : Fin k → M → ℝ) (θ δ C : ℝ) : Prop :=
  let f := euclideanTuple u
  let μ := riemannianVolumeMeasure I M g
  ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ ≤ 1 →
    τ + (1 + 2 * θ) * ‖v‖ < 1 →
    μ (riemannianBallOf g p τ ∩ {z | f z + v ∉ f '' riemannianBallOf g p 1}) ≤
      ENNReal.ofReal (C * δ) * μ (riemannianBallOf g p 2)

end DifferentialGeometry
