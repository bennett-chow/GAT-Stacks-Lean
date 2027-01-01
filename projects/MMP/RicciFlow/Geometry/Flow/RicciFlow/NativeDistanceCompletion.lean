/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMeanLimit

/-! # Extend the mean estimate in both intrinsic variables -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Continuity of the row evaluation is used for a fixed test
at a fixed positive lag. The center changes by the metric bound. -/
def nativeDistanceCompletionContract : Prop :=
  ∀ {U X : Type*} [MeasurableSpace U] [MetricSpace X] (G : Set X), Dense G →
    ∀ (ν : X → Measure U) (f : X → U → ℝ) (A : ℝ),
      (∀ z, IsProbabilityMeasure (ν z)) →
      (∀ x z, Integrable (f x) (ν z)) →
      (∀ x ∈ G, Continuous (fun z => ∫ y, f x y ∂ν z)) →
      (∀ x w z, ∀ᵐ y ∂ν z, |f x y - f w y| ≤ dist x w) →
      (∀ x ∈ G, ∀ z ∈ G, |(∫ y, f x y ∂ν z) - dist x z| ≤ A) →
        ∀ x z, |(∫ y, f x y ∂ν z) - dist x z| ≤ A

/-- First close the pole variable at each regular center. Then
close the center using its integral Lipschitz constant one. -/
theorem native_distance_completion : nativeDistanceCompletionContract := by
  intro U X _ _ G hG ν f A hν hi hc hl hb
  let H := fun x z => ∫ y, f x y ∂ν z
  have hreg (x) (hx : x ∈ G) (z) : |H x z - dist x z| ≤ A := by
    refine hG.denseRange_val.induction_on z
      (isClosed_le ((hc x hx).sub (continuous_const.dist continuous_id)).abs continuous_const) ?_
    exact fun y => hb x hx y y.property
  intro x z
  have h : LipschitzWith 1 (fun w => H w z) := by
    apply LipschitzWith.of_dist_le_mul
    intro w u
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    unfold H
    rw [← integral_sub (hi w z) (hi u z)]
    have he := integral_mono_ae ((hi w z).sub (hi u z)).abs
      (integrable_const (μ := ν z) (dist w u)) (hl w u z)
    refine abs_integral_le_integral_abs.trans (he.trans ?_)
    simp
  refine hG.denseRange_val.induction_on x
    (isClosed_le (h.continuous.sub (continuous_id.dist continuous_const)).abs continuous_const) ?_
  exact fun w => hreg w w.property z

end DifferentialGeometry.PDE.RicciFlow
end
