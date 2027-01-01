/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSegmentBudget

/-! # Identification of the intrinsic heat limit -/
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

/-- The dual gaps are evaluated on the given test sets on the original
carrier. Even a merely pointwise candidate limit must equal its distance. -/
def nativeIntrinsicLimitContract : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] (p : X → Y) (T : ℝ)
      (V : ℝ → Set (X → ℝ)), Isometry p →
    TendstoUniformly (fun t (w : X × X) => nativeHeatGap (V t) w.1 w.2)
      (fun w => dist (p w.1) (p w.2)) (𝓝[<] T) →
    TendstoUniformly (fun t (w : X × X) => nativeHeatGap (V t) w.1 w.2)
      (fun w => dist w.1 w.2) (𝓝[<] T) ∧
    ∀ δ : X → X → ℝ,
      (∀ x y, Tendsto (fun t => nativeHeatGap (V t) x y) (𝓝[<] T) (𝓝 (δ x y))) →
      δ = dist

/-- Identify the intrinsic limit without changing the tests or reindexing
the incoming times. Pointwise identification uses uniqueness at each pair. -/
theorem native_intrinsic_limit : nativeIntrinsicLimitContract := by
  intro X Y _ _ p T V hi h
  simp only [hi.dist_eq] at h
  refine ⟨h, ?_⟩
  intro δ hδ
  funext x y
  exact tendsto_nhds_unique (hδ x y) (h.tendsto_at (x, y))

end DifferentialGeometry.PDE.RicciFlow
end
