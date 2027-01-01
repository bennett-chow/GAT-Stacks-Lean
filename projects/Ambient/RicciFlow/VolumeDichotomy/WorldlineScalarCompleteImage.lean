/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineScalarSlab
import RicciFlow.VolumeDichotomy.WorldlineMetricControl
import RicciFlow.VolumeDichotomy.WorldlineCompleteImage

/-! # Complete transported images from slice-wise scalar bounds

All worldlines on the source carrier already exist on the slab. Their metric is
an actual Ricci flow, and its terminal metric is the actual pullback of the target
slice. Scalar ODE control turns slice-wise scalar bounds into a slab bound;
metric completeness and surjectivity are then conclusions.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [ConnectedSpace N]

/-- A transported full slice is complete and exhausts a connected target slice.
The curvature-cone consequence `|Ric(v,v)| ≤ S g(v,v)` is explicit; the scalar
field and every geometric object in the statement are the genuine metric ones. -/
theorem worldline_surjective_of_slice_scalar_bounds
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {T : Set ℝ} {a b C : ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hab : a ≤ b) (hT : Icc a b ⊆ T)
    (hC : 0 ≤ C)
    (hc : ∀ x, ContinuousOn (fun r => metricScalarAt (g r) x) (Icc a b))
    (hS : ∀ x r, r ∈ Icc a b → 0 ≤ metricScalarAt (g r) x)
    (hd : ∀ x r, r ∈ Ioo a b →
      DifferentiableAt ℝ (fun s => metricScalarAt (g s) x) r ∧
      |deriv (fun s => metricScalarAt (g s) x) r| ≤ C * metricScalarAt (g r) x ^ 2)
    (hslice : ∀ r ∈ Icc a b, ∃ K : ℝ, ∀ x, metricScalarAt (g r) x ≤ K)
    (hRic : ∀ r ∈ Icc a b, ∀ x v,
      |ricciTensor (g r) x v v| ≤ metricScalarAt (g r) x * (g r).inner x v v)
    (hcomplete : RiemannianMetricComplete (g a))
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) N) (φ : M → N)
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) (hinj : Function.Injective φ)
    (hpull : g b = localPullMetric h φ hφ) (p : M) : Function.Surjective φ := by
  obtain ⟨K, _, hK⟩ := scalar_worldlines_bounded_on_compact_slab
    (fun x r => metricScalarAt (g r) x) hab hC hc hS hd hslice
  have hbound : ∀ r ∈ Icc a b, ∀ x v,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v := by
    intro r hr x v
    exact (hRic r hr x v).trans (mul_le_mul_of_nonneg_right (hK x r hr)
      (metric_inner_self_nonneg (g r) x v))
  have hcb := worldline_metric_complete_of_ricci_bound hg hT hbound
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hcomplete
  rw [hpull] at hcb
  exact worldline_surjective_of_complete_pullback h φ hφ hinj p hcb

end RicciFlow.VolumeDichotomy
