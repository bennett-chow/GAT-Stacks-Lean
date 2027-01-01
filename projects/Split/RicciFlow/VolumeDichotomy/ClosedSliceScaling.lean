/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentRescaledSlice
import RicciFlow.Bamler.MetricFlow.SmoothFlowSlice

/-! The actual native Riemannian slice of a scaled closed metric is the
native scaled metric space, with the identity underlying manifold map. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Genuine slice isometry for the exact native length scale c, with actual
Riemannian metric scaled by c squared. -/
def scaledRiemannianSliceIsometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (c : ℝ≥0) [NeZero c] :
    ScaledMetric c (RiemannianSlice g) ≃ᵢ
      RiemannianSlice (scaleMetric ((c : ℝ)^2)
        (sq_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c)))) g) where
  toEquiv := (ScaledMetric.equiv c (RiemannianSlice g)).symm.trans
    ((RiemannianSlice.ofManifold g).symm.trans
      (RiemannianSlice.ofManifold (scaleMetric ((c : ℝ)^2)
        (sq_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c)))) g)))
  isometry_toFun x y := by
    change riemannianEDistOf (scaleMetric ((c : ℝ)^2)
        (sq_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c)))) g)
      ((RiemannianSlice.ofManifold g).symm x.val)
      ((RiemannianSlice.ofManifold g).symm y.val) =
        (c : ℝ≥0∞)*edist x.val y.val
    rw [edistOf_scale, Real.sqrt_sq (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal,
      RiemannianSlice.edist_eq]

omit [FiniteDimensional ℝ E] in
/-- In manifold coordinates the actual scaling isometry is the identity. -/
@[simp] theorem scaledRiemannianSliceIsometry_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (c : ℝ≥0) [NeZero c]
    (x : ScaledMetric c (RiemannianSlice g)) :
    (RiemannianSlice.ofManifold (scaleMetric ((c : ℝ)^2)
        (sq_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c)))) g)).symm
      (scaledRiemannianSliceIsometry g c x) = (RiemannianSlice.ofManifold g).symm x.val := rfl

end RicciFlow.VolumeDichotomy
