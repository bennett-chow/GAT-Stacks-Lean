import IndexTheory.Analysis.OneFormHeatOperatorKernel
import IndexTheory.Analysis.SmoothFormTensorNorm

/-! # Joint positive-time continuity of the genuine heat kernel in Whitney coordinates -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- The actual one-form heat kernel is jointly continuous in time and both base points,
with the intrinsic fibres compared using the Whitney embedding. -/
theorem continuousOn_transfer_oneFormHeatKernel
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M) :
    ContinuousOn (fun q : ℝ × M × M => if ht : 0 < q.1 then
      W.transfer 1 (oneFormHeatKernel g o q.1 ht) q.2.1 q.2.2 else 0) (Ioi 0 ×ˢ univ) := by
  have hb : ∀ (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : M),
      metricExteriorInnerAt g x (α x) (α x) ≤
        (1 : ℝ) * ∑ i ∈ Finset.range 1, riemannianFiberNormSq g 0 (1+i) x
          ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x) := by
    intro α x
    simp only [Finset.sum_range_one, Nat.add_zero, iteratedCovGrad_zero, one_mul,
      riemannianFiberNormSq_smoothFormToTensor]
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.mul_one]
    nlinarith [metricExteriorInnerAt_self_nonneg g x (α x)]
  have hc := continuousOn_oneFormHeatOperatorKernel_of_jet_bound g o W
    (LinearMap.id : DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 1)
    1 (by norm_num : (0 : ℝ) ≤ 1) hb
  apply hc.congr
  intro q hq
  have ht : 0 < q.1 := hq.1
  dsimp only
  rw [dite_eq_left ht]
  apply ContinuousLinearMap.ext
  intro b
  rw [oneFormHeatOperatorKernel_apply g o W _ ht]
  rfl

end IndexTheory.Analysis
