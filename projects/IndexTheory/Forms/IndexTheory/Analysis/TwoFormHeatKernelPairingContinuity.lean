import IndexTheory.Analysis.TwoFormHeatKernel

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem initialPairing_fiber_inner (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

private theorem initialPairing_kernel_row_pair (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w (twoFormHeatKernel g o t ht x y v) =
      (twoFormMetricData g y).inner v
        ((smoothTwoFormHeatSemigroup g o (t / 2) (half_pos ht)
          (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)) y) := by
  rw [(twoFormMetricData g x).inner_comm, twoFormHeatKernel_inner,
    twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluation_apply]

/-- Applying a fixed positive-time kernel row to a smooth two-form gives a
continuous function valued in the fixed output fiber. -/
theorem continuous_twoFormHeatKernel_apply (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    Continuous (fun y => twoFormHeatKernel g o t ht x y (α y)) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  let D := twoFormMetricData g x
  have hc (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
      Continuous (fun y => D.inner w (twoFormHeatKernel g o t ht x y (α y))) := by
    simp_rw [D, initialPairing_kernel_row_pair, initialPairing_fiber_inner]
    exact continuous_const.mul (contMDiff_metricExteriorInnerAt g α _).continuous
  have he : (fun y => twoFormHeatKernel g o t ht x y (α y)) =
      fun y => ∑ i, D.inner (D.flat.symm (b.coord i))
        (twoFormHeatKernel g o t ht x y (α y)) • b i := by
    funext y
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr (twoFormHeatKernel g o t ht x y (α y))).symm
  rw [he]
  exact continuous_finsetSum _ (fun i _ => (hc _).smul continuous_const)

end IndexTheory.Analysis
