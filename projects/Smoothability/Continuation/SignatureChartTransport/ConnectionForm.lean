import Continuation.SignatureChartTransport.ChartConnection

/-! The actual connection form is the original Christoffel contraction. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original chart contraction is the connection form of the unchanged metric
connection throughout the interior of a fixed chart, including dimension zero. -/
theorem LeviCivita_connectionForm_in_chart
    (g : SmoothRiemannianMetric I M) (α x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hy : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E)) (v w : E) :
    (LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) α) x
        ((trivializationAt E (TangentSpace I) α).symmL ℝ x v) w =
      chartChristoffelContraction g α v w (extChartAt I α x) := by
  classical
  let e := trivializationAt E (TangentSpace I) α
  have he : x ∈ e.baseSet := hx
  let b := chartModelBasis E
  let L : E →L[ℝ] E →L[ℝ] E := ((LeviCivita g).connectionForm e x).comp (e.symmL ℝ x)
  have hL (i j : Fin (Module.finrank ℝ E)) :
      L (b i) (b j) = ∑ k, chartChristoffel g α i j k (extChartAt I α x) • b k := by
    change (LeviCivita g).connectionForm e x (chartBasisVecFiber α i x) (b j) = _
    rw [CovariantDerivative.connectionForm_apply _ e he]
    change e.continuousLinearMapAt ℝ x
      (LeviCivita g (chartBasisVecFiber α j) x (chartBasisVecFiber α i x)) = _
    rw [LeviCivita_chartBasisVec_in_chart g α x hx hy]
    simp only [map_sum, map_smul, chartBasisVecFiber]
    apply Finset.sum_congr rfl
    intro k _
    rw [e.continuousLinearMapAt_symmL he]
  have hexp : L v w = ∑ i, ∑ j, (b.repr v i * b.repr w j) • L (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  change L v w = _
  rw [hexp]
  simp only [hL, Finset.smul_sum, smul_smul]
  unfold chartChristoffelContraction
  simp only [Finset.sum_smul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (b.repr v i * b.repr w j) * chartChristoffel g α i j k (extChartAt I α x) =
    chartChristoffel g α i j k (extChartAt I α x) * b.repr v i * b.repr w j
  ring

end DifferentialGeometry.Geometry.Connection
