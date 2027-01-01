import Continuation.SignatureChartTransport.ChartKoszul
import Continuation.SignatureChartConnection.Contraction

/-! Identification of the actual Levi-Civita connection with the original chart coefficients. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem inner_inverseGram_sum (g : SmoothRiemannianMetric I M) (α x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (c : Fin (Module.finrank ℝ E) → ℝ) (k : Fin (Module.finrank ℝ E)) :
    g.inner x (∑ i, (∑ j, chartInvGramMatrix (I := I) g α x i j * c j) •
        chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α k x) = c k := by
  classical
  have hp (j : Fin (Module.finrank ℝ E)) :
      ∑ i, chartGramMatrix g α x k i * chartInvGramMatrix g α x i j =
        if k = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (chartGramMatrix_mul_chartInvGramMatrix g α hx) k) j
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ i, (chartInvGramMatrix g α x i j * c j) *
        g.inner x (chartBasisVecFiber α i x) (chartBasisVecFiber α k x) =
      ∑ j, c j * (∑ i, chartGramMatrix g α x k i * chartInvGramMatrix g α x i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [chartGramMatrix_apply, g.symm x (chartBasisVecFiber α k x)]
        ring
    _ = ∑ j, c j * (if k = j then 1 else 0) := by simp only [hp]
    _ = c k := by simp

/-- The original Levi-Civita derivative has the original Christoffel coefficients
throughout the fixed chart. No positive-dimension hypothesis is needed. -/
theorem LeviCivita_chartBasisVec_in_chart
    (g : SmoothRiemannianMetric I M) (α x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hy : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (i j : Fin (Module.finrank ℝ E)) :
    LeviCivita g (chartBasisVecFiber (I := I) α j) x (chartBasisVecFiber (I := I) α i x) =
      ∑ k, chartChristoffel g α i j k (extChartAt I α x) •
        chartBasisVecFiber (I := I) α k x := by
  classical
  let c (k : Fin (Module.finrank ℝ E)) := (1 / 2 : ℝ) *
    (partialDeriv i (chartGramOnE (I := I) g α k j) (extChartAt I α x) +
      partialDeriv j (chartGramOnE (I := I) g α k i) (extChartAt I α x) -
      partialDeriv k (chartGramOnE (I := I) g α i j) (extChartAt I α x))
  have hΓ (k : Fin (Module.finrank ℝ E)) :
      chartChristoffel g α i j k (extChartAt I α x) =
        ∑ l, chartInvGramMatrix g α x k l * c l := by
    rw [chartChristoffel_def, (extChartAt I α).left_inv (by
        simpa only [extChartAt_source, trivializationAt_baseSet_eq_chartAt_source] using hx),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [c]
    ring
  apply metricFlatLinear_injective g x
  apply (chartBasisFamily (I := I) α hx).ext
  intro k
  change g.inner x _ (chartBasisFamily (I := I) α _ k) =
    g.inner x _ (chartBasisFamily (I := I) α _ k)
  rw [chartBasisFamily_apply, LeviCivita_chartBasisVec_inner_in_chart g α x hx hy]
  simp only [hΓ]
  exact (inner_inverseGram_sum g α x hx c k).symm

end DifferentialGeometry.Geometry.Connection
