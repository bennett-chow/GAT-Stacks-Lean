import Continuation.SignatureChartConnection.CenterKoszul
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

private theorem inner_inverseGram_sum (g : SmoothRiemannianMetric I M) (x : M)
    (c : Fin (Module.finrank ℝ E) → ℝ) (k : Fin (Module.finrank ℝ E)) :
    g.inner x (∑ i, (∑ j, chartInvGramMatrix (I := I) g x x i j * c j) •
        chartBasisVecFiber (I := I) x i x) (chartBasisVecFiber (I := I) x k x) = c k := by
  classical
  have hp (j : Fin (Module.finrank ℝ E)) :
      ∑ i, chartGramMatrix g x x k i * chartInvGramMatrix g x x i j =
        if k = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (chartGramMatrix_mul_chartInvGramMatrix g x
        (FiberBundle.mem_baseSet_trivializationAt' x)) k) j
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ i, (chartInvGramMatrix g x x i j * c j) *
        g.inner x (chartBasisVecFiber x i x) (chartBasisVecFiber x k x) =
      ∑ j, c j * (∑ i, chartGramMatrix g x x k i * chartInvGramMatrix g x x i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [chartGramMatrix_apply, g.symm x (chartBasisVecFiber x k x)]
        ring
    _ = ∑ j, c j * (if k = j then 1 else 0) := by simp only [hp]
    _ = c k := by simp

/-- The original Levi-Civita derivative of a chart basis vector has the original
Christoffel coefficients. No positive-dimension hypothesis is needed. -/
theorem LeviCivita_chartBasisVec_at_center
    (g : SmoothRiemannianMetric I M) (x : M)
    (hx : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    (i j : Fin (Module.finrank ℝ E)) :
    LeviCivita g (chartBasisVecFiber (I := I) x j) x (chartBasisVecFiber (I := I) x i x) =
      ∑ k, chartChristoffel g x i j k (extChartAt I x x) •
        chartBasisVecFiber (I := I) x k x := by
  classical
  let c (k : Fin (Module.finrank ℝ E)) := (1 / 2 : ℝ) *
    (partialDeriv i (chartGramOnE (I := I) g x k j) (extChartAt I x x) +
      partialDeriv j (chartGramOnE (I := I) g x k i) (extChartAt I x x) -
      partialDeriv k (chartGramOnE (I := I) g x i j) (extChartAt I x x))
  have hΓ (k : Fin (Module.finrank ℝ E)) :
      chartChristoffel g x i j k (extChartAt I x x) =
        ∑ l, chartInvGramMatrix g x x k l * c l := by
    rw [chartChristoffel_def, (extChartAt I x).left_inv (mem_extChartAt_source x),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [c]
    ring
  apply metricFlatLinear_injective g x
  apply (chartBasisFamily (I := I) x (FiberBundle.mem_baseSet_trivializationAt' x)).ext
  intro k
  change g.inner x _ (chartBasisFamily (I := I) x _ k) =
    g.inner x _ (chartBasisFamily (I := I) x _ k)
  rw [chartBasisFamily_apply, LeviCivita_chartBasisVec_inner_at_center g x hx]
  simp only [hΓ]
  exact (inner_inverseGram_sum g x c k).symm

end DifferentialGeometry.Geometry.Connection
