import Continuation.SignatureChartConnection.All

/-! Original metric compatibility identity for the original Christoffel coefficients. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators Matrix
namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem christoffel_lower (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ (extChartAt I α).target) :
    (∑ l, chartChristoffel g α i j l y * chartGramOnE g α l k y) =
      (1 / 2 : ℝ) * (partialDeriv i (chartGramOnE g α k j) y +
        partialDeriv j (chartGramOnE g α k i) y - partialDeriv k (chartGramOnE g α i j) y) := by
  classical
  let z := (extChartAt I α).symm y
  let G := chartGramMatrix g α z
  let Q := chartInvGramMatrix g α z
  have hz : z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source, extChartAt_source]
      using (extChartAt I α).map_target hy
  have hp (m : Fin (Module.finrank ℝ E)) :
      ∑ l, Q l m * G l k = if m = k then 1 else 0 := by
    have h := congrFun (congrFun (chartGramMatrix_mul_chartInvGramMatrix g α hz) k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    calc
      ∑ l, Q l m * G l k = ∑ l, G k l * Q l m := by
        apply Finset.sum_congr rfl
        intro l _
        change _ * g.inner z (chartBasisVecFiber α l z) (chartBasisVecFiber α k z) =
          g.inner z (chartBasisVecFiber α k z) (chartBasisVecFiber α l z) * _
        rw [g.symm z (chartBasisVecFiber α k z)]
        ring
      _ = if k = m then 1 else 0 := h
      _ = if m = k then 1 else 0 := by simp only [eq_comm]
  let S (m : Fin (Module.finrank ℝ E)) :=
    partialDeriv i (chartGramOnE g α m j) y +
      partialDeriv j (chartGramOnE g α m i) y - partialDeriv m (chartGramOnE g α i j) y
  change (∑ l, ((1 / 2 : ℝ) * ∑ m, Q l m * S m) * G l k) = (1 / 2 : ℝ) * S k
  calc
    (∑ l, ((1 / 2 : ℝ) * ∑ m, Q l m * S m) * G l k) =
        (1 / 2 : ℝ) * ∑ m, S m * (∑ l, Q l m * G l k) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = (1 / 2 : ℝ) * S k := by simp only [hp]; simp

/-- The original split metric compatibility identity in any interior chart point. -/
theorem chartGramOnE_partialDeriv_eq_christoffel_sum_split
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    partialDeriv k (chartGramOnE g α i j) y =
      (∑ l, chartChristoffel g α k i l y * chartGramOnE g α l j y) +
      (∑ l, chartChristoffel g α k j l y * chartGramOnE g α l i y) := by
  rw [christoffel_lower g α k i j (interior_subset hy),
    christoffel_lower g α k j i (interior_subset hy)]
  have hs (a b c : Fin (Module.finrank ℝ E)) :
      partialDeriv a (chartGramOnE g α b c) y = partialDeriv a (chartGramOnE g α c b) y := by
    rw [show chartGramOnE g α b c = chartGramOnE g α c b from
      funext (chartGramOnE_symm g α b c)]
  rw [hs k j i, hs i j k, hs j k i, hs j i k, hs i k j]
  ring

end DifferentialGeometry.Geometry
