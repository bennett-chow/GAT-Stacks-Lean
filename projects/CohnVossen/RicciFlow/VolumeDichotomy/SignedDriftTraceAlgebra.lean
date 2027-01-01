import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionOperator

/-! # Regrouping the trace of the normal-slot product rule -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The two cross terms with the first tensor derivative are equal. The three
derivatives of the normal combine into its ambient weighted rough Laplacian. -/
theorem synchronous_trace_algebra {s : ℕ} (d k : Fin 4 → ℝ) (f : ℝ)
    (α J H γ β : Fin 4 → Fin s → ℝ) (R weightCoeff : Fin s → ℝ)
    (Q : Fin s → Fin s → ℝ) :
    (∑ a, (d a - (∑ i, (α a i *
      (J a i + H a i - ∑ j ∈ Finset.univ.erase i, α a j * Q i j) +
      R i * γ a i)) - (k a - ∑ i, β a i * R i))) - (f - ∑ i, weightCoeff i * R i) =
    ((∑ a, (d a - k a - ∑ i, -(α a i * J a i))) - f) +
      (-(∑ i, ((∑ a, (γ a i-β a i)) - weightCoeff i) * R i) -
        2*(∑ a, ∑ i, α a i*J a i) - (∑ a, ∑ i, α a i*H a i) +
        ∑ a, ∑ i, ∑ j ∈ Finset.univ.erase i, α a i * α a j * Q i j) := by
  have hr : (∑ i, ((∑ a, (γ a i-β a i)) - weightCoeff i) * R i) =
      (∑ a, ∑ i, R i * γ a i) - (∑ a, ∑ i, β a i * R i) - ∑ i, weightCoeff i * R i := by
    simp only [sub_mul,Finset.sum_mul,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm (f := fun i a => γ a i * R i),
      Finset.sum_comm (f := fun i a => β a i * R i)]
    simp only [mul_comm (γ _ _)]
  rw [hr,two_mul]
  simp only [mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,mul_assoc]
  ring

end RicciFlow.VolumeDichotomy
