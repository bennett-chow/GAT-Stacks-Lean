import IndexTheory.Hodge.HarmonicFormCohomology
import IndexTheory.Hodge.HodgeOrthogonalDecomposition

/-! # Classical smooth Hodge conclusions from geometric Green identities

This algebraic layer uses the actual exterior derivative and codifferential.
The geometric Green construction discharges its two displayed operator laws;
no de Rham space or differential is replaced by a harmonic-space definition.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (k : ℕ)
  (P G : DifferentialForm I M (k + 1) →ₗ[ℝ] DifferentialForm I M (k + 1))
  (hP : ∀ α, metricHodgeLaplacian g (k + 1) (P α) = 0)
  (hG : ∀ α, metricHodgeLaplacian g (k + 1) (G α) = α - P α)

include hG in
omit [CompactSpace M] in
/-- Green gives the harmonic, exact and coexact smooth components in positive degree. -/
theorem smoothForm_hodge_decomposition_of_green (α : DifferentialForm I M (k + 1)) :
    α = P α + exteriorDerivative (metricCodifferential g k (G α)) +
      metricCodifferential g (k + 1) (exteriorDerivative (G α)) := by
  have h := hG α
  rw [metricHodgeLaplacian_succ_apply] at h
  calc
    α = _ + P α := (eq_sub_iff_add_eq.mp h).symm
    _ = _ := by abel

include hP hG in
private theorem closedForm_coexactGreen_eq_zero
    (α : DifferentialForm I M (k + 1)) (hα : exteriorDerivative α = 0) :
    metricCodifferential g (k + 1) (exteriorDerivative (G α)) = 0 := by
  let u := G α
  let h := P α
  let e := exteriorDerivative (metricCodifferential g k u)
  let q := metricCodifferential g (k + 1) (exteriorDerivative u)
  have hh : exteriorDerivative h = 0 :=
    ((metricHodgeLaplacian_succ_eq_zero_iff g k h).mp (hP α)).1
  have haq : metricFormL2Inner g α q = 0 := by
    rw [← metricFormL2Inner_exteriorDerivative, hα, metricFormL2Inner_zero_left]
  have hhq : metricFormL2Inner g h q = 0 := by
    rw [← metricFormL2Inner_exteriorDerivative, hh, metricFormL2Inner_zero_left]
  have heq : metricFormL2Inner g e q = 0 :=
    metricFormL2Inner_exteriorDerivative_metricCodifferential_eq_zero g k
      (metricCodifferential g k u) (exteriorDerivative u)
  have hsum : α = h + e + q := smoothForm_hodge_decomposition_of_green g k P G hG α
  rw [hsum, metricFormL2Inner_add_left, metricFormL2Inner_add_left,
    hhq, heq, zero_add, zero_add] at haq
  exact (metricFormL2Inner_self_eq_zero g q).mp haq

include hP hG in
/-- For a closed form, the exact correction is the codifferential of its same Green form. -/
theorem closedForm_sub_projection_eq_exteriorDerivative_of_green
    (α : DifferentialForm I M (k + 1)) (hα : exteriorDerivative α = 0) :
    α - P α = exteriorDerivative (metricCodifferential g k (G α)) := by
  have h := hG α
  rw [metricHodgeLaplacian_succ_apply,
    closedForm_coexactGreen_eq_zero g k P G hP hG α hα, add_zero] at h
  exact h.symm

include hP hG in
/-- Geometric Green identities give an actual harmonic representative of every
class in the existing de Rham cohomology. -/
theorem harmonicFormToDeRham_surjective_of_green :
    Function.Surjective (harmonicFormToDeRham g (k + 1)) := by
  intro η
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (k + 1) η
  let h : (metricHodgeLaplacian g (k + 1)).ker := ⟨P α, hP α⟩
  refine ⟨h, ?_⟩
  apply Eq.symm
  apply (closedFormToDeRham_eq_iff k _ _).mpr
  refine ⟨metricCodifferential g k (G α), ?_⟩
  exact (closedForm_sub_projection_eq_exteriorDerivative_of_green g k P G hP hG α α.property).symm

/-- The canonical class-map equivalence produced from actual Green identities. -/
def harmonicFormDeRhamEquivOfGreen :
    (metricHodgeLaplacian g (k + 1)).ker ≃ₗ[ℝ]
      deRhamCohomology (IM := I) (M := M) (k + 1) :=
  LinearEquiv.ofBijective (harmonicFormToDeRham g (k + 1))
    ⟨harmonicFormToDeRham_injective g (k + 1),
      harmonicFormToDeRham_surjective_of_green g k P G hP hG⟩

/-- The forward equivalence is exactly the existing canonical class map. -/
@[simp] theorem harmonicFormDeRhamEquivOfGreen_apply
    (h : (metricHodgeLaplacian g (k + 1)).ker) :
    harmonicFormDeRhamEquivOfGreen g k P G hP hG h = harmonicFormToDeRham g (k + 1) h := rfl

/-- The inverse sends a closed representative to its supplied actual harmonic projection. -/
@[simp] theorem harmonicFormDeRhamEquivOfGreen_symm_closedFormToDeRham
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) (k + 1)).ker) :
    (harmonicFormDeRhamEquivOfGreen g k P G hP hG).symm (closedFormToDeRham (k + 1) α) =
      ⟨P α, hP α⟩ := by
  apply (harmonicFormDeRhamEquivOfGreen g k P G hP hG).injective
  rw [LinearEquiv.apply_symm_apply, harmonicFormDeRhamEquivOfGreen_apply]
  apply (closedFormToDeRham_eq_iff k _ _).mpr
  refine ⟨metricCodifferential g k (G α), ?_⟩
  exact (closedForm_sub_projection_eq_exteriorDerivative_of_green g k P G hP hG α α.property).symm

omit [CompactSpace M] in
/-- The degree-zero decomposition has no negative-degree exact component. -/
theorem smoothZeroForm_hodge_decomposition_of_green
    (P₀ G₀ : DifferentialForm I M 0 →ₗ[ℝ] DifferentialForm I M 0)
    (hG₀ : ∀ α, metricHodgeLaplacian g 0 (G₀ α) = α - P₀ α)
    (α : DifferentialForm I M 0) :
    α = P₀ α + metricCodifferential g 0 (exteriorDerivative (G₀ α)) := by
  have h := hG₀ α
  rw [metricHodgeLaplacian_zero_apply] at h
  exact (eq_sub_iff_add_eq.mp h).symm.trans (add_comm _ _)

end IndexTheory
