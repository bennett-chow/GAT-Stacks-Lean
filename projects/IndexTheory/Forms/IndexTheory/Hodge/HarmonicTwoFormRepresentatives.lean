import IndexTheory.Hodge.HarmonicTwoFormCohomology
import IndexTheory.Hodge.SmoothHodgeGreenTwoForm

/-! # Harmonic representatives in the existing second de Rham cohomology -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private theorem closed_twoForm_coexactGreen_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (hα : exteriorDerivative α = 0) :
    metricCodifferentialThreeForm g o
      (exteriorDerivative (smoothTwoFormCurvatureGreen g α)) = 0 := by
  let u := smoothTwoFormCurvatureGreen g α
  let h := smoothTwoFormCurvatureKernelProjection g α
  let e := exteriorDerivative (metricCodifferentialTwoForm g o u)
  let c := metricCodifferentialThreeForm g o (exteriorDerivative u)
  have hh : exteriorDerivative h = 0 :=
    ((metricHodgeLaplacianTwoForm_eq_zero_iff g o h).mp
      (metricHodgeLaplacianTwoForm_smoothProjection g o α)).1
  have hc : metricFormL2Inner g α c = 0 := by
    rw [← metricCodifferentialThreeForm_formalAdjoint,
      hα, metricFormL2Inner_zero_left]
  have hhc : metricFormL2Inner g h c = 0 := by
    rw [← metricCodifferentialThreeForm_formalAdjoint,
      hh, metricFormL2Inner_zero_left]
  have hec : metricFormL2Inner g e c = 0 :=
    metricFormL2Inner_exteriorDerivative_codifferential_eq_zero g o
      (metricCodifferentialTwoForm g o u) (exteriorDerivative u)
  have hsum : α = h + e + c := by
    have hd := metricHodgeLaplacianTwoForm_smoothGreen g o α
    rw [metricHodgeLaplacianTwoForm_apply] at hd
    change e + c = α - h at hd
    calc
      α = e + c + h := (eq_sub_iff_add_eq.mp hd).symm
      _ = h + e + c := by abel
  rw [hsum, metricFormL2Inner_add_left, metricFormL2Inner_add_left,
    hhc, hec, zero_add, zero_add] at hc
  exact (metricFormL2Inner_self_eq_zero g c).mp hc

/-- The actual smooth kernel projection represents every closed two-form in
its existing de Rham class; the primitive is the codifferential of its Green form. -/
theorem closed_twoForm_sub_projection_eq_exteriorDerivative
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (hα : exteriorDerivative α = 0) :
    α - smoothTwoFormCurvatureKernelProjection g α =
      exteriorDerivative (metricCodifferentialTwoForm g o (smoothTwoFormCurvatureGreen g α)) := by
  have hd := metricHodgeLaplacianTwoForm_smoothGreen g o α
  rw [metricHodgeLaplacianTwoForm_apply,
    closed_twoForm_coexactGreen_eq_zero g o α hα, add_zero] at hd
  exact hd.symm

/-- Every existing second de Rham class has an actual harmonic representative. -/
theorem harmonicTwoFormToDeRham_surjective
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    Function.Surjective (harmonicTwoFormToDeRham g o) := by
  intro η
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 η
  let h : (metricHodgeLaplacianTwoForm g o).ker :=
    ⟨smoothTwoFormCurvatureKernelProjection g α,
      metricHodgeLaplacianTwoForm_smoothProjection g o α⟩
  refine ⟨h, ?_⟩
  apply Eq.symm
  apply (closedFormToDeRham_eq_iff 1 _ _).mpr
  refine ⟨metricCodifferentialTwoForm g o (smoothTwoFormCurvatureGreen g α), ?_⟩
  exact (closed_twoForm_sub_projection_eq_exteriorDerivative g o α α.property).symm

/-- The geometric harmonic-representative equivalence with the existing de Rham
cohomology, using the canonical cohomology map in the forward direction. -/
def harmonicTwoFormDeRhamEquiv
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (metricHodgeLaplacianTwoForm g o).ker ≃ₗ[ℝ]
      deRhamCohomology (IM := I) (M := M) 2 :=
  LinearEquiv.ofBijective (harmonicTwoFormToDeRham g o)
    ⟨harmonicTwoFormToDeRham_injective g o, harmonicTwoFormToDeRham_surjective g o⟩

/-- The forward harmonic-representative equivalence is the canonical map to
existing de Rham cohomology. -/
@[simp] theorem harmonicTwoFormDeRhamEquiv_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (h : (metricHodgeLaplacianTwoForm g o).ker) :
    harmonicTwoFormDeRhamEquiv g o h = harmonicTwoFormToDeRham g o h := rfl

/-- The inverse cohomology map returns the actual canonical harmonic projection
of a closed representative. -/
@[simp] theorem harmonicTwoFormDeRhamEquiv_symm_closedFormToDeRham
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker) :
    (harmonicTwoFormDeRhamEquiv g o).symm (closedFormToDeRham 2 α) =
      ⟨smoothTwoFormCurvatureKernelProjection g α,
        metricHodgeLaplacianTwoForm_smoothProjection g o α⟩ := by
  apply (harmonicTwoFormDeRhamEquiv g o).injective
  rw [LinearEquiv.apply_symm_apply, harmonicTwoFormDeRhamEquiv_apply]
  apply (closedFormToDeRham_eq_iff 1 _ _).mpr
  refine ⟨metricCodifferentialTwoForm g o (smoothTwoFormCurvatureGreen g α), ?_⟩
  exact (closed_twoForm_sub_projection_eq_exteriorDerivative g o α α.property).symm

end IndexTheory
