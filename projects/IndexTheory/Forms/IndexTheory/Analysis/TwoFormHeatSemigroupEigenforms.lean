import IndexTheory.Analysis.TwoFormHeatSemigroup
import IndexTheory.Analysis.TwoFormCurvatureSpectralAction
import IndexTheory.Analysis.SmoothCoreHodgeLaplacian
import IndexTheory.Hodge.HodgeLaplacianEigenvalue

/-! # Action of two-form heat flow on actual Hodge eigenforms -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- Heat flow commutes with the actual shifted curvature resolvent. -/
theorem twoFormHeatSemigroup_commute_resolvent {t : ℝ} (ht : 0 ≤ t) :
    Commute (twoFormHeatSemigroup g o t) (twoFormCurvatureShiftedResolvent g) := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).commute_of_repr_apply
    (twoFormHeatSemigroup g o t) (twoFormCurvatureShiftedResolvent g)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun i => (i.1 : ℝ)) (fun f i => twoFormHeatSemigroup_repr_apply g o ht f i)
    (twoFormCurvatureShiftedResolvent_repr_apply g)

/-- Heat flow acts exponentially on every actual resolvent eigenvector, not just chosen basis vectors. -/
theorem twoFormHeatSemigroup_apply_of_resolvent_eigenvector
    {t : ℝ} (ht : 0 ≤ t) {μ : ℝ} (f : (tensorL2AlternatingProjection g 2).range)
    (hf : twoFormCurvatureShiftedResolvent g f = μ • f) :
    twoFormHeatSemigroup g o t f =
      Real.exp (-(μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) • f := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).apply_eigenvector_of_repr_apply
    (twoFormCurvatureShiftedResolvent g) (twoFormHeatSemigroup g o t)
    (fun i => (i.1 : ℝ))
    (fun z => Real.exp (-(z⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (twoFormCurvatureShiftedResolvent_repr_apply g)
    (fun x i => twoFormHeatSemigroup_repr_apply g o ht x i) f hf

/-- A smooth Hodge eigenform evolves by its actual differential eigenvalue. -/
theorem twoFormHeatSemigroup_apply_smooth_eigenform
    {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (α : DifferentialForm I M 2)
    (hα : metricHodgeLaplacianTwoForm g o α = ν • α) :
    twoFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 2 α) =
      Real.exp (-ν * t) • smoothFormToAlternatingL2 g 2 α := by
  by_cases hz : α = 0
  · subst α
    simp only [map_zero, smul_zero]
  have hν : 0 ≤ ν := metricHodgeLaplacianTwoForm_eigenvalue_nonneg g o
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hα, hz⟩)
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  have hc : ν + c ≠ 0 := by dsimp [c]; positivity
  have he : twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
      (ν + c)⁻¹ • smoothFormToAlternatingL2 g 2 α := by
    have h := twoFormCurvatureShiftedResolvent_smoothForm g o α
    rw [hα, ← add_smul, map_smul, map_smul] at h
    calc
      _ = (ν + c)⁻¹ • ((ν + c) • twoFormCurvatureShiftedResolvent g
          (smoothFormToAlternatingL2 g 2 α)) := (inv_smul_smul₀ hc _).symm
      _ = _ := congrArg (fun u => (ν + c)⁻¹ • u) h
  rw [twoFormHeatSemigroup_apply_of_resolvent_eigenvector g o ht _ he]
  simp only [inv_inv, c, add_sub_cancel_right]

/-- Every smooth harmonic two-form is fixed by the actual heat semigroup. -/
theorem twoFormHeatSemigroup_apply_harmonic
    {t : ℝ} (ht : 0 ≤ t) (α : (metricHodgeLaplacianTwoForm g o).ker) :
    twoFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 2 α) =
      smoothFormToAlternatingL2 g 2 α := by
  have hα : metricHodgeLaplacianTwoForm g o α = (0 : ℝ) • (α : DifferentialForm I M 2) := by
    simpa only [zero_smul] using LinearMap.mem_ker.mp α.property
  rw [twoFormHeatSemigroup_apply_smooth_eigenform g o ht _ hα]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]

end IndexTheory.Analysis
