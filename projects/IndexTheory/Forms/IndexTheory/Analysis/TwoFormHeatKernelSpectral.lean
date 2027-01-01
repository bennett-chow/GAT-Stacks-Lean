import IndexTheory.Analysis.TwoFormHeatKernel
import IndexTheory.Analysis.SmoothTwoFormEigenbasis

/-! # The spectral expansion of the actual two-form heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance twoFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private abbrev Mode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

/-- The complete smooth eigenbasis expands every matrix coefficient of the
actual heat kernel in the matching tensor fiber metric. -/
theorem hasSum_twoFormHeatKernel_inner (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    HasSum (fun i : Mode g =>
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (twoFormMetricData g y).inner v (hodgeTwoFormEigenform g o i y) *
        (twoFormMetricData g x).inner (hodgeTwoFormEigenform g o i x) w)
      ((twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x y v) w) := by
  rw [twoFormHeatKernel_inner]
  apply ((twoFormCurvatureShiftedResolventEigenbasis g).hasSum_inner_mul_inner
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v)
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)).congr_fun
  intro i
  change _ = ⟪twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v,
      twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ *
    ⟪twoFormCurvatureShiftedResolventEigenbasis g i,
      twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w⟫_ℝ
  rw [← real_inner_comm (twoFormCurvatureShiftedResolventEigenbasis g i)
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)]
  rw [twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluationAdjoint_inner]
  simp only [twoFormHeatEvaluation_apply,
    smoothTwoFormHeatSemigroup_eigenbasis, DifferentialForm.smul_apply]
  rw [(twoFormMetricData g x).inner_comm (hodgeTwoFormEigenform g o i x) w]
  simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
  have hw : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * (t / 2)) ^ 2 =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hw]
  ring

end IndexTheory.Analysis
