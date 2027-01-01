import IndexTheory.Analysis.TwoFormHeatTimeRegularity
import IndexTheory.Analysis.TwoFormHeatKernelSpectral

/-! # The geometric heat equation for the actual two-form heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace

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

/-- Heat evaluation and its adjoint may be split at any two positive times. -/
theorem twoFormHeatKernel_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : M) :
    twoFormHeatKernel g o (a + b) (add_pos ha hb) x y =
      (twoFormHeatEvaluation g o a ha x).comp
        (twoFormHeatEvaluationAdjoint g o b hb y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (twoFormMetricData g x).flat.injective
  ext w
  change (twoFormMetricData g x).inner (twoFormHeatKernel g o (a + b) _ x y v) w =
    (twoFormMetricData g x).inner
      (twoFormHeatEvaluation g o a ha x (twoFormHeatEvaluationAdjoint g o b hb y v)) w
  rw [(twoFormMetricData g x).inner_comm
    (twoFormHeatEvaluation g o a ha x (twoFormHeatEvaluationAdjoint g o b hb y v)) w,
    ← twoFormHeatEvaluationAdjoint_inner, real_inner_comm]
  apply (hasSum_twoFormHeatKernel_inner g o (a + b) (add_pos ha hb) x y v w).unique
  apply ((twoFormCurvatureShiftedResolventEigenbasis g).hasSum_inner_mul_inner
    (twoFormHeatEvaluationAdjoint g o b hb y v)
    (twoFormHeatEvaluationAdjoint g o a ha x w)).congr_fun
  intro i
  rw [← real_inner_comm (twoFormCurvatureShiftedResolventEigenbasis g i)
    (twoFormHeatEvaluationAdjoint g o a ha x w)]
  rw [twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluationAdjoint_inner]
  simp only [twoFormHeatEvaluation_apply, smoothTwoFormHeatSemigroup_eigenbasis,
    DifferentialForm.smul_apply]
  rw [(twoFormMetricData g x).inner_comm (hodgeTwoFormEigenform g o i x) w]
  simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
  have he : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * (a + b)) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * a) *
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- The kernel column associated to a fixed input point and covector is an
actual smooth two-form on the output manifold. -/
def twoFormHeatKernelColumn (t : ℝ) (ht : 0 < t) (y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) : DifferentialForm I M 2 :=
  smoothTwoFormHeatSemigroup g o (t / 2) (half_pos ht)
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v)

/-- The column agrees pointwise with the evaluation-adjoint heat kernel. -/
@[simp] theorem twoFormHeatKernelColumn_apply (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatKernelColumn g o t ht y v x = twoFormHeatKernel g o t ht x y v := rfl

/-- At every positive time the actual heat kernel solves the geometric Hodge
heat equation in its output variable. The zero extension only makes the time
function total and has no role at the positive time where the derivative is taken. -/
theorem hasDerivAt_twoFormHeatKernel (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    HasDerivAt (fun s => if hs : 0 < s then twoFormHeatKernel g o s hs x y v else 0)
      (-(metricHodgeLaplacianTwoForm g o (twoFormHeatKernelColumn g o t ht y v)) x) t := by
  let b := t / 2
  have hb : 0 < b := half_pos ht
  have ha : 0 < t - b := by dsimp [b]; linarith
  let f := twoFormHeatEvaluationAdjoint g o b hb y v
  have hd := (hasDerivAt_smoothTwoFormHeatSemigroup g o (t - b) ha f x).scomp t
    ((hasDerivAt_id t).sub_const b)
  have he : (fun s => if hs : 0 < s then twoFormHeatKernel g o s hs x y v else 0)
      =ᶠ[nhds t] (fun s => if hs : 0 < s - b then
        smoothTwoFormHeatSemigroup g o (s - b) hs f x else 0) := by
    filter_upwards [eventually_gt_nhds (show b < t by linarith)] with s hs
    rw [dite_eq_left (lt_trans hb hs), dite_eq_left (sub_pos.mpr hs)]
    have hsum : s - b + b = s := sub_add_cancel s b
    have hk := twoFormHeatKernel_add g o (s - b) b (sub_pos.mpr hs) hb x y
    have happ := congrArg (fun L => L v) hk
    simpa only [hsum, ContinuousLinearMap.comp_apply, twoFormHeatEvaluation_apply, f] using happ
  have hcol : smoothTwoFormHeatSemigroup g o (t - b) ha f =
      twoFormHeatKernelColumn g o t ht y v := by
    have ht' : t - b = t / 2 := by dsimp [b]; ring
    simp only [ht', f, b, twoFormHeatKernelColumn]
  simpa only [one_smul, hcol] using hd.congr_of_eventuallyEq he

end IndexTheory.Analysis
