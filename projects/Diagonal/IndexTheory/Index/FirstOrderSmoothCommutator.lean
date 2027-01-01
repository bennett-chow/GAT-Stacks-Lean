import IndexTheory.Index.FirstOrderGraphMollification
import IndexTheory.Index.SpinorChartCoefficients4
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual classical differentiation of the existing finite-direction first-order
operator. Only smooth functions are differentiated twice here; no derivative
of an arbitrary weak solution or desired commutator is assumed. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.FirstOrderSmoothCommutator
open FirstOrderGraphMollification
open scoped ContDiff
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- The ordinary mixed directional derivatives commute for an actual smooth function. -/
theorem mixed_partial_commute {u : E → V} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w =
      fderiv ℝ (fun y => fderiv ℝ u y w) x v := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hdu (differentiableAt_const v),
    fderiv_clm_apply hdu (differentiableAt_const w)]
  simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] using (hu.isSymmSndFDerivAt (by simp)).eq w v

/-- Differentiating the ACTUAL first-order expression produces the first-order
expression of the derivative plus its true coefficient derivative terms. -/
theorem derivative_firstOrder (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) {u : E → V} {x : E}
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) (hb : DifferentiableAt ℝ b x)
    (hu : ContDiffAt ℝ ∞ u x) (w : E) :
    fderiv ℝ (firstOrder a b v u) x w =
      firstOrder a b v (fun y => fderiv ℝ u y w) x +
        (∑ j, (fderiv ℝ (a j) x w) (fderiv ℝ u x (v j))) +
          (fderiv ℝ b x w) (u x) := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hd (j : ι) : DifferentiableAt ℝ (fun y => fderiv ℝ u y (v j)) x :=
    hdu.clm_apply (differentiableAt_const (v j))
  have hterm (j : ι) : DifferentiableAt ℝ (fun y => a j y (fderiv ℝ u y (v j))) x :=
    (ha j).clm_apply (hd j)
  have hu' : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have hsum : DifferentiableAt ℝ (fun y => ∑ j, a j y (fderiv ℝ u y (v j))) x :=
    DifferentiableAt.fun_sum fun j _ => hterm j
  change fderiv ℝ ((fun y => ∑ j, a j y (fderiv ℝ u y (v j))) + fun y => b y (u y)) x w = _
  rw [fderiv_add hsum (hb.clm_apply hu'),
    fderiv_fun_sum (u := Finset.univ) (fun j _ => hterm j), fderiv_clm_apply hb hu']
  simp only [add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp_rw [fderiv_clm_apply (ha _) (hd _), add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    mixed_partial_commute hu]
  simp only [Finset.sum_add_distrib, firstOrder]
  abel

/-- The signed classical commutator on the same finite-direction operator. -/
theorem firstOrder_derivative (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) {u : E → V} {x : E}
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) (hb : DifferentiableAt ℝ b x)
    (hu : ContDiffAt ℝ ∞ u x) (w : E) :
    firstOrder a b v (fun y => fderiv ℝ u y w) x =
      fderiv ℝ (firstOrder a b v u) x w -
        (∑ j, (fderiv ℝ (a j) x w) (fderiv ℝ u x (v j))) -
          (fderiv ℝ b x w) (u x) := by
  rw [derivative_firstOrder a b v ha hb hu w]
  abel

end IndexTheory.Index.FirstOrderSmoothCommutator

namespace IndexTheory.Index.Spin4.ChartFirstJetCommutator4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open ChartCoefficients4 WeakChartTranspose4 FirstOrderGraphMollification FirstOrderSmoothCommutator
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)

include R in
set_option backward.isDefEq.respectTransparency false in
/-- Exact differentiated actual positive chart expression, on its honest common
chart domain. All coefficient derivative terms retain their true signs. -/
theorem positiveChartExpression_firstJet (a b : M) (ψ : EuStd → positiveSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := C) a b)
    (hψ : ContDiffAt ℝ ∞ ψ y) (w : EuStd) :
    positiveChartExpression A g q a b
        ((fun z => fderiv ℝ ψ z w) ∘ toEuclidean) (toEuclidean.symm y) =
      fderiv ℝ (fun z => positiveChartExpression A g q a b
        (ψ ∘ toEuclidean) (toEuclidean.symm z)) y w -
      (∑ j, (fderiv ℝ (positivePrincipalCoefficient (C := C) g q a b j) y w)
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) -
      (fderiv ℝ (positiveZerothCoefficient A g q a b) y w) (ψ y) := by
  have hΩ := isOpen_chartCoefficientDomain (C := C) a b
  have hnear : (fun z => positiveChartExpression A g q a b
      (ψ ∘ toEuclidean) (toEuclidean.symm z)) =ᶠ[𝓝 y]
        firstOrder (positivePrincipalCoefficient (C := C) g q a b)
          (positiveZerothCoefficient A g q a b) (fun j => EuclideanSpace.single j 1) ψ := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    exact positiveChartExpression_eq_coefficients A g q a b ψ hz
  rw [hnear.fderiv_eq, positiveChartExpression_eq_coefficients A g q a b _ hy]
  exact firstOrder_derivative _ _ _
    (fun j => ((contDiffOn_positivePrincipalCoefficient A g q R a b j).contDiffAt
      (hΩ.mem_nhds hy)).differentiableAt (by simp))
    (((contDiffOn_positiveZerothCoefficient A g q R a b).contDiffAt
      (hΩ.mem_nhds hy)).differentiableAt (by simp)) hψ w

include R in
set_option backward.isDefEq.respectTransparency false in
/-- Exact differentiated actual negative chart expression, on its honest common
chart domain. All coefficient derivative terms retain their true signs. -/
theorem negativeChartExpression_firstJet (a b : M) (ψ : EuStd → negativeSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := C) a b)
    (hψ : ContDiffAt ℝ ∞ ψ y) (w : EuStd) :
    negativeChartExpression A g q a b
        ((fun z => fderiv ℝ ψ z w) ∘ toEuclidean) (toEuclidean.symm y) =
      fderiv ℝ (fun z => negativeChartExpression A g q a b
        (ψ ∘ toEuclidean) (toEuclidean.symm z)) y w -
      (∑ j, (fderiv ℝ (negativePrincipalCoefficient (C := C) g q a b j) y w)
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) -
      (fderiv ℝ (negativeZerothCoefficient A g q a b) y w) (ψ y) := by
  have hΩ := isOpen_chartCoefficientDomain (C := C) a b
  have hnear : (fun z => negativeChartExpression A g q a b
      (ψ ∘ toEuclidean) (toEuclidean.symm z)) =ᶠ[𝓝 y]
        firstOrder (negativePrincipalCoefficient (C := C) g q a b)
          (negativeZerothCoefficient A g q a b) (fun j => EuclideanSpace.single j 1) ψ := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    exact negativeChartExpression_eq_coefficients A g q a b ψ hz
  rw [hnear.fderiv_eq, negativeChartExpression_eq_coefficients A g q a b _ hy]
  exact firstOrder_derivative _ _ _
    (fun j => ((contDiffOn_negativePrincipalCoefficient A g q R a b j).contDiffAt
      (hΩ.mem_nhds hy)).differentiableAt (by simp))
    (((contDiffOn_negativeZerothCoefficient A g q R a b).contDiffAt
      (hΩ.mem_nhds hy)).differentiableAt (by simp)) hψ w

end IndexTheory.Index.Spin4.ChartFirstJetCommutator4
