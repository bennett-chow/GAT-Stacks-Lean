import IndexTheory.Index.S00bChartCurvature
import Mathlib.Tactic.Linter

/-!
# Curvature of the twisted connection (S00b, part 4)

For prequantum data `P` of `Ω` and regular spin-c connection forms `A` on `C`, the twisted forms
`twistForms P A` on `P.L.twistedCocycle C` have determinant curvature `F_A - 4πi Ω`, so Air's
normalized first Chern form gains exactly `2 Ω`:

`suppliedFirstChernForm (twist) = suppliedFirstChernForm A + 2 • Ω`.

The normalization: Air's `suppliedFirstChernForm = -(1/2π) Im F = (i/2π) F`, and the line
connection `-2πi θ` of `P` has curvature `-2πi Ω`, entering the determinant line with weight two.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Bundle Set Filter DifferentialGeometry
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.CocycleRefinement4
open IndexTheory.Index.Spin4.BundleSquareTransport4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.S00bPrequantization

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι κ : Type*} {C : SpinCCocycle4 I M ι} {Ω : DifferentialForm I M 2}

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The chart representative of the twisted determinant form. -/
theorem selectedDeterminantPullback_twist (P : PrequantumData Ω κ) (A : SpinCConnectionForms4 C)
    (x : M) :
    selectedDeterminantPullback (twistForms P A) x = fun z =>
      selectedDeterminantPullback A x z +
        imaginaryInclusion.comp ((-4 * Real.pi) • inverseChartPullback (P.θ (P.L.indexAt x)) x z) := by
  funext z
  ext X
  rfl

omit [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The exterior derivative of the rescaled local form, in the chart at its point. -/
theorem realExteriorDerivative_twist (P : PrequantumData Ω κ) (x : M) (X Y : TangentSpace I x) :
    realExteriorDerivative
        (fun z => (-4 * Real.pi) • inverseChartPullback (P.θ (P.L.indexAt x)) x z)
        (extChartAt I x x) (tangentSpaceModelContinuousLinearEquiv (I := I) x X)
        (tangentSpaceModelContinuousLinearEquiv (I := I) x Y) =
      (-4 * Real.pi) * Ω x ![X, Y] := by
  have hd := ((P.smooth (P.L.indexAt x)).contDiffAt_inverseChartPullback
    (P.L.isOpen_baseSet _) x (mem_extChartAt_target x)
    (by rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]; exact P.L.mem_baseSet_at x)
    ).differentiableAt (by simp)
  have hp := P.primitive (P.L.indexAt x) x (P.L.mem_baseSet_at x) X Y
  unfold chartExteriorDerivative realExteriorDerivative at hp
  unfold realExteriorDerivative
  rw [fderiv_fun_const_smul hd]
  simp only [smul_apply, smul_eq_mul]
  rw [← hp]
  ring

omit [SigmaCompactSpace M] in
/-- **Curvature of the twisted determinant connection**: `F' = F - 4πi Ω`. -/
theorem suppliedCurvatureValue_twist (P : PrequantumData Ω κ) {A : SpinCConnectionForms4 C}
    {g : SmoothRiemannianMetric I M} {q : ι → ∀ x : M, MetricTangentCoframe g x}
    (RA : SpinCFrameRegularity4 A g q) (x : M) (X Y : TangentSpace I x) :
    suppliedCurvatureValue g (fun p y => q p.1 y) (twistForms P A) (twistForms_regularity P RA)
        x X Y =
      suppliedCurvatureValue g q A RA x X Y +
        Complex.I * (((-4 * Real.pi) * Ω x ![X, Y] : ℝ) : ℂ) := by
  have hβ := (((P.smooth (P.L.indexAt x)).contDiffAt_inverseChartPullback
    (P.L.isOpen_baseSet _) x (mem_extChartAt_target x)
    (by rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]; exact P.L.mem_baseSet_at x)
    ).differentiableAt (by simp)).fun_const_smul (-4 * Real.pi)
  have key := exteriorDerivative_add_imaginary
    (differentiableAt_selectedDeterminantPullback A g q RA x) hβ
    (tangentSpaceModelContinuousLinearEquiv (I := I) x X)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x Y)
  beta_reduce at key
  rw [suppliedCurvatureValue_eq_chart, suppliedCurvatureValue_eq_chart,
    selectedDeterminantPullback_twist, key, realExteriorDerivative_twist]

/-- **The first Chern form of the twist**: Air's normalized determinant Chern form gains `2 Ω`. -/
theorem suppliedFirstChernForm_twist (P : PrequantumData Ω κ) {A : SpinCConnectionForms4 C}
    {g : SmoothRiemannianMetric I M} {q : ι → ∀ x : M, MetricTangentCoframe g x}
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    (RA : SpinCFrameRegularity4 A g q) :
    suppliedFirstChernForm g (fun p y => q p.1 y) (P.L.twistedCocycle_matchesMetricCoframes g q hm)
        (P.L.twistedCocycle_smooth_metricCoframes g q hq) (twistForms P A)
        (twistForms_regularity P RA) =
      suppliedFirstChernForm g q hm hq A RA + (2 : ℝ) • Ω := by
  apply ContMDiffSection.ext
  intro x
  ext v
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [suppliedFirstChernForm_apply, suppliedCurvatureValue_twist P RA, DifferentialForm.add_apply,
    DifferentialForm.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, suppliedFirstChernForm_apply, hv]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_eq_mul]
  field_simp
  ring

end IndexTheory.Index.S00bPrequantization
#lint- only unusedArguments simpNF checkType synTaut
