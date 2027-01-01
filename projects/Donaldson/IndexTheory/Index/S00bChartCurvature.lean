import IndexTheory.Index.S00bTwistForms
import SpinCIndex.evidence.ProSuppliedConnectionConsumer
import Mathlib.Tactic.Linter

/-!
# The supplied determinant curvature in the chart at a point (S00b, part 3)

For any spin-c connection forms `A` with frame regularity, the intrinsic curvature of the
determinant connection (Air's `suppliedCurvatureValue`) at `x` is the antisymmetrized derivative,
in the preferred chart at `x`, of the chart representative of the determinant form on the
selected chart `C.indexAt x`. This is the abelian Chern–Weil identity `F = dA` and is used to
compare a spin-c connection with its twist by a line connection.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.CocycleRefinement4
open IndexTheory.Index.Spin4.BundleSquareTransport4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.Spin4.DeterminantCurvature4 IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.S00bPrequantization

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i, rfl⟩⟩

/-- The chart representative of the determinant form on the selected chart at `x`. -/
abbrev selectedDeterminantPullback (A : SpinCConnectionForms4 C) (x : M) : E4 → E4 →L[ℝ] ℂ :=
  inverseChartPullback (A.determinantForm (C.indexAt x)) x

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem center_mem_selected (x : M) :
    extChartAt I x x ∈ metricChartFrameDomain (I := I) x (C.baseSet (C.indexAt x)) :=
  center_mem_metricChartFrameDomain x (C.mem_baseSet_at x)

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Near the chart center, the chart connection form of the determinant connection is scalar
multiplication by the chart representative of the determinant form. -/
theorem chartConnectionForm_selected_eventuallyEq (A : SpinCConnectionForms4 C) (x : M) :
    chartConnectionForm A.determinantCovariantDerivative
        (C.determinantCore.localTriv (C.indexAt x)) (extChartAt I x).symm
      =ᶠ[𝓝 (extChartAt I x x)] scalarOperatorForm (selectedDeterminantPullback A x) := by
  filter_upwards [(isOpen_metricChartFrameDomain (I := I) x
    (C.isOpen_baseSet (C.indexAt x))).mem_nhds (center_mem_selected x)] with y hy
  exact VariationWeitzenbock4.determinantCovariantDerivative_chartConnectionForm A _ x hy.2

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The chart representative of a regular determinant form is differentiable at the center. -/
theorem differentiableAt_selectedDeterminantPullback (A : SpinCConnectionForms4 C)
    (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (RA : SpinCFrameRegularity4 A g q) (x : M) :
    DifferentiableAt ℝ (selectedDeterminantPullback A x) (extChartAt I x x) := by
  have hcov := DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff A g q RA
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hC := contDiffAt_chartConnectionForm A.determinantCovariantDerivative hcov
    (C.determinantCore.localTriv (C.indexAt x)) hf (center_mem_selected x).2
  have hS := (hC.congr_of_eventuallyEq
    (chartConnectionForm_selected_eventuallyEq A x).symm).differentiableAt (by simp)
  let Φ : (E4 →L[ℝ] (ℂ →L[ℝ] ℂ)) →L[ℝ] (E4 →L[ℝ] ℂ) :=
    ContinuousLinearMap.compL ℝ E4 (ℂ →L[ℝ] ℂ) ℂ (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ))
  have hΦ : selectedDeterminantPullback A x =
      fun w => Φ (scalarOperatorForm (selectedDeterminantPullback A x) w) := by
    funext w
    ext X
    simp [Φ, scalarOperatorForm]
  have h2 := Φ.differentiableAt.comp (extChartAt I x x) hS
  rw [hΦ]
  exact h2

omit [SigmaCompactSpace M] in
/-- **Abelian Chern–Weil in the chart at a point**: the intrinsic curvature of the determinant
connection of `A` is the antisymmetrized chart derivative of its determinant form. -/
theorem riemannOp_determinant_chart (A : SpinCConnectionForms4 C)
    (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (RA : SpinCFrameRegularity4 A g q) (x : M) (X Y : TangentSpace I x) :
    let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
      DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff A g q RA
    (show ℂ from riemannOp A.determinantCovariantDerivative x X Y
      (show C.determinantCore.Fiber x from (1 : ℂ))) =
      fderiv ℝ (selectedDeterminantPullback A x) (extChartAt I x x)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x X)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x Y) -
        fderiv ℝ (selectedDeterminantPullback A x) (extChartAt I x x)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x Y)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x X) := by
  intro
  have h := chartConnectionCurvature_inverseChart_eq_riemannOp A.determinantCovariantDerivative
    (C.determinantCore.localTriv (C.indexAt x)) x (C.mem_baseSet_at x)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) (1 : ℂ)
  simp only [ContinuousLinearEquiv.symm_apply_apply, determinant_selected_triv_symm,
    determinant_selected_triv_apply] at h
  have heq := chartConnectionForm_selected_eventuallyEq A x
  rw [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds, ← connectionFormCurvature,
    connectionFormCurvature_scalar (differentiableAt_selectedDeterminantPullback A g q RA x),
    mul_one] at h
  exact h.symm

omit [SigmaCompactSpace M] in
/-- The same identity for Air's `suppliedCurvatureValue`. -/
theorem suppliedCurvatureValue_eq_chart (A : SpinCConnectionForms4 C)
    (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (RA : SpinCFrameRegularity4 A g q) (x : M) (X Y : TangentSpace I x) :
    suppliedCurvatureValue g q A RA x X Y =
      fderiv ℝ (selectedDeterminantPullback A x) (extChartAt I x x)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x X)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x Y) -
        fderiv ℝ (selectedDeterminantPullback A x) (extChartAt I x x)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x Y)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x X) :=
  riemannOp_determinant_chart A g q RA x X Y

end IndexTheory.Index.S00bPrequantization
#lint- only unusedArguments simpNF checkType synTaut
