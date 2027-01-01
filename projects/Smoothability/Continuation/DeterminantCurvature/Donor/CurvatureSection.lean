import Continuation.DeterminantCurvature.Donor.CurvatureValues
import Continuation.DeterminantCurvature.Donor.DeterminantCurvatureDescent
import Continuation.DeterminantCurvature.Donor.PerturbedChartCurvature
import Continuation.DeterminantCurvature.Donor.IntrinsicExteriorComparison

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DeterminantCurvatureVariation4
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4 Spin4.BundleSquareTransport4
open Spin4.DeterminantConnection4 Spin4.DeterminantCurvature4 Spin4.DeterminantCurvatureDescent4
open SmoothDPlus4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

private instance : ∀ x, IsTopologicalAddGroup (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩

variable [T2Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The actual perturbed determinant connection has intrinsic curvature
`F_ref + i d alpha`, acting on every vector of the same original line. -/
theorem perturbed_riemannOp
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (X Y : TangentSpace I x) (v : C.determinantCore.Fiber x) :
    riemannOp (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative x X Y v =
      (determinantCurvatureValue C x X Y + imaginaryExterior α x ![X,Y]) • v := by
  let A := perturbedGeometricForms g q hm hq α
  let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q
      (perturbedGeometricForms_regularity g q hm hq α)
  have hz : extChartAt I x x ∈ metricChartFrameDomain (I := I) x (C.baseSet (C.indexAt x)) := by
    refine ⟨mem_extChartAt_target x,?_⟩
    change (extChartAt I x).symm (extChartAt I x x) ∈ C.baseSet (C.indexAt x)
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact C.mem_baseSet_at x
  have h := chartConnectionCurvature_inverseChart_eq_riemannOp A.determinantCovariantDerivative
    (C.determinantCore.localTriv (C.indexAt x)) x (C.mem_baseSet_at x)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) (show ℂ from v)
  simp only [ContinuousLinearEquiv.symm_apply_apply,determinant_selected_triv_symm,
    determinant_selected_triv_apply] at h
  have hc := perturbedDeterminantConnection_curvature g q hm hq α (C.indexAt x) x hz
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) (show ℂ from v)
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hr := determinantChartCurvatureTwoForm_inverseChart C x X Y
  rw [determinantChartCurvatureTwoForm_apply C (C.indexAt x) hf hz.2] at hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
  rw [hr, ← realExterior_center α x X Y] at hc
  exact h.symm.trans hc

/-- The actual intrinsic two-form equals reference curvature plus physical `i d alpha`. -/
theorem curvatureForm_eq (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    curvatureForm g q hm hq α x = determinantCurvatureTwoForm C x + imaginaryExterior α x := by
  ext v
  have h := perturbed_riemannOp g q hm hq α x (v 0) (v 1)
    (show C.determinantCore.Fiber x from (1 : ℂ))
  have hv : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  change curvatureValue g q hm hq α x (v 0) (v 1) =
    determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior α x v
  change curvatureValue g q hm hq α x (v 0) (v 1) =
    (determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior α x ![v 0,v 1]) * 1 at h
  simpa only [mul_one,hv] using h

/-- Smoothness is proved for the intrinsic curvature of the actual connection. -/
def curvatureSection (α : SmoothRealOneForm (I := I) (M := M)) :
    MetricComplexTwoForm4.SmoothComplexTwoForm (I := I) (M := M) where
  toFun := curvatureForm g q hm hq α
  contMDiff_toFun := by
    simp_rw [curvatureForm_eq]
    exact (determinantCurvatureSection C + imaginaryExterior α).contMDiff

theorem curvatureSection_eq (α : SmoothRealOneForm (I := I) (M := M)) :
    curvatureSection g q hm hq α = determinantCurvatureSection C + imaginaryExterior α := by
  apply ContMDiffSection.ext
  intro x
  exact curvatureForm_eq g q hm hq α x

end IndexTheory.Index.DeterminantCurvatureVariation4
end
