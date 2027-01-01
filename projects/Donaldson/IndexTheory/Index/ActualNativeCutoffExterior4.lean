import IndexTheory.Index.ActualExteriorOneChart4
import IndexTheory.Index.ActualCovectorNativeChart4
import IndexTheory.Index.SmoothCoulombSymbol4
import IndexTheory.Index.SmoothDPlus4
import IndexTheory.Index.SpinManifoldDiracSquare4
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeCutoffExterior4
open ActualExteriorChart4 ActualExteriorOneChart4 ActualCovectorNativeChart4
open Spin4.VariationWeitzenbock4 SmoothDPlus4 SmoothCoulombSymbol4
open Bundle DifferentialGeometry DifferentialForm Filter Set
open Spin4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Exact antisymmetrization of native first derivatives with an outer cutoff.
The outer-cutoff commutator is explicit, and native tangent vectors are obtained
through the actual chart, not identified with an arbitrary moving frame. -/
theorem native_cutoff_antisym [I.Boundaryless]
    (a : M) (α : SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (y : EuStd) (hy : toEuclidean.symm y ∈ (extChartAt I a).target) (U V : EuStd) :
    fderiv ℝ (fun z => χ z * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm z) ![toEuclidean.symm V]) y U -
    fderiv ℝ (fun z => χ z * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm z) ![toEuclidean.symm U]) y V =
    χ y * realExterior α ((extChartAt I a).symm (toEuclidean.symm y))
      ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ
          ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm U),
        (trivializationAt R4 (TangentSpace I) a).symmL ℝ
          ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm V)] +
    fderiv ℝ χ y U * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm y) ![toEuclidean.symm V] -
    fderiv ℝ χ y V * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm y) ![toEuclidean.symm U] := by
  let γ := ofCotangent (fun x => α x) α.contMDiff
  have hF (W : R4) : DifferentiableAt ℝ (fun z => coordinateForm a γ z ![W]) (toEuclidean.symm y) :=
    ((coordinateForm_one_contDiffOn a α W).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hy)).differentiableAt (by simp)
  have hG (W : R4) : DifferentiableAt ℝ
      (fun z : EuStd => coordinateForm a γ (toEuclidean.symm z) ![W]) y :=
    (hF W).comp y toEuclidean.symm.differentiableAt
  have hchain (W : R4) (Z : EuStd) :
      fderiv ℝ (fun z : EuStd => coordinateForm a γ (toEuclidean.symm z) ![W]) y Z =
        fderiv ℝ (fun z => coordinateForm a γ z ![W]) (toEuclidean.symm y) (toEuclidean.symm Z) := by
    exact congrArg (fun D : EuStd →L[ℝ] ℝ => D Z)
      ((hF W).hasFDerivAt.comp y toEuclidean.symm.hasFDerivAt).fderiv
  have hx := (extChartAt I a).map_target hy
  have he := exteriorDerivative_one_chart a γ ((extChartAt I a).symm (toEuclidean.symm y)) hx
    (toEuclidean.symm U) (toEuclidean.symm V)
  rw [(extChartAt I a).right_inv hy] at he
  change _ = χ y * exteriorDerivative γ _ _ + _ - _
  rw [fderiv_fun_mul (hχ.differentiable (by simp) y) (hG (toEuclidean.symm V)),
    fderiv_fun_mul (hχ.differentiable (by simp) y) (hG (toEuclidean.symm U))]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [hchain,hchain,he]
  ring
/-- The exact cutoff formula holds as a whole-function identity, including
the zero extension outside the actual native chart support. -/
theorem native_cutoff_antisym_global [I.Boundaryless]
    (a : M) (α : SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (y : EuStd) (U V : EuStd) :
    fderiv ℝ (fun z => χ z * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm z) ![toEuclidean.symm V]) y U -
    fderiv ℝ (fun z => χ z * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm z) ![toEuclidean.symm U]) y V =
    χ y * realExterior α ((extChartAt I a).symm (toEuclidean.symm y))
      ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ
          ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm U),
        (trivializationAt R4 (TangentSpace I) a).symmL ℝ
          ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm V)] +
    fderiv ℝ χ y U * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm y) ![toEuclidean.symm V] -
    fderiv ℝ χ y V * coordinateForm a
      (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm y) ![toEuclidean.symm U] := by
  by_cases hy : y ∈ tsupport χ
  · obtain ⟨z,hz,hzy⟩ := hχa hy
    have hy' : toEuclidean.symm y ∈ (extChartAt I a).target := by
      simpa only [←hzy,ContinuousLinearEquiv.symm_apply_apply] using hz
    exact native_cutoff_antisym a α hχ y hy' U V
  · have hzero := image_eq_zero_of_notMem_tsupport hy
    have hderiv := fderiv_of_notMem_tsupport ℝ hy
    have hout (W : R4) : y ∉ tsupport (fun z => χ z * coordinateForm a
        (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm z) ![W]) :=
      fun h => hy (tsupport_mul_subset_left h)
    rw [fderiv_of_notMem_tsupport ℝ (hout (toEuclidean.symm V)),
      fderiv_of_notMem_tsupport ℝ (hout (toEuclidean.symm U)),hderiv]
    simp only [_root_.zero_apply,hzero,zero_mul,zero_add,sub_zero]

end IndexTheory.Index.ActualNativeCutoffExterior4
#print axioms IndexTheory.Index.ActualNativeCutoffExterior4.native_cutoff_antisym
#lint- only unusedArguments simpNF synTaut
