import IndexTheory.Index.ActualCovectorNativeChart4
import IndexTheory.Index.SpinManifoldDiracSquare4
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeCovectorCoefficient4
open ActualCovectorNativeChart4
open MetricCovectorFiniteFrame4 MetricComplexCotangent Spin4.VariationWeitzenbock4
open HermitianSectionChartL2
open ActualExteriorChart4
open Bundle DifferentialGeometry DifferentialForm Filter Set
open Spin4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]




local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
/-- Real component of the original complex metric covector coordinates. -/
def realComponent (r : Fin 4) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)

/-- Actual cutoff conversion from original metric coordinates to one native
coordinate one-form component, before any derivative is taken. -/
def nativeCoefficient (a : M)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M))
    (χ : EuStd → ℝ) (V : R4) : EuStd → C4 →L[ℝ] ℝ :=
  fun y => χ y • ∑ r : Fin 4,
    coordinateForm a (DifferentialForm.ofCotangent (fun x => θ r x) (θ r).contMDiff)
      (toEuclidean.symm y) ![V] • realComponent r

/-- Smoothness of the genuine native coefficient comes from the actual
chart and actual cutoff support; no global coordinate frame is assumed. -/
theorem nativeCoefficient_contDiff [I.Boundaryless] (a : M)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (V : R4) : ContDiff ℝ ∞ (nativeCoefficient a θ χ V) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport χ
  · obtain ⟨z,hz,hzy⟩ := hχa hy
    have hz' : toEuclidean.symm y ∈ (extChartAt I a).target := by
      simpa only [← hzy,ContinuousLinearEquiv.symm_apply_apply] using hz
    apply hχ.contDiffAt.smul
    apply ContDiffAt.sum
    intro r _
    have hf := ((coordinateForm_one_contDiffOn a (θ r) V).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz')).comp y toEuclidean.symm.contDiff.contDiffAt
    exact hf.smul (contDiffAt_const (c := realComponent r))
  · apply (contDiffAt_const (c := (0 : C4 →L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp only [nativeCoefficient,hz,Pi.zero_apply,zero_smul]

/-- The actual outer Euclidean cutoff controls support of the whole matrix. -/
theorem nativeCoefficient_hasCompactSupport (a : M)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχ : HasCompactSupport χ) (V : R4) :
    HasCompactSupport (nativeCoefficient a θ χ V) := hχ.smul_right

variable {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
/-- Whole-function native coordinate identity for actual cutoff frame data.
It is established before differentiating or passing to weak jets. -/
theorem nativeCoefficient_actual_cutoff
    (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
    {χ : EuStd → ℝ}
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (α : SmoothRealOneForm (I := I) (M := M)) (V : R4) :
    (fun y => nativeCoefficient a (cutoffFrameForm Q b η hη) χ V y
      (chartCoordinatesLinear I a b ρ (Q.fromRealForm α) y)) =
    (fun y => χ y * coordinateForm a
      (DifferentialForm.ofCotangent (fun x => (ρ • α) x) (ρ • α).contMDiff)
        (toEuclidean.symm y) ![V]) := by
  funext y
  by_cases hy : y ∈ tsupport χ
  · obtain ⟨z,hz,hzy⟩ := hχa hy
    have hz' : toEuclidean.symm y ∈ (extChartAt I a).target := by
      simpa only [← hzy,ContinuousLinearEquiv.symm_apply_apply] using hz
    rw [cutoff_native_coordinate_formula Q a b ρ η hb hη hηone α _ V hz']
    simp only [nativeCoefficient,_root_.smul_apply,sum_apply,
      smul_eq_mul,ContinuousLinearEquiv.apply_symm_apply,realComponent,
      ContinuousLinearMap.comp_apply,Complex.reCLM_apply]
    congr 1
    exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)
  · have hz := image_eq_zero_of_notMem_tsupport hy
    simp only [nativeCoefficient,hz,zero_smul,_root_.zero_apply,zero_mul]
end IndexTheory.Index.ActualNativeCovectorCoefficient4
#print axioms IndexTheory.Index.ActualNativeCovectorCoefficient4.nativeCoefficient_actual_cutoff
#lint- only unusedArguments simpNF synTaut
