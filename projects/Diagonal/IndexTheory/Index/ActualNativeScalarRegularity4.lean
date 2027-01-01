import IndexTheory.Index.ActualOriginalH1NativeWeak4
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
namespace IndexTheory.Index.ActualNativeScalarRegularity4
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


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- The actual native scalar component with a compact native cutoff. -/
def nativeScalar (a : M) (α : SmoothRealOneForm (I := I) (M := M))
    (χ : EuStd → ℝ) (V : R4) : EuStd → ℝ := fun y =>
  χ y * coordinateForm a (ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm y) ![V]

/-- Native scalar regularity is proved on the genuine chart and glued to zero
outside the native cutoff support before any global weak derivative is taken. -/
theorem nativeScalar_contDiff [I.Boundaryless]
    (a : M) (α : SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (V : R4) : ContDiff ℝ ∞ (nativeScalar a α χ V) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport χ
  · obtain ⟨z,hz,hzy⟩ := hχa hy
    have hz' : toEuclidean.symm y ∈ (extChartAt I a).target := by
      simpa only [←hzy,ContinuousLinearEquiv.symm_apply_apply] using hz
    exact hχ.contDiffAt.mul
      (((coordinateForm_one_contDiffOn a α V).contDiffAt
        ((isOpen_extChartAt_target a).mem_nhds hz')).comp y toEuclidean.symm.contDiff.contDiffAt)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp only [nativeScalar,hz,Pi.zero_apply,zero_mul]

/-- The actual outer cutoff controls native scalar support. -/
theorem nativeScalar_hasCompactSupport
    (a : M) (α : SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχc : HasCompactSupport χ) (V : R4) :
    HasCompactSupport (nativeScalar a α χ V) := hχc.mul_right

/-- The actual native component has its classical derivative as a weak partial,
using the pinned derivative-FIRST convention. -/
theorem nativeScalar_hasWeakPartialDeriv [I.Boundaryless]
    (a : M) (α : SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (V : R4) (i : Fin (Module.finrank ℝ R4)) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun y => fderiv ℝ (nativeScalar a α χ V) y (EuclideanSpace.single i 1))
      (nativeScalar a α χ V) Set.univ :=
  DeGiorgi.HasWeakPartialDeriv.of_contDiff isOpen_univ
    ((nativeScalar_contDiff a α hχ hχa V).of_le (by simp))
end IndexTheory.Index.ActualNativeScalarRegularity4
#print axioms IndexTheory.Index.ActualNativeScalarRegularity4.nativeScalar_hasWeakPartialDeriv
#lint- only unusedArguments simpNF synTaut
