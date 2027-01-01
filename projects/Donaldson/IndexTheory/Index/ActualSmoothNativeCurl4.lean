import IndexTheory.Index.ActualNativeScalarRegularity4
import IndexTheory.Index.ActualNativeCutoffExterior4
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
namespace IndexTheory.Index.ActualSmoothNativeCurl4
open ActualNativeScalarRegularity4 ActualNativeCutoffExterior4 MeasureTheory
open ActualExteriorChart4 ActualExteriorOneChart4 ActualCovectorNativeChart4
open Spin4.VariationWeitzenbock4 SmoothDPlus4 SmoothCoulombSymbol4
open Bundle DifferentialGeometry Filter Set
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

/-- The actual smooth native curl tested against a genuine compact test.
Both outer-cutoff terms are explicit; the full real exterior uses the actual
native tangent chart. -/
theorem smooth_native_weak_curl [I.Boundaryless]
    (a : M) (α : SmoothRealOneForm (I := I) (M := M))
    {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (i k : Fin (Module.finrank ℝ R4))
    {φ : EuStd → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ y, nativeScalar a α χ (toEuclidean.symm (EuclideanSpace.single k 1)) y *
      fderiv ℝ φ y (EuclideanSpace.single i 1)) -
    (∫ y, nativeScalar a α χ (toEuclidean.symm (EuclideanSpace.single i 1)) y *
      fderiv ℝ φ y (EuclideanSpace.single k 1)) +
    (∫ y, (χ y * realExterior α ((extChartAt I a).symm (toEuclidean.symm y))
      ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ
          ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm (EuclideanSpace.single i 1)),
        (trivializationAt R4 (TangentSpace I) a).symmL ℝ
          ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm (EuclideanSpace.single k 1))] +
      nativeScalar a α (fun z => fderiv ℝ χ z (EuclideanSpace.single i 1))
        (toEuclidean.symm (EuclideanSpace.single k 1)) y -
      nativeScalar a α (fun z => fderiv ℝ χ z (EuclideanSpace.single k 1))
        (toEuclidean.symm (EuclideanSpace.single i 1)) y) * φ y) = 0 := by
  let F := nativeScalar a α χ (toEuclidean.symm (EuclideanSpace.single k 1))
  let G := nativeScalar a α χ (toEuclidean.symm (EuclideanSpace.single i 1))
  have hF := nativeScalar_contDiff a α hχ hχa (toEuclidean.symm (EuclideanSpace.single k 1))
  have hG := nativeScalar_contDiff a α hχ hχa (toEuclidean.symm (EuclideanSpace.single i 1))
  have hwF := nativeScalar_hasWeakPartialDeriv a α hχ hχa
    (toEuclidean.symm (EuclideanSpace.single k 1)) i φ hφ hφc (subset_univ _)
  have hwG := nativeScalar_hasWeakPartialDeriv a α hχ hχa
    (toEuclidean.symm (EuclideanSpace.single i 1)) k φ hφ hφc (subset_univ _)
  simp only [Measure.restrict_univ] at hwF hwG
  have hdF : Integrable (fun y => fderiv ℝ F y (EuclideanSpace.single i 1) * φ y) :=
    ((((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have hdG : Integrable (fun y => fderiv ℝ G y (EuclideanSpace.single k 1) * φ y) :=
    ((((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have hc (y : EuStd) := native_cutoff_antisym_global a α hχ hχa y
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  simp only [nativeScalar] at hdF hdG hwF hwG ⊢
  simp_rw [←hc,sub_mul]
  change (∫ y, F y * fderiv ℝ φ y (EuclideanSpace.single i 1)) -
    (∫ y, G y * fderiv ℝ φ y (EuclideanSpace.single k 1)) +
    (∫ y, fderiv ℝ F y (EuclideanSpace.single i 1) * φ y -
      fderiv ℝ G y (EuclideanSpace.single k 1) * φ y) = 0
  change (∫ y, F y * fderiv ℝ φ y (EuclideanSpace.single i 1)) =
    -(∫ y, fderiv ℝ F y (EuclideanSpace.single i 1) * φ y) at hwF
  change (∫ y, G y * fderiv ℝ φ y (EuclideanSpace.single k 1)) =
    -(∫ y, fderiv ℝ G y (EuclideanSpace.single k 1) * φ y) at hwG
  rw [integral_sub hdF hdG,hwF,hwG]
  ring
end IndexTheory.Index.ActualSmoothNativeCurl4
#print axioms IndexTheory.Index.ActualSmoothNativeCurl4.smooth_native_weak_curl
#lint- only unusedArguments simpNF synTaut
