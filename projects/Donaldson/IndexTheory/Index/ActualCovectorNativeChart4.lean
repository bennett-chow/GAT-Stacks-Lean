import IndexTheory.Index.ActualMetricFormCoordinates4
import IndexTheory.Index.DeterminantCurvatureVariation4
import IndexTheory.Index.ActualExteriorOneChart4
import IndexTheory.Index.MetricCovectorFiniteFrame4
import IndexTheory.Index.SpinManifoldDiracSquare4
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCovectorNativeChart4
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



/-- Actual native tangent-chart evaluation of a smooth real covector. -/
theorem coordinateForm_ofCotangent_apply
    (a : M) (α : SmoothRealOneForm (I := I) (M := M)) (z V : R4) :
    coordinateForm a (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff) z ![V] =
    α ((extChartAt I a).symm z)
      ((trivializationAt R4 (TangentSpace I) a).symmL ℝ
        ((extChartAt I a).symm z) V) := by
  simp only [coordinateForm,continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- The actual native scalar coefficient is smooth on the actual native chart. -/
theorem coordinateForm_one_contDiffOn
    (a : M) (α : SmoothRealOneForm (I := I) (M := M)) (V : R4) :
    ContDiffOn ℝ ∞ (fun z => coordinateForm a
      (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff) z ![V])
      (extChartAt I a).target := by
  let L := ContinuousAlternatingMap.apply ℝ R4 ℝ ![V]
  exact L.contDiff.comp_contDiffOn
    (DifferentialForm.localRep_contDiffOn
      (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff) a)

variable {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
/-- Exact conversion of ORIGINAL defining-cutoff coordinates to native
one-form coordinates. The four frame forms and their support buffers are
actual sections, and the value is taken before any differentiation. -/
theorem cutoff_native_coordinate_formula
    (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) (z V : R4)
    (hz : z ∈ (extChartAt I a).target) :
    coordinateForm a
      (DifferentialForm.ofCotangent (fun x => (ρ • α) x) (ρ • α).contMDiff) z ![V] =
    ∑ r : Fin 4,
      ((chartCoordinatesLinear I a b ρ (Q.fromRealForm α)) (toEuclidean z) r).re *
        coordinateForm a (DifferentialForm.ofCotangent
          (fun x => cutoffFrameForm Q b η hη r x) (cutoffFrameForm Q b η hη r).contMDiff) z ![V] := by
  simp_rw [coordinateForm_ofCotangent_apply]
  have hrec := congrArg (fun β : SmoothRealOneForm (I := I) (M := M) =>
      β ((extChartAt I a).symm z)
        ((trivializationAt R4 (TangentSpace I) a).symmL ℝ ((extChartAt I a).symm z) V))
    (cutoff_reconstruction Q b ρ η hb hη hηone α)
  simp only [ContMDiffSection.finset_sum_apply,sum_apply] at hrec
  rw [hrec]
  apply Finset.sum_congr rfl
  intro r _
  have hy : toEuclidean z ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a :=
    ⟨z,hz,rfl⟩
  change cutoffCoefficient Q b ρ hb α r ((extChartAt I a).symm z) * _ = _
  congr 1
  change _ = ((pushed I a (cutoffCoordinates I b ρ (Q.fromRealForm α))) (toEuclidean z) r).re
  rw [pushed_apply_of_mem I a _ hy,ContinuousLinearEquiv.symm_apply_apply]
  rfl

end IndexTheory.Index.ActualCovectorNativeChart4
#print axioms IndexTheory.Index.ActualCovectorNativeChart4.cutoff_native_coordinate_formula
#lint- only unusedArguments simpNF synTaut
