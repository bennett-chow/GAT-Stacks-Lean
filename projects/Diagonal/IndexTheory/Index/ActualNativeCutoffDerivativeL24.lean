import IndexTheory.Index.ActualOriginalNativeSmooth4
import IndexTheory.Index.ActualOriginalNativeConvergence4
import IndexTheory.Index.RealCoefficientL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeCutoffDerivativeL24
open ActualOriginalNativeSmooth4 ActualOriginalNativeConvergence4 ActualOriginalH1NativeL24 ActualOriginalH1NativeWeak4 RealCoefficientL2
open ActualExteriorChart4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 HermitianSectionL2
open ActualNativeCovectorCoefficient4 ActualCovectorH1WeakCharts4
open MetricCovectorFiniteFrame4 WeakCoefficientProduct
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open ActualOriginalH1WeakCharts4 MetricComplexCotangent MetricCotangentH1Real
open HermitianSectionH1 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

variable (j : J)
  (η : C^∞⟮I,M;ℝ⟯)
  (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (a j))
  (V : R4)

/-- The outer native-cutoff derivative term on the SAME original H1 input.
Its coefficient is actually differentiated, and its compact/chart support is proved. -/
def cutoffDerivativeValueL2
    (u : realH1Subspace Q σ a b ha hb) (i : Fin (Module.finrank ℝ R4)) :
    Lp ℝ 2 (volume : Measure EuStd) :=
  nativeValueL2 Q σ a b ha hb u j η hη
    ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ (EuclideanSpace.single i 1))
    ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχa) V

/-- The actual outer-cutoff commutator is continuous on original real H1. -/
theorem continuous_cutoffDerivativeValueL2 (i : Fin (Module.finrank ℝ R4)) :
    Continuous (fun u : realH1Subspace Q σ a b ha hb =>
      cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa V u i) :=
  continuous_nativeValueL2 Q σ a b ha hb j η hη
    ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ (EuclideanSpace.single i 1))
    ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχa) V

/-- Exact AE smooth representative of the genuine outer-cutoff commutator. -/
theorem cutoffDerivativeValueL2_smooth_ae
    (hηone : ∀ x ∈ tsupport (σ j), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) (i : Fin (Module.finrank ℝ R4)) :
    cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa V
      (realSmoothH1 Q σ a b ha hb α) i =ᵐ[volume]
    (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1) * coordinateForm (a j)
      (DifferentialForm.ofCotangent (fun x => ((σ j) • α) x) ((σ j) • α).contMDiff)
        (toEuclidean.symm y) ![V]) :=
  nativeValueL2_smooth_ae Q σ a b ha hb j η hη
    ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ (EuclideanSpace.single i 1))
    ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχa) V hηone α
end IndexTheory.Index.ActualNativeCutoffDerivativeL24
#print axioms IndexTheory.Index.ActualNativeCutoffDerivativeL24.cutoffDerivativeValueL2_smooth_ae
#lint- only unusedArguments simpNF synTaut
