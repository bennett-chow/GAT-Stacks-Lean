import IndexTheory.Index.ActualTwoFormNativeEvaluation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualPhysicalNativeCoefficient4
open ActualTwoFormNativeEvaluation4
open Bundle DifferentialGeometry Filter Set
open MetricComplexTwoForm4 TwoFormRepresentation4 Spin4
open Spin4.BundleCliffordCompatibility4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
/-- Actual physical two-form evaluation in native coordinates, compactly
localized inside the common base and metric-coframe patch. -/
def physicalNativeCoefficient (q : ∀ x, MetricTangentCoframe g x)
    (a : M) (χ : EuStd → ℝ) (U V : R4) : EuStd → C6 →L[ℝ] ℝ :=
  fun y => χ y • nativeTwoEvaluation g q a U V
    ((extChartAt I a).symm (toEuclidean.symm y))

/-- All coefficient regularity is proved from the actual smooth coframe and
actual chart; common support conditions are retained explicitly. -/
theorem physicalNativeCoefficient_contDiff [I.Boundaryless]
    (q : ∀ x, MetricTangentCoframe g x) (S : Set M) (hS : IsOpen S)
    (hq : ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) S)
    (a : M) {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hχS : ∀ y ∈ tsupport χ, (extChartAt I a).symm (toEuclidean.symm y) ∈ S)
    (U V : R4) : ContDiff ℝ ∞ (physicalNativeCoefficient g q a χ U V) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport χ
  · obtain ⟨z,hz,hzy⟩ := hχa hy
    have hz' : toEuclidean.symm y ∈ (extChartAt I a).target := by
      simpa only [← hzy,ContinuousLinearEquiv.symm_apply_apply] using hz
    have hxa : (extChartAt I a).symm (toEuclidean.symm y) ∈ (chartAt H a).source := by
      simpa only [extChartAt_source] using (extChartAt I a).map_target hz'
    have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz')
    have hB := nativeTwoEvaluation_contMDiffAt g q S hS hq a U V
      ((extChartAt I a).symm (toEuclidean.symm y)) (hχS y hy) hxa
    exact hχ.contDiffAt.smul
      (((hB.comp (toEuclidean.symm y) hi).contDiffAt).comp y toEuclidean.symm.contDiff.contDiffAt)
  · apply (contDiffAt_const (c := (0 : C6 →L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp only [physicalNativeCoefficient,hz,Pi.zero_apply,zero_smul]

/-- The physical native matrix has actual compact support. -/
theorem physicalNativeCoefficient_hasCompactSupport
    (q : ∀ x, MetricTangentCoframe g x) (a : M)
    {χ : EuStd → ℝ} (hχ : HasCompactSupport χ) (U V : R4) :
    HasCompactSupport (physicalNativeCoefficient g q a χ U V) := hχ.smul_right
end IndexTheory.Index.ActualPhysicalNativeCoefficient4
#print axioms IndexTheory.Index.ActualPhysicalNativeCoefficient4.physicalNativeCoefficient_contDiff
#lint- only unusedArguments simpNF synTaut
