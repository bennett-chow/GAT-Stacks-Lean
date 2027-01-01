import Continuation.SpinCCompatibility.Donor.NativeSmoothTestOperators
import Continuation.DiracNegativeFirstJetImage.CutoffSymbolLocalNegative
import Continuation.SpinCCompatibility.Donor.NativeDiracSupport
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section
namespace IndexTheory.Index.Spin4.CutoffSymbol4
open Bundle Filter Set Manifold DifferentialGeometry
open HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)

/-- The base-coordinate correction uses the same outer cutoff on both sides.
Only its value one on the smaller closed support is needed here. -/
theorem negativeCutoff_base_coordinates (b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (η : M → ℝ) (hη : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    cutoffCoordinates I b η (smoothBundleDiracMinus A g q hmatch R (χ • s)) x =
      cutoffCoordinates I b χ (smoothBundleDiracMinus A g q hmatch R s) x +
        negativeBase g q χ (C.indexAt b) x (cutoffCoordinates I b η s x) := by
  by_cases hx : x ∈ tsupport (χ : M → ℝ)
  · have hxb := hb hx
    have hn : x ∈ (trivializationAt positiveSpinors C.positiveCore.Fiber b).baseSet := hxb
    have hp : x ∈ (trivializationAt negativeSpinors C.negativeCore.Fiber b).baseSet := hxb
    simp only [cutoffCoordinates, hη x hx, one_smul,
      (trivializationAt positiveSpinors C.positiveCore.Fiber b).coe_linearMapAt_of_mem
        (R := ℂ) hn,
      (trivializationAt negativeSpinors C.negativeCore.Fiber b).coe_linearMapAt_of_mem
        (R := ℂ) hp, smoothBundleDiracMinus_apply]
    exact bundleDiracMinus_cutoff_local A g q hmatch χ s (C.indexAt b) hxb
  · have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hD : bundleDiracMinus A g q
        (χ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x = 0 := by
      apply WeakDirac4.bundleDiracMinus_eq_zero_of_eventually_zero A g q (χ • s)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change χ y • s y = 0
      rw [hy, Pi.zero_apply, zero_smul]
    simp only [cutoffCoordinates, smoothBundleDiracMinus_apply, hD, map_zero,
      smul_zero, hχ, zero_smul, negativeBase_eq_zero g q (C.indexAt b) hx,
      zero_apply, add_zero]

/-- The full original chart-coordinate identity, including points outside
both chart domains. B is the original actual cutoff symbol, not an assumption. -/
theorem negativeCutoff_coordinates (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (η : M → ℝ) (hη : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    chartCoordinatesLinear I a b η (smoothBundleDiracMinus A g q hmatch R (χ • s)) =
      fun y => chartCoordinatesLinear I a b χ (smoothBundleDiracMinus A g q hmatch R s) y +
        negativeMatrix (C := C) g q χ a b y (chartCoordinatesLinear I a b η s y) := by
  funext y
  change pushed I a (cutoffCoordinates I b η
      (smoothBundleDiracMinus A g q hmatch R (χ • s))) y =
    pushed I a (cutoffCoordinates I b χ
      (smoothBundleDiracMinus A g q hmatch R s)) y +
      negativeMatrix (C := C) g q χ a b y (pushed I a (cutoffCoordinates I b η s) y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy,
      pushed_apply_of_mem I a _ hy]
    exact negativeCutoff_base_coordinates A g q hmatch R b χ hb η hη s _
  · rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy,
      pushed_apply_of_notMem I a _ hy, map_zero, add_zero]

end IndexTheory.Index.Spin4.CutoffSymbol4
