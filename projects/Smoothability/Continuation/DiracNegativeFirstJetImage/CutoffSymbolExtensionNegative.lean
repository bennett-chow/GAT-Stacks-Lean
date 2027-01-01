import Continuation.DiracNegativeFirstJetImage.CutoffSymbolCoordinatesNegative
import Continuation.DiracFirstJetImage.CompactCutoffImage
import Smoothability.Analysis.CompactCoefficientExtension

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section
namespace IndexTheory.Index.Spin4.CutoffSymbol4
open Bundle Filter Set Manifold DifferentialGeometry
open HermitianSectionChartL2 ChartCoefficients4
open DifferentialGeometry.Analysis.Sobolev.Chart
open Smoothability.CoefficientExtension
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

/-- Actual accepted compact-extension producer applied to the actual cutoff symbol. -/
def negativeExtended (χ : M → ℝ) (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    EuStd → (negativeSpinors →L[ℝ] positiveSpinors) :=
  compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ
    (negativeMatrix (C := C) g q χ a b)

theorem negativeExtended_properties (R : SpinCFrameRegularity4 A g q)
    (χ : C^∞⟮I, M; ℝ⟯) (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ContDiff ℝ ∞ (negativeExtended (C := C) g q χ a b hK hKΩ) ∧
      HasCompactSupport (negativeExtended (C := C) g q χ a b hK hKΩ) ∧
      tsupport (negativeExtended (C := C) g q χ a b hK hKΩ) ⊆
        chartCoefficientDomain (C := C) a b :=
  ⟨contDiff_compactExtension hK _ hKΩ (contDiffOn_negativeMatrix A g q R χ a b),
    hasCompactSupport_compactExtension hK _ hKΩ _,
    tsupport_compactExtension_subset hK _ hKΩ _⟩

/-- Extension leaves the correction applied to the actual coordinate unchanged,
even off K; there the unextended correction itself vanishes on the chart target. -/
theorem negativeExtended_apply_coordinates (χ : C^∞⟮I, M; ℝ⟯)
    (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (η : M → ℝ) (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (y : EuStd) :
    negativeExtended (C := C) g q χ a b hK hKΩ y (chartCoordinatesLinear I a b η s y) =
      negativeMatrix (C := C) g q χ a b y (chartCoordinatesLinear I a b η s y) := by
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · have hz : toEuclidean.symm y ∈ (extChartAt I a).target := by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    by_cases hx : chartInverse (I := I) a y ∈ tsupport (χ : M → ℝ)
    · have hyK : y ∈ K := by
        apply hχK
        refine ⟨chartInverse (I := I) a y, hx, ?_⟩
        simp only [chartInverse, (extChartAt I a).right_inv hz,
          ContinuousLinearEquiv.apply_symm_apply]
      have he := (compactExtension_eventuallyEq hK (isOpen_chartCoefficientDomain a b)
        hKΩ (negativeMatrix (C := C) g q χ a b)).self_of_nhdsSet hyK
      exact congrArg (fun B : negativeSpinors →L[ℝ] positiveSpinors =>
        B (chartCoordinatesLinear I a b η s y)) he
    · have hzero : negativeMatrix (C := C) g q χ a b y = 0 :=
        negativeBase_eq_zero g q (C.indexAt b) hx
      simp only [negativeExtended, compactExtension, hzero, smul_zero, zero_apply]
  · have hzero : chartCoordinatesLinear I a b η s y = 0 :=
      pushed_apply_of_notMem I a _ hy
    rw [hzero, map_zero, map_zero]

/-- Exact globally extended cutoff-symbol identity for the original native D-. -/
theorem negativeCutoff_coordinates_extended
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (η : M → ℝ) (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    chartCoordinatesLinear I a b η (smoothBundleDiracMinus A g q hmatch R (χ • s)) =
      fun y => chartCoordinatesLinear I a b χ (smoothBundleDiracMinus A g q hmatch R s) y +
        negativeExtended (C := C) g q χ a b hK hKΩ y
          (chartCoordinatesLinear I a b η s y) := by
  rw [negativeCutoff_coordinates A g q hmatch R a b χ hb η hη.self_of_nhdsSet s]
  funext y
  rw [negativeExtended_apply_coordinates g q χ a b hK hKΩ hχK η s y]

/-- A genuine produced smooth compact matrix witnesses the operator identity;
the compact region is constructed from the actual cutoff support and chart. -/
theorem exists_negativeCutoff_coordinates_extended [CompactSpace M]
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (η : M → ℝ) (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1) :
    ∃ B : EuStd → (negativeSpinors →L[ℝ] positiveSpinors),
      ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
        tsupport B ⊆ chartCoefficientDomain (C := C) a b ∧
        ∀ s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber,
          chartCoordinatesLinear I a b η (smoothBundleDiracMinus A g q hmatch R (χ • s)) =
            fun y => chartCoordinatesLinear I a b χ (smoothBundleDiracMinus A g q hmatch R s) y +
              B y (chartCoordinatesLinear I a b η s y) := by
  obtain ⟨hK,hKΩ⟩ := ChartCoefficientExtension4.compact_cutoff_image (C := C) a b χ ha hb
  refine ⟨negativeExtended (C := C) g q χ a b hK hKΩ, ?_, ?_, ?_, ?_⟩
  · exact (negativeExtended_properties A g q R χ a b hK hKΩ).1
  · exact (negativeExtended_properties A g q R χ a b hK hKΩ).2.1
  · exact (negativeExtended_properties A g q R χ a b hK hKΩ).2.2
  · intro s
    exact negativeCutoff_coordinates_extended A g q hmatch R a b χ hb hK hKΩ
      Subset.rfl η hη s

end IndexTheory.Index.Spin4.CutoffSymbol4
