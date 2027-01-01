import Continuation.DiracFirstJetImage.CutoffBundleTest
import Continuation.DiracFirstJetImage.PositiveSupportedExpression

/-! Receiving proof. Original same-coefficient cutoff-output argument from fixed
IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252,
IndexTheory/Index/SpinorFirstJetImage4.lean:349–377, specialized to ordinary smooth scalar
multiplication. The actual smooth Dirac, chart coordinates and firstOrder are retained;
the same receiving compact coefficient extension is used throughout.
No scalar-multiplier completion is imported or defined. -/

noncomputable section
namespace IndexTheory.Index.Spin4.FirstJetImage4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open WeakChartTranspose4 ChartGraphReconstruction4 WeakDirac4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same compactly extended operator applied to the actual cutoff coordinates
is precisely the original smooth Dirac image of the ordinary smooth cutoff. -/
theorem positive_cutoff_extended_coordinates_smooth (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    chartCoordinatesLinear I a b η (smoothBundleDiracPlus A g q hm R (χ • s)) =
      firstOrder (fun j => extendedPositiveCoefficient A g q a b hK hKΩ (some j))
        (extendedPositiveCoefficient A g q a b hK hKΩ none) (fun j => EuclideanSpace.single j 1)
        (chartCoordinatesLinear I a b χ s) := by
  obtain ⟨hs, hc, ht, hbs, hi, hcut⟩ :=
    CutoffChartLift.exists_cutoff_bundleTest I a b χ ha hb s
  have hh := positiveChartTest_output_coordinates A g q hm R a b
    (chartCoordinatesLinear I a b χ s ∘ toEuclidean)
    hs hc ht hbs η (fun x hx => he x (hi hx))
  change chartCoordinatesLinear I a b η
    (smoothBundleDiracPlus A g q hm R
      (bundleTest a b (chartCoordinatesLinear I a b χ s ∘ toEuclidean) hs hc ht hbs)) =
    positiveChartExpression A g q a b
      (chartCoordinatesLinear I a b χ s ∘ toEuclidean) ∘ toEuclidean.symm at hh
  rw [hcut] at hh
  rw [hh]
  have hsu := (pushed_tsupport_subset I a (isClosed_tsupport (χ : M → ℝ)).isCompact ha
    (cutoffCoordinates_tsupport I b χ s)).trans hχK
  exact (extendedPositiveExpression_eq_chartExpression_supported A g q a b hK hKΩ
    (chartCoordinatesLinear I a b χ s) hsu).symm

/-- The same identity on the literal original smooth L2 carrier. The input is
passed through the existing `toSection`; no replacement smooth carrier is defined. -/
theorem positive_cutoff_extended_coordinates_toSection (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (s : PositiveSmoothL2 C g) :
    chartCoordinatesLinear I a b η
        (smoothBundleDiracPlus A g q hm R (χ • toSection I _ s)) =
      firstOrder (fun j => extendedPositiveCoefficient A g q a b hK hKΩ (some j))
        (extendedPositiveCoefficient A g q a b hK hKΩ none) (fun j => EuclideanSpace.single j 1)
        (chartCoordinatesLinear I a b χ (toSection I _ s)) :=
  positive_cutoff_extended_coordinates_smooth A g q hm R a b χ ha hb hK hKΩ hχK
    η he (toSection I _ s)

end IndexTheory.Index.Spin4.FirstJetImage4
