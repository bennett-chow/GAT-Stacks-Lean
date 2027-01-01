import Continuation.DiracLocalGraph.EuclideanChartSupport
import Continuation.DiracNegativeFirstJetImage.NegativeChartOutput
import Continuation.DiracSecondCoordinate.Donor.ChartTestLift
import Continuation.DiracSupportedGraph.SupportedCoefficientExpression

/-! Actual original negative chart tests from EuStd inputs and their actual native Dirac images. -/
noncomputable section
namespace IndexTheory.Index.Spin4.LocalGraph4
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open ChartCoefficients4 ChartCoefficientExtension4 ChartGraphReconstruction4
open WeakDirac4 WeakChartTranspose4 ChartTestReconstruction FirstJetImage4
open FirstOrderGraphMollification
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
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (a b : M) {Ω : Set EuStd}
  (hΩ : Ω ⊆ chartCoefficientDomain (C := C) a b)
  (ψ : EuStd → negativeSpinors) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
  (hψΩ : tsupport ψ ⊆ Ω)

/-- This abbreviates the original negative chart test with input ψ composed with toEuclidean.
There is no new smooth section carrier or reconstruction choice. -/
abbrev negativeEuclideanChartTest : NegativeSmoothL2 C g :=
  negativeChartTest g a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hψc.comp_homeomorph toEuclidean.toHomeomorph)
    (model_tsupport_target a b hΩ ψ hψΩ)
    (model_inverse_support_bundle a b hΩ ψ hψΩ)

omit [I.Boundaryless] in
/-- Actual input support is contained in the inverse-chart image of the EuStd input support. -/
theorem negativeEuclideanChartTest_tsupport :
    tsupport (fun x => ‖toSection I _
      (negativeEuclideanChartTest g a b hΩ ψ hψ hψc hψΩ) x‖) ⊆
      chartInverse (I := I) a '' tsupport ψ :=
  (bundleTest_tsupport a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hψc.comp_homeomorph toEuclidean.toHomeomorph)
    (model_tsupport_target a b hΩ ψ hψΩ)
    (model_inverse_support_bundle a b hΩ ψ hψΩ)).trans
      (model_inverse_support (I := I) a ψ)

omit [I.Boundaryless] in
/-- The same outer chart coordinates recover the EuStd input exactly at every point. -/
theorem negativeEuclideanChartTest_coordinates (η : M → ℝ)
    (hη : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1) :
    chartCoordinatesLinear I a b η (toSection I _
      (negativeEuclideanChartTest g a b hΩ ψ hψ hψc hψΩ)) = ψ := by
  have h := chartCoordinates_liftTest
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hψc.comp_homeomorph toEuclidean.toHomeomorph)
    (model_tsupport_target a b hΩ ψ hψΩ)
    (model_inverse_support_bundle a b hΩ ψ hψΩ) η
    (model_inverse_support_outer_one (I := I) a ψ hψΩ η hη)
  simpa only [negativeEuclideanChartTest, negativeChartTest, liftTest,
    Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h

/-- This is the support of the actual native Dirac image of the same input test. -/
theorem negativeEuclideanChartTest_dirac_tsupport :
    tsupport (fun x => ‖toSection I _ (negativeTestOperator A g q hm R
      (negativeEuclideanChartTest g a b hΩ ψ hψ hψc hψΩ)) x‖) ⊆
      chartInverse (I := I) a '' tsupport ψ :=
  (tsupport_bundleDiracMinus_subset A g q
    (toSection I _ (negativeEuclideanChartTest g a b hΩ ψ hψ hψc hψΩ))).trans
      (negativeEuclideanChartTest_tsupport g a b hΩ ψ hψ hψc hψΩ)

/-- The actual Dirac output has exactly the unchanged extended first-order expression.
The coefficient extension K is fixed, and agreement is required on the actual support buffer Ω. -/
theorem negativeEuclideanChartTest_dirac_coordinates (η : M → ℝ)
    (hη : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (he : ∀ y ∈ Ω, ∀ k : Option (Fin (Module.finrank ℝ E4)),
      extendedNegativeCoefficient A g q a b hK hKΩ k y =
        negativeCoefficientField A g q a b k y) :
    chartCoordinatesLinear I a b η (toSection I _ (negativeTestOperator A g q hm R
      (negativeEuclideanChartTest g a b hΩ ψ hψ hψc hψΩ))) =
      firstOrder (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
        (extendedNegativeCoefficient A g q a b hK hKΩ none)
        (fun j => EuclideanSpace.single j 1) ψ := by
  have hout := negativeChartTest_output_coordinates A g q hm R a b (ψ ∘ toEuclidean)
    (hψ.comp toEuclidean.contDiff) (hψc.comp_homeomorph toEuclidean.toHomeomorph)
    (model_tsupport_target a b hΩ ψ hψΩ)
    (model_inverse_support_bundle a b hΩ ψ hψΩ) η
    (model_inverse_support_outer_one (I := I) a ψ hψΩ η hη)
  exact hout.trans
    (extendedNegativeExpression_eq_chartExpression_on_buffer A g q a b
      hK hKΩ hΩ he ψ hψΩ).symm

end IndexTheory.Index.Spin4.LocalGraph4
