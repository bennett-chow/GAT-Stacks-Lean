import Continuation.DiracNegativeFirstJetImage.NegativeChartOutput
import Continuation.DiracSecondCoordinate.FirstJetLiftL2

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section
namespace IndexTheory.Index.Spin4.FirstJetImage4
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart WeakDirac4 WeakChartTranspose4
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
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FirstJetLift ChartGraphReconstruction4

/-- The genuine negative Dirac output of the original first-jet lift has the
actual chart expression, extended by zero outside the same original chart. -/
theorem negative_firstJet_chart_coordinates (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (η : M → ℝ) (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : NegativeSmoothL2 C g) (v : EuStd) :
    chartCoordinatesLinear I a b η (toSection I _
      (negativeTestOperator A g q hmatch R (firstJetLift I g a b hχ ha hb s v))) =
      negativeChartExpression A g q a b
        (firstJetModel I a b χ (toSection I _ s) v) ∘ toEuclidean.symm := by
  have hi := firstJetModel_inverse_support I a b ha (toSection I _ s) v
  exact negativeChartTest_output_coordinates A g q hmatch R a b
    (firstJetModel I a b χ (toSection I _ s) v)
    (firstJetModel_contDiff I a b hχ ha hb (toSection I _ s) v)
    (firstJetModel_hasCompactSupport I a b ha (toSection I _ s) v)
    (firstJetModel_target I a b ha (toSection I _ s) v) (hi.trans hb) η
    (fun x hx => he x (hi hx))

/-- The actual Dirac image of the first jet is supported in the original
cutoff support, so the already proved reverse chart norm estimate applies. -/
theorem negative_firstJet_dirac_tsupport (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (s : NegativeSmoothL2 C g) (v : EuStd) :
    tsupport (fun x => ‖toSection I _
      (negativeTestOperator A g q hmatch R (firstJetLift I g a b hχ ha hb s v)) x‖) ⊆
        tsupport χ :=
  (tsupport_bundleDiracMinus_subset A g q
    (toSection I _ (firstJetLift I g a b hχ ha hb s v))).trans
      (firstJetLift_tsupport_norm I g a b hχ ha hb s v)

end IndexTheory.Index.Spin4.FirstJetImage4
