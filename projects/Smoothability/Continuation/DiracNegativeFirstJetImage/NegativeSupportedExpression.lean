import Continuation.DiracNegativeFirstJetImage.NegativeFirstJetOutput
import Continuation.DiracNegativeFirstJetImage.NegativeCoefficients
import Continuation.DiracFirstJet.Donor.FirstOrderExpression

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section

namespace IndexTheory.Index.Spin4.FirstJetImage4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open FirstJetLift WeakChartTranspose4 ChartGraphReconstruction4
open WeakDirac4 ChartTestReconstruction
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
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

omit [T2Space M] [CompactSpace M] in
/-- For a genuinely supported function, the same compact coefficient extension
preserves the actual chart expression at EVERY point, including outside K. -/
theorem extendedNegativeExpression_eq_chartExpression_supported (a b : M)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (ψ : EuStd → negativeSpinors) (hψ : tsupport ψ ⊆ K) :
    firstOrder (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
      (extendedNegativeCoefficient A g q a b hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) ψ =
      fun y => negativeChartExpression A g q a b (ψ ∘ toEuclidean) (toEuclidean.symm y) := by
  funext y
  by_cases hy : y ∈ K
  · have he := extendedNegativeExpression_eq_chartExpression_near A g q a b hK hKΩ
    exact he.self_of_nhdsSet y hy ψ
  · have hys : y ∉ tsupport ψ := fun hh => hy (hψ hh)
    have hz := image_eq_zero_of_notMem_tsupport hys
    have hd := fderiv_of_notMem_tsupport ℝ hys
    have hcomp : fderiv ℝ (ψ ∘ toEuclidean) (toEuclidean.symm y) = 0 := by
      ext w
      rw [ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply, hd]
      rfl
    simp only [firstOrder, negativeChartExpression, hd, hcomp, zero_apply, hz,
      Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      add_zero, Finset.sum_const_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    change chiralSymbolMinus (EuclideanSpace.single r 1) 0 = 0
    exact map_zero _


/-- The literal chart coordinates of D applied to the original first-jet lift
are the genuine compactly extended first-order expression of that derivative. -/
theorem negative_firstJet_extended_coordinates (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : NegativeSmoothL2 C g) (v : EuStd) :
    chartCoordinatesLinear I a b η (toSection I _
      (negativeTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v))) =
      firstOrder (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
        (extendedNegativeCoefficient A g q a b hK hKΩ none) (fun j => EuclideanSpace.single j 1)
        (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v) := by
  have hi := firstJetModel_inverse_support I a b ha (toSection I _ s) v
  have hh := negativeChartTest_output_coordinates A g q hm R a b
    (firstJetModel I a b χ (toSection I _ s) v)
    (firstJetModel_contDiff I a b hχ ha hb (toSection I _ s) v)
    (firstJetModel_hasCompactSupport I a b ha (toSection I _ s) v)
    (firstJetModel_target I a b ha (toSection I _ s) v) (hi.trans hb) η
    (fun x hx => he x (hi hx))
  change chartCoordinatesLinear I a b η (toSection I _
    (negativeTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v))) = _ at hh
  rw [hh]
  have hsu := (tsupport_fderiv_apply_subset ℝ v).trans
    ((pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact ha
      (cutoffCoordinates_tsupport I b χ (toSection I _ s))).trans hχK)
  exact (extendedNegativeExpression_eq_chartExpression_supported A g q a b hK hKΩ
    (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v) hsu).symm

end IndexTheory.Index.Spin4.FirstJetImage4
