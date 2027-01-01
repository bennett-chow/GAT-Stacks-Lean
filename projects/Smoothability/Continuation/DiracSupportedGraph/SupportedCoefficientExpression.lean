import Continuation.DiracWeakCutoff.All
import Continuation.DiracFirstJetImage.PositiveSupportedExpression
import Continuation.DiracNegativeFirstJetImage.NegativeSupportedExpression
/-! Actual extended expressions on a support buffer with unchanged coefficient choices. -/
noncomputable section

namespace IndexTheory.Index.Spin4.FirstJetImage4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open FirstJetLift WeakChartTranspose4 ChartGraphReconstruction4
open WeakDirac4 ChartTestReconstruction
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

omit [T2Space M] [CompactSpace M] in
/-- Agreement on an open buffer, rather than only the original compact set,
identifies the actual extended expression for every supported test globally. -/
theorem extendedPositiveExpression_eq_chartExpression_on_buffer (a b : M)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    {Ω : Set EuStd} (hΩ : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (he : ∀ y ∈ Ω, ∀ k : Option (Fin (Module.finrank ℝ E4)),
      extendedPositiveCoefficient A g q a b hK hKΩ k y =
        positiveCoefficientField A g q a b k y)
    (ψ : EuStd → positiveSpinors) (hψ : tsupport ψ ⊆ Ω) :
    firstOrder (fun j => extendedPositiveCoefficient A g q a b hK hKΩ (some j))
      (extendedPositiveCoefficient A g q a b hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) ψ =
      fun y => positiveChartExpression A g q a b (ψ ∘ toEuclidean) (toEuclidean.symm y) := by
  funext y
  by_cases hy : y ∈ Ω
  · rw [positiveChartExpression_eq_coefficients A g q a b ψ (hΩ hy)]
    unfold firstOrder
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [he y hy (some j)]
      rfl
    · rw [he y hy none]
      rfl
  · have hys : y ∉ tsupport ψ := fun hh => hy (hψ hh)
    have hz := image_eq_zero_of_notMem_tsupport hys
    have hd := fderiv_of_notMem_tsupport ℝ hys
    have hcomp : fderiv ℝ (ψ ∘ toEuclidean) (toEuclidean.symm y) = 0 := by
      ext w
      rw [ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply, hd]
      rfl
    simp only [firstOrder, positiveChartExpression, hd, hcomp, zero_apply, hz,
      Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      add_zero, Finset.sum_const_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    change chiralSymbolPlus (EuclideanSpace.single r 1) 0 = 0
    exact map_zero _

omit [T2Space M] [CompactSpace M] in
/-- Agreement on an open buffer, rather than only the original compact set,
identifies the actual extended expression for every supported test globally. -/
theorem extendedNegativeExpression_eq_chartExpression_on_buffer (a b : M)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    {Ω : Set EuStd} (hΩ : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (he : ∀ y ∈ Ω, ∀ k : Option (Fin (Module.finrank ℝ E4)),
      extendedNegativeCoefficient A g q a b hK hKΩ k y =
        negativeCoefficientField A g q a b k y)
    (ψ : EuStd → negativeSpinors) (hψ : tsupport ψ ⊆ Ω) :
    firstOrder (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
      (extendedNegativeCoefficient A g q a b hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) ψ =
      fun y => negativeChartExpression A g q a b (ψ ∘ toEuclidean) (toEuclidean.symm y) := by
  funext y
  by_cases hy : y ∈ Ω
  · rw [negativeChartExpression_eq_coefficients A g q a b ψ (hΩ hy)]
    unfold firstOrder
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [he y hy (some j)]
      rfl
    · rw [he y hy none]
      rfl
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

end IndexTheory.Index.Spin4.FirstJetImage4
