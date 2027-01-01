import Continuation.DiracNegativeFirstJetImage.NegativeChartTest
import Continuation.DiracFirstJet.Donor.ChartExpression

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section
namespace IndexTheory.Index.Spin4.ChartGraphReconstruction4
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

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Actual chart expressions vanish outside the original input support. -/
theorem negativeChartExpression_eq_zero_of_notMem (a b : M)
    (ψ : E4 → negativeSpinors) {z : E4} (hz : z ∉ tsupport ψ) :
    negativeChartExpression A g q a b ψ z = 0 := by
  unfold negativeChartExpression
  rw [fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  apply Finset.sum_eq_zero
  intro r _
  change chiralSymbolMinus (EuclideanSpace.single r 1)
    (0 + A.negativeForm (C.indexAt b) _ _ 0) = 0
  simp only [map_zero, add_zero]

theorem negativeChartTest_output_coordinates (a b : M) (ψ : E4 → negativeSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (η : M → ℝ) (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartCoordinatesLinear I a b η (toSection I _
      (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb))) =
        negativeChartExpression A g q a b ψ ∘ toEuclidean.symm := by
  funext y
  change pushed I a (fun x => η x • coordinates I (riemannianVolumeMeasure I M g) b
    (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb)) x) y =
      negativeChartExpression A g q a b ψ (toEuclidean.symm y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy]
    have hz : toEuclidean.symm y ∈ (extChartAt I a).target := by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    have hd : coordinates I (riemannianVolumeMeasure I M g) b
        (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb))
        ((extChartAt I a).symm (toEuclidean.symm y)) =
          negativeChartExpression A g q a b ψ (toEuclidean.symm y) :=
      negativeChartTest_dirac_on_target A g q hmatch R a b ψ hs hc ht hb hz
    rw [hd]
    by_cases hk : toEuclidean.symm y ∈ tsupport ψ
    · rw [he _ ⟨_,hk,rfl⟩,one_smul]
    · rw [negativeChartExpression_eq_zero_of_notMem A g q a b ψ hk, smul_zero]
  · rw [pushed_apply_of_notMem I a _ hy]
    have hk : toEuclidean.symm y ∉ tsupport ψ := by
      intro hk
      exact hy ⟨_,ht hk,ContinuousLinearEquiv.apply_symm_apply _ _⟩
    exact (negativeChartExpression_eq_zero_of_notMem A g q a b ψ hk).symm

end IndexTheory.Index.Spin4.ChartGraphReconstruction4
