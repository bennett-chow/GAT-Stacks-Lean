import IndexTheory.Index.ActualCoulombCoefficientRegularity4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombCutoffChart4
open ActualCoulombChartFormula4 ActualCoulombCoefficientRegularity4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4
  CoulombBilinearCoordinates4 FlatCoulombEnergy4 ScalarFrameVector4
  ActualCoulombDirectionalFormula4 Spin4.ChartCoefficients4 Spin4.CutoffPrincipal4
  FirstOrderGraphMollification
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
/-- Internally constructed smooth first-order coefficients represent the actual
original cutoff operator. The coefficients and frame extensions are chosen
before every input covector. -/
theorem exists_actual_cutoff_chart_representation (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ η : C^∞⟮I,M;ℝ⟯, ∃ hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b),
      let θ := cutoffFrameForm (spinMetricCover C q hq) b η hη
      (∀ k, ContDiffOn ℝ ∞ (principalCoefficient C g q a b k)
        (chartCoefficientDomain (C := C) a b)) ∧
      ContDiffOn ℝ ∞ (zerothCoefficient C g q hm hq Q a b θ)
        (chartCoefficientDomain (C := C) a b) ∧
      ∀ α : SmoothRealOneForm (I := I) (M := M), ∀ y ∈ chartCoefficientDomain (C := C) a b,
        chartInverse (I := I) a y ∈ tsupport (ρ : M → ℝ) →
        fixedValue C g q hm hq Q (C.indexAt b) (ρ • α) (chartInverse (I := I) a y) =
          firstOrder (principalCoefficient C g q a b) (zerothCoefficient C g q hm hq Q a b θ)
            (fun k => EuclideanSpace.single k 1)
            (chartVector a (cutoffCoefficient (spinMetricCover C q hq) b ρ hρ α)) y := by
  obtain ⟨η,hη,hηone⟩ := exists_outer_cutoff (spinMetricCover C q hq) b ρ hρ
  refine ⟨η,hη,fun k => principalCoefficient_contDiffOn C g q hq a b k,
    zerothCoefficient_contDiffOn C g q hm hq Q a b _,?_⟩
  intro α y hy hρy
  rw [cutoff_reconstruction (spinMetricCover C q hq) b ρ η hρ hη hηone α]
  exact actual_chart_formula C g q hm hq Q a b η hη
    (cutoffCoefficient (spinMetricCover C q hq) b ρ hρ α) y hy (hηone _ hρy)

end IndexTheory.Index.ActualCoulombCutoffChart4
#print axioms IndexTheory.Index.ActualCoulombCutoffChart4.exists_actual_cutoff_chart_representation
#lint- only unusedArguments simpNF synTaut
