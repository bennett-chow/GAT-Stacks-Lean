import IndexTheory.Index.ActualCoulombCoordinateCoercivity4
import IndexTheory.Index.CovectorChartZeroExtension4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombZeroChart4
open DifferentialGeometry.Geometry.Connection
open ActualCoulombLocalCoercivity4 FrozenGradientComparison4
open ActualFrozenCoulomb4 LocalDirectionalCoulomb4 SplitCoulombOperator4
open CoulombCenterNormalization4 CoulombFrozenFrameAlgebra4
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4
  CoulombBilinearCoordinates4 FlatCoulombEnergy4 ScalarFrameVector4
  ActualCoulombDirectionalFormula4 Spin4.ChartCoefficients4 Spin4.CutoffPrincipal4
  FirstOrderGraphMollification
open MeasureTheory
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

open CovectorChartZeroExtension4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
/-- Germ agreement substitutes the genuine compact zero extension into the
actual differential expression. -/
theorem zero_chart_operator_formula (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) (y : EuStd)
    (hy : y ∈ chartCoefficientDomain (C := C) a b)
    (hηy : η (chartInverse (I := I) a y)=1) :
    let θ := cutoffFrameForm (spinMetricCover C q hq) b η hη
    fixedValue C g q hm hq Q (C.indexAt b) (ρ • α) (chartInverse (I := I) a y) =
      firstOrder (principalCoefficient C g q a b) (zerothCoefficient C g q hm hq Q a b θ)
        (fun k => EuclideanSpace.single k 1)
        (chartZeroVector (spinMetricCover C q hq) a b ρ hρ α) y := by
  dsimp only
  have ht : y ∈ chartTargetEuclid (I := I) a := by
    refine ⟨toEuclidean.symm y, ((mem_chartCoefficientDomain (C := C) a b y).mp hy).1, ?_⟩
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have he := chartZeroVector_eventuallyEq (spinMetricCover C q hq) a b ρ hρ α ht
  rw [cutoff_reconstruction (spinMetricCover C q hq) b ρ η hρ hη hone α,
    actual_chart_formula C g q hm hq Q a b η hη _ y hy hηy]
  simp only [firstOrder,he.fderiv_eq,he.eq_of_nhds]

end IndexTheory.Index.ActualCoulombZeroChart4
#print axioms IndexTheory.Index.ActualCoulombZeroChart4.zero_chart_operator_formula
#lint- only unusedArguments simpNF synTaut
