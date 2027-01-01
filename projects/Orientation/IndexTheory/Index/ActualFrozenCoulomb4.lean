import IndexTheory.Index.CoulombCenterNormalization4
import IndexTheory.Index.CoulombFrozenFrameAlgebra4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualFrozenCoulomb4
open DifferentialGeometry.Geometry.Connection
open CoulombCenterNormalization4 CoulombFrozenFrameAlgebra4
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4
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

omit hm hq Q [I.Boundaryless] [BoundarylessManifold I M] in
/-- Changing from coordinate derivatives to the actual frozen center directions
preserves the whole first-order expression, including its zeroth-order part. -/
theorem normalized_operator_eq (p : M) (Z : EuStd → R4 →L[ℝ] (ℝ × C6))
    (u : EuStd → R4) (y : EuStd) :
    firstOrder (normalizedPrincipal C g q p) Z
      (fun k => centerDirectionEquiv C g q p (coordinateDirection k)) u y =
    firstOrder (principalCoefficient C g q p p) Z
      (fun k => EuclideanSpace.single k 1) u y := by
  unfold firstOrder
  congr 1
  exact (principal_frozen_basis (centerDirectionEquiv C g q p)
    (fun r => pushedFrameDirection (C := C) g q p p r y) (fderiv ℝ u y)).trans
      (principal_eq_directional (fun r => pushedFrameDirection (C := C) g q p p r y)
        (fderiv ℝ u y)).symm

/-- Literal actual smooth cutoff-frame value in frozen center directions. -/
theorem actual_frozen_formula (p : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt p))
    (φ : Fin 4 → C^∞⟮I,M;ℝ⟯) (y : EuStd)
    (hy : y ∈ chartCoefficientDomain (C := C) p p)
    (hηy : η (chartInverse (I := I) p y)=1) :
    let θ := cutoffFrameForm (spinMetricCover C q hq) p η hη
    fixedValue C g q hm hq Q (C.indexAt p) (∑ j, φ j • θ j)
        (chartInverse (I := I) p y) =
      firstOrder (normalizedPrincipal C g q p) (zerothCoefficient C g q hm hq Q p p θ)
        (fun k => centerDirectionEquiv C g q p (coordinateDirection k))
        (chartVector p φ) y := by
  dsimp only
  rw [normalized_operator_eq C g q]
  exact actual_chart_formula C g q hm hq Q p p η hη φ y hy hηy

end IndexTheory.Index.ActualFrozenCoulomb4
#print axioms IndexTheory.Index.ActualFrozenCoulomb4.actual_frozen_formula
#lint- only unusedArguments simpNF synTaut
