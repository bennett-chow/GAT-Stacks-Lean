import IndexTheory.Index.ActualCoulombLocalCoercivity4
import IndexTheory.Index.FrozenGradientComparison4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombCoordinateCoercivity4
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

variable [T2Space M]
/-- The actual local first-order chart operator controls the full original
standard-coordinate H1 energy. One geometry/frame constant precedes every
compact C2 input. The original max product output norm is retained. -/
theorem exists_actual_coordinate_coercivity (p : M)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M)) :
    ∃ r : ℝ, 0<r ∧ Metric.ball (centerCoordinate (I := I) p) r ⊆
      chartCoefficientDomain (C := C) p p ∧ ∃ B : ℝ, 0≤B ∧
      ∀ u : EuStd → R4, ContDiff ℝ 2 u → HasCompactSupport u →
        tsupport u ⊆ Metric.ball (centerCoordinate (I := I) p) r →
        (∫ y, ‖u y‖^2)+(∫ y, ∑ k, ‖fderiv ℝ u y (EuclideanSpace.single k 1)‖^2) ≤
          B*((∫ y, ‖firstOrder (principalCoefficient C g q p p)
            (zerothCoefficient C g q hm hq Q p p θ)
              (fun k => EuclideanSpace.single k 1) u y‖^2)+(∫ y, ‖u y‖^2)) := by
  obtain ⟨r,hr,hsub,K,hK,hbound⟩ := exists_actual_chart_coercivity C g q hm hq Q p θ
  let c := comparisonConstant (centerDirectionEquiv C g q p)
  have hc : 0≤c := comparisonConstant_nonneg _
  let A := 12*c
  let D := 1+12*c*K^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨r,hr,hsub,A+D,add_nonneg hA hD,?_⟩
  intro u hu huc hus
  let N := ∫ y, ‖u y‖^2
  let P := ∫ y, ‖firstOrder (principalCoefficient C g q p p)
    (zerothCoefficient C g q hm hq Q p p θ) (fun k => EuclideanSpace.single k 1) u y‖^2
  have hN : 0≤N := integral_nonneg (fun _ => sq_nonneg _)
  have hP : 0≤P := integral_nonneg (fun _ => sq_nonneg _)
  have hstd := integral_standard_gradient_le (centerDirectionEquiv C g q p) u hu huc
  have hfreeze := mul_le_mul_of_nonneg_left (hbound u hu huc hus) hc
  have hsum : N+(∫ y, ∑ k, ‖fderiv ℝ u y (EuclideanSpace.single k 1)‖^2) ≤ A*P+D*N := by
    dsimp only [A,D,N,P,c] at hfreeze ⊢
    nlinarith only [hstd,hfreeze]
  exact hsum.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hP)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hN)).trans_eq (mul_add _ _ _).symm)

end IndexTheory.Index.ActualCoulombCoordinateCoercivity4
#print axioms IndexTheory.Index.ActualCoulombCoordinateCoercivity4.exists_actual_coordinate_coercivity
#lint- only unusedArguments simpNF synTaut
