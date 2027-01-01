import IndexTheory.Index.ActualFrozenCoulomb4
import IndexTheory.Index.LocalDirectionalCoulomb4
import IndexTheory.Index.SplitCoulombOperator4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombLocalCoercivity4
open DifferentialGeometry.Geometry.Connection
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
/-- A genuine local integrated first-derivative estimate for the actual Coulomb
chart coefficients. The neighborhood and lower-order constant are produced
from the geometric coefficient formulas before every compact C2 input. -/
theorem exists_actual_chart_coercivity (p : M)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M)) :
    ∃ r : ℝ, 0<r ∧ Metric.ball (centerCoordinate (I := I) p) r ⊆
      chartCoefficientDomain (C := C) p p ∧ ∃ K : ℝ, 0≤K ∧
      ∀ u : EuStd → R4, ContDiff ℝ 2 u → HasCompactSupport u →
        tsupport u ⊆ Metric.ball (centerCoordinate (I := I) p) r →
        (∫ y, ∑ k : Fin 4, ‖fderiv ℝ u y
          (centerDirectionEquiv C g q p (coordinateDirection k))‖^2) ≤
          12*(∫ y, ‖firstOrder (principalCoefficient C g q p p)
            (zerothCoefficient C g q hm hq Q p p θ)
              (fun k => EuclideanSpace.single k 1) u y‖^2)+12*K^2*(∫ y, ‖u y‖^2) := by
  let P := normalizedPrincipal C g q p
  let Z := zerothCoefficient C g q hm hq Q p p θ
  have hP (k : Fin 4) : ContinuousOn (P k) (chartCoefficientDomain (C := C) p p) :=
    normalizedPrincipal_continuousOn C g q hq p k
  have hZ : ContinuousOn Z (chartCoefficientDomain (C := C) p p) :=
    (zerothCoefficient_contDiffOn C g q hm hq Q p p θ).continuousOn
  have hA (k : Fin 4) : scalarPart (P k (centerCoordinate (I := I) p)) = deltaCoefficient k := by
    dsimp only [P]
    rw [normalizedPrincipal_center,scalarPart_symbol]
  have hB (k : Fin 4) : twoFormPart (P k (centerCoordinate (I := I) p)) = plusCoefficient k := by
    dsimp only [P]
    rw [normalizedPrincipal_center,twoFormPart_symbol]
  obtain ⟨r,hr,hsub,K,hK,hbound⟩ := LocalDirectionalCoulomb4.exists_local_coercivity
    (fun k => centerDirectionEquiv C g q p (coordinateDirection k))
    (isOpen_chartCoefficientDomain (C := C) p p) (centerCoordinate (I := I) p)
    (centerCoordinate_mem_domain C p)
    (fun k y => scalarPart (P k y)) (fun k y => twoFormPart (P k y))
    (fun y => scalarPart (Z y)) (fun y => twoFormPart (Z y))
    (fun k => continuous_scalarPart.comp_continuousOn (hP k))
    (fun k => continuous_twoFormPart.comp_continuousOn (hP k))
    (continuous_scalarPart.comp_continuousOn hZ) (continuous_twoFormPart.comp_continuousOn hZ)
    hA hB
  refine ⟨r,hr,hsub,K,hK,?_⟩
  intro u hu huc hus
  have h := hbound u hu huc hus
  simp only [split_firstOrder] at h
  simpa only [P,Z,normalized_operator_eq C g q] using h

end IndexTheory.Index.ActualCoulombLocalCoercivity4
#print axioms IndexTheory.Index.ActualCoulombLocalCoercivity4.exists_actual_chart_coercivity
#lint- only unusedArguments simpNF synTaut
