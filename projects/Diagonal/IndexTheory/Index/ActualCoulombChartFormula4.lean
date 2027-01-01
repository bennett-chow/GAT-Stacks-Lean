import IndexTheory.Index.ActualCoulombDirectionalFormula4
import IndexTheory.Index.ScalarFrameVector4
import IndexTheory.Index.CutoffPrincipal4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombChartFormula4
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

/-- Actual chart principal coefficients of delta plus physical dPlus. -/
def principalCoefficient (a b : M) (k : Fin (Module.finrank ℝ R4)) (y : EuStd) :
    R4 →L[ℝ] (ℝ × C6) :=
  ChartCoefficientAlgebra.principalCoefficient
    (fun r => pushedFrameDirection (C := C) g q a b r y)
    (fun r => coulombSymbol (coordinateDirection r)) k

/-- Actual zeroth-order coefficient: the original operator applied to the fixed
smooth metric frame extensions. -/
def zerothCoefficient (a b : M) (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M))
    (y : EuStd) : R4 →L[ℝ] (ℝ × C6) :=
  ∑ j, (EuclideanSpace.proj j).smulRight
    (fixedValue C g q hm hq Q (C.indexAt b) (θ j) (chartInverse (I := I) a y))

/-- Four actual smooth scalar coefficients pulled into the original chart. -/
def chartVector (a : M) (φ : Fin 4 → C^∞⟮I,M;ℝ⟯) : EuStd → R4 :=
  scalarVector (fun j y => φ j (chartInverse (I := I) a y))

/-- Exact actual manifold-to-coordinate first-order representation, with both
original output factors and every lower-order frame term. -/
theorem actual_chart_formula (a b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (φ : Fin 4 → C^∞⟮I,M;ℝ⟯) (y : EuStd)
    (hy : y ∈ chartCoefficientDomain (C := C) a b)
    (hηy : η (chartInverse (I := I) a y)=1) :
    let θ := cutoffFrameForm (spinMetricCover C q hq) b η hη
    fixedValue C g q hm hq Q (C.indexAt b) (∑ j, φ j • θ j)
        (chartInverse (I := I) a y) =
      firstOrder (principalCoefficient C g q a b) (zerothCoefficient C g q hm hq Q a b θ)
        (fun k => EuclideanSpace.single k 1) (chartVector a φ) y := by
  dsimp only
  rw [actual_directional_formula C g q hm hq Q b η hη φ _
    ((mem_chartCoefficientDomain (C := C) a b y).mp hy).2 hηy]
  have hφ (j : Fin 4) : DifferentiableAt ℝ
      (fun z => φ j (chartInverse (I := I) a z)) y :=
    (contDiffAt_chartInverse_comp (C := C) a b (φ j).contMDiff.contMDiffOn hy).differentiableAt (by simp)
  have hd (r : Fin 4) : fderiv ℝ (chartVector a φ) y
      (pushedFrameDirection (C := C) g q a b r y) =
      ∑ j, cutoffDifferential (φ j).contMDiff (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (coordinateDirection r)) • coordinateDirection j := by
    rw [chartVector,scalarVector_fderiv _ y hφ]
    apply Finset.sum_congr rfl
    intro j _
    rw [cutoff_derivative_frame g q (φ j).contMDiff a b r hy]
    rfl
  have hp := ChartCoefficientAlgebra.sum_directional_eq_coefficients
    (fun r => pushedFrameDirection (C := C) g q a b r y)
    (fun r => coulombSymbol (coordinateDirection r)) (fun _ => 0)
    (fderiv ℝ (chartVector a φ) y) (0:R4)
  simp only [zero_apply,add_zero,ChartCoefficientAlgebra.zeroOrderCoefficient,
    ContinuousLinearMap.comp_zero,Finset.sum_const_zero] at hp
  change (∑ r, coulombSymbol (coordinateDirection r)
    (fderiv ℝ (chartVector a φ) y (pushedFrameDirection (C := C) g q a b r y))) =
      ∑ k, principalCoefficient C g q a b k y
        (fderiv ℝ (chartVector a φ) y (EuclideanSpace.single k 1)) at hp
  simp_rw [hd] at hp
  rw [hp]
  unfold firstOrder zerothCoefficient
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
  have hv (j : Fin 4) : (EuclideanSpace.proj j) (chartVector a φ y) = φ j (chartInverse (I := I) a y) := by
    change scalarVector (fun j z => φ j (chartInverse (I := I) a z)) y j = _
    exact scalarVector_apply _ y j
  simp only [hv]
  exact add_comm _ _

end IndexTheory.Index.ActualCoulombChartFormula4
#print axioms IndexTheory.Index.ActualCoulombChartFormula4.actual_chart_formula
#lint- only unusedArguments simpNF synTaut
