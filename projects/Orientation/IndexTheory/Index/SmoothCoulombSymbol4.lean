import IndexTheory.Index.CoulombSymbolEquivalence4
import IndexTheory.Index.DeterminantCurvatureVariation4
import IndexTheory.Index.SmoothRealCodifferential4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothCoulombSymbol4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4 Spin4.BundleSquareTransport4
open MetricComplexCotangent SmoothRealCovectorSharp4 SmoothRealCodifferential4
open SmoothDPlus4 DeterminantCurvatureVariation4
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4
open CoulombPrincipalSymbol4 (imaginaryWedgeForm imaginaryWedgeForm_apply)
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] seminormedAddCommGroupTangentSpace normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem sharp_scalar_product {g : SmoothRiemannianMetric I M} {κ : Type*}
    (Q : MetricCoframeCover g κ) (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    sharpSection Q (φ • α) = smoothSmul φ φ.contMDiff (sharpSection Q α) := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective g x
  ext X
  change g.inner x (metricCovectorSharp g x ((φ • α) x)) X =
    g.inner x (φ x • metricCovectorSharp g x (α x)) X
  rw [metricCovectorSharp_inner,map_smul,smul_apply,metricCovectorSharp_inner]
  rfl

omit [BoundarylessManifold I M] in
/-- The genuine codifferential has the negative differential symbol. -/
theorem delta0_scalar_product {g : SmoothRiemannianMetric I M} {κ : Type*}
    (Q : MetricCoframeCover g κ) (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    delta0 Q (φ • α) x = φ x * delta0 Q α x -
      cutoffDifferential φ.contMDiff x (metricCovectorSharp g x (α x)) := by
  rw [delta0_eq_neg_divergence,sharp_scalar_product,divergence_g_smoothSmul,
    delta0_eq_neg_divergence]
  change -(φ x * divergenceG g (sharpSection Q α) x +
    cutoffDifferential φ.contMDiff x (metricCovectorSharp g x (α x))) = _
  ring

omit [BoundarylessManifold I M] in
private theorem inverse_chart_tangent_center (x : M) (X : TangentSpace I x) :
    mfderiv 𝓘(ℝ,R4) I (extChartAt I x).symm (extChartAt I x x)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ,R4)) (extChartAt I x x)).symm
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)) = X := by
  have h := mfderivWithin_range_extChartAt_symm (I := I) (x := x)
  rw [I.range_eq_univ,mfderivWithin_univ] at h
  rw [h]
  rfl

omit [BoundarylessManifold I M] in
private theorem inverse_pullback_center (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (X : TangentSpace I x) :
    inverseChartPullback α x (extChartAt I x x)
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X) = α x X := by
  dsimp only [inverseChartPullback,ContinuousLinearMap.comp_apply]
  exact (congrArg (fun V : TangentSpace I x =>
    α ((extChartAt I x).symm (extChartAt I x x)) V)
    (inverse_chart_tangent_center (I := I) x X)).trans
      (congrArg (fun y : M => α y X) (extChartAt_to_inv (I := I) x))

omit [BoundarylessManifold I M] in
private theorem scalar_derivative_center (φ : C^∞⟮I,M;ℝ⟯)
    (x : M) (X : TangentSpace I x) :
    fderiv ℝ (fun z => φ ((extChartAt I x).symm z)) (extChartAt I x x)
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X) =
        cutoffDifferential φ.contMDiff x X := by
  have h := fderiv_inverseChart_apply x (mem_extChartAt_target x)
    (φ.contMDiff.mdifferentiable (by simp) ((extChartAt I x).symm (extChartAt I x x)))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
  change _ = mvfderiv I (fun y => φ y) x X
  have hc := congrArg (fun V : TangentSpace I x =>
    mvfderiv I (fun y => φ y) ((extChartAt I x).symm (extChartAt I x x)) V)
      (inverse_chart_tangent_center (I := I) x X)
  exact (h.trans hc).trans
    (congrArg (fun y : M => mvfderiv I (fun z => φ z) y X) (extChartAt_to_inv (I := I) x))

/-- Actual intrinsic exterior Leibniz rule, derived from the genuine inverse-chart
derivative at the center. No exterior-product identity is supplied. -/
theorem realExterior_scalar_product (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    realExterior (φ • α) x ![X,Y] = φ x * realExterior α x ![X,Y] +
      (cutoffDifferential φ.contMDiff x X * α x Y -
        cutoffDifferential φ.contMDiff x Y * α x X) := by
  have hp : inverseChartPullback (φ • α) x =
      fun z => φ ((extChartAt I x).symm z) • inverseChartPullback α x z := by
    funext z
    ext v
    rfl
  have ht := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hf : DifferentiableAt ℝ (fun z => φ ((extChartAt I x).symm z)) (extChartAt I x x) :=
    (φ.contMDiff.contMDiffAt.comp _ ht).contDiffAt.differentiableAt (by simp)
  have ha := (contDiffAt_inverseChartPullback_realOneForm α x
    (mem_extChartAt_target x)).differentiableAt (by simp)
  rw [realExterior_center,realExterior_center,hp]
  simp only [realExteriorDerivative,fderiv_fun_smul hf ha,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    scalar_derivative_center,inverse_pullback_center,extChartAt_to_inv]
  ring

/-- Physical i appears exactly once in the true tangent alternating-form rule. -/
theorem imaginaryExterior_scalar_product (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    imaginaryExterior (φ • α) x = φ x • imaginaryExterior α x +
      imaginaryWedgeForm (cutoffDifferential φ.contMDiff x) (α x) := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    imaginaryExterior_apply,realExterior_scalar_product,imaginaryWedgeForm_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.real_smul]
  ring


section Metric
variable {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The genuine positive imaginary exterior derivative has the projected wedge
symbol, on the original metric C6 fiber and with exactly one physical i. -/
theorem dPlus_scalar_product (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (show C6 from dPlus C g q hm hq (φ • α) x) =
      φ x • (show C6 from dPlus C g q hm hq α x) +
      projection (fiberEquiv C g q x
        (imaginaryWedgeForm (cutoffDifferential φ.contMDiff x) (α x))) := by
  change projection (fiberEquiv C g q x (imaginaryExterior (φ • α) x)) =
    φ x • projection (fiberEquiv C g q x (imaginaryExterior α x)) + _
  rw [imaginaryExterior_scalar_product, map_add, LinearMapClass.map_smul_of_tower,
    map_add, map_smul]

/-- The frozen finite Coulomb symbol is the symbol of the actual codifferential
and dPlus operators, proved by a variable-scalar commutator identity. -/
theorem actual_coulomb_symbol {κ : Type*} (Q : MetricCoframeCover g κ)
    (φ : C^∞⟮I,M;ℝ⟯) (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (delta0 Q (φ • α) x - φ x * delta0 Q α x,
      ((show C6 from dPlus C g q hm hq (φ • α) x) -
        φ x • (show C6 from dPlus C g q hm hq α x))) =
      CoulombPrincipalSymbol4.coulombSymbol
        (CoulombPrincipalSymbol4.covectorCoordinates g x (q (C.indexAt x) x)
          (cutoffDifferential φ.contMDiff x))
        (CoulombPrincipalSymbol4.covectorCoordinates g x (q (C.indexAt x) x) (α x)) := by
  dsimp only
  rw [delta0_scalar_product, CoulombPrincipalSymbol4.coulombSymbol_apply,
    CoulombPrincipalSymbol4.covectorCoordinates_inner]
  apply Prod.ext
  · change φ x * delta0 Q α x - _ - φ x * delta0 Q α x = _
    ring
  · change projection (fiberEquiv C g q x (imaginaryExterior (φ • α) x)) -
      φ x • projection (fiberEquiv C g q x (imaginaryExterior α x)) = _
    rw [imaginaryExterior_scalar_product, map_add, LinearMapClass.map_smul_of_tower,
      map_add, map_smul, add_sub_cancel_left]
    change projection (tangentCoordinatesEquiv g x (q (C.indexAt x) x)
      (imaginaryWedgeForm (cutoffDifferential φ.contMDiff x) (α x))) = _
    rw [CoulombPrincipalSymbol4.tangentCoordinates_imaginaryWedge]
    rfl
end Metric

end IndexTheory.Index.SmoothCoulombSymbol4
#lint- only unusedArguments simpNF synTaut
