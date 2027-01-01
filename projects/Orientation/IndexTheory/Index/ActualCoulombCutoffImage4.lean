import IndexTheory.Index.ActualCoulombZeroChart4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombCutoffImage4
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
open ActualCoulombZeroChart4
variable [CompactSpace M]
/-- The actual operator on a genuine compact chart input has exactly the
physical original output norm, extended by zero on the actual cutoff image. -/
theorem zero_chart_operator_norm (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) (y : EuStd) :
    let θ := cutoffFrameForm (spinMetricCover C q hq) b η hη
    let K := (fun x => toEuclidean (extChartAt I a x)) '' tsupport (ρ : M → ℝ)
    ‖firstOrder (principalCoefficient C g q a b) (zerothCoefficient C g q hm hq Q a b θ)
        (fun k => EuclideanSpace.single k 1)
        (chartZeroVector (spinMetricCover C q hq) a b ρ hρ α) y‖ =
      K.indicator (fun z => ‖(delta0 Q (ρ • α) (chartInverse (I := I) a z),
        show C6 from dPlus C g q hm hq (ρ • α) (chartInverse (I := I) a z))‖) y := by
  classical
  dsimp only
  let K := (fun x => toEuclidean (extChartAt I a x)) '' tsupport (ρ : M → ℝ)
  by_cases hy : y ∈ K
  · rw [Set.indicator_of_mem hy]
    obtain ⟨x,hx,rfl⟩ := hy
    have hxs : x ∈ (extChartAt I a).source := by
      simpa only [extChartAt_source] using ha hx
    have he : chartInverse (I := I) a (toEuclidean (extChartAt I a x)) = x := by
      simp only [chartInverse,ContinuousLinearEquiv.symm_apply_apply,(extChartAt I a).left_inv hxs]
    have hd : toEuclidean (extChartAt I a x) ∈ chartCoefficientDomain (C := C) a b := by
      apply (mem_chartCoefficientDomain (C := C) a b _).mpr
      exact ⟨by simpa only [ContinuousLinearEquiv.symm_apply_apply] using (extChartAt I a).map_source hxs,
        by rw [he]; exact hρ hx⟩
    have hf := zero_chart_operator_formula C g q hm hq Q a b ρ η hρ hη hone α
      (toEuclidean (extChartAt I a x)) hd (by rw [he]; exact hone x hx)
    dsimp only at hf
    rw [←hf]
    exact fixedValue_norm C g q hm hq Q (C.indexAt b) (ρ • α) _ (by rw [he]; exact hρ hx)
  · rw [Set.indicator_of_notMem hy]
    have hs := (chartZeroVector_regular (spinMetricCover C q hq) a b ρ ha hρ α).2.2
    have hn : y ∉ tsupport (chartZeroVector (spinMetricCover C q hq) a b ρ hρ α) :=
      fun h => hy (hs h)
    simp only [firstOrder,fderiv_of_notMem_tsupport ℝ hn,
      image_eq_zero_of_notMem_tsupport hn,zero_apply,map_zero,Finset.sum_const_zero,add_zero,norm_zero]

end IndexTheory.Index.ActualCoulombCutoffImage4
#print axioms IndexTheory.Index.ActualCoulombCutoffImage4.zero_chart_operator_norm
#lint- only unusedArguments simpNF synTaut
