import IndexTheory.Index.ActualCoulombCutoffImage4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCutoffLocalEnergy4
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
open ActualCoulombCutoffImage4 ActualCoulombCoordinateCoercivity4
variable [T2Space M]
/-- A constant before all genuine cutoffs and covectors, with the physical
original delta/d-plus output under the chart integral. No C2 chart-input
assumption remains: the actual cutoff zero extension supplies it. -/
theorem fixed_frame_cutoff_energy (p : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt p)) :
    ∃ r : ℝ, 0<r ∧ ∃ B : ℝ, 0≤B ∧
      ∀ (ρ : C^∞⟮I,M;ℝ⟯)
        (_ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H p).source)
        (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt p)),
        (∀ x ∈ tsupport (ρ : M → ℝ), η x=1) →
        ((fun x => toEuclidean (extChartAt I p x)) '' tsupport (ρ : M → ℝ)) ⊆
          Metric.ball (centerCoordinate (I := I) p) r →
        ∀ α : SmoothRealOneForm (I := I) (M := M),
        let u := chartZeroVector (spinMetricCover C q hq) p p ρ hρ α
        let K := (fun x => toEuclidean (extChartAt I p x)) '' tsupport (ρ : M → ℝ)
        (∫ y, ‖u y‖^2)+(∫ y, ∑ k, ‖fderiv ℝ u y (EuclideanSpace.single k 1)‖^2) ≤
          B*((∫ y, (K.indicator (fun z => ‖(delta0 Q (ρ • α) (chartInverse (I := I) p z),
            show C6 from dPlus C g q hm hq (ρ • α) (chartInverse (I := I) p z))‖) y)^2)+
            (∫ y, ‖u y‖^2)) := by
  obtain ⟨r,hr,_,B,hB,hbound⟩ := exists_actual_coordinate_coercivity C g q hm hq Q p
    (cutoffFrameForm (spinMetricCover C q hq) p η hη)
  refine ⟨r,hr,B,hB,?_⟩
  intro ρ ha hρ hone himage α
  have hu := chartZeroVector_regular (spinMetricCover C q hq) p p ρ ha hρ α
  have h := hbound _ (hu.1.of_le (by simp)) hu.2.1 (hu.2.2.trans himage)
  simp_rw [zero_chart_operator_norm C g q hm hq Q p p ρ η ha hρ hη hone α] at h
  exact h

end IndexTheory.Index.ActualCutoffLocalEnergy4
#print axioms IndexTheory.Index.ActualCutoffLocalEnergy4.fixed_frame_cutoff_energy
#lint- only unusedArguments simpNF synTaut
