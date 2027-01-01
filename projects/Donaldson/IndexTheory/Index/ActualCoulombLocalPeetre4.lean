import IndexTheory.Index.CoulombCutoffEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombLocalPeetre4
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
open CoulombCutoffSupport4 SupportedChartIndicator4 PushedPhysicalEnergy4
open CovectorCoordinateNorm4 MetricCotangentL2Real ActualCoulombFrameFormula4
open DifferentialGeometry.Integral.Measure
variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionLocalL2 Spin4.ConnectionH1Comparison4
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
open CoulombPhysicalOutputNorm4 CoulombCutoffPhysicalEnergy4 ActualCoulombNeighborhoodEnergy4
variable [SigmaCompactSpace M]
open CoulombCutoffEnergy4 ActualCoulombPhysicalNeighborhood4
/-- Actual local H1 control by the ORIGINAL uncut physical L2 outputs and
coefficient L2 norm. A genuine cutoff commutator is proved and absorbed into
the lower-order term; no global Hodge, T3, H1, or H4 estimate is assumed. -/
theorem exists_actual_local_Peetre (p : M) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ U ⊆ (chartAt H p).source ∧
      ∃ hUb : U ⊆ C.baseSet (C.indexAt p),
        ∀ (ρ : C^∞⟮I,M;ℝ⟯) (hρU : tsupport (ρ : M → ℝ) ⊆ U),
        ∃ B : ℝ, 0≤B ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        let u := chartZeroVector (spinMetricCover C q hq) p p ρ (hρU.trans hUb) α
        (∫ y, ‖u y‖^2)+(∫ y, ∑ k, ‖fderiv ℝ u y (EuclideanSpace.single k 1)‖^2) ≤
          B*(‖smoothDeltaL2 Q α‖^2 +
            ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖^2 +
            ‖realSmoothEmbedding Q α‖^2) := by
  obtain ⟨U,hU,hp,hUa,hUb,B₀,hB₀,hbound⟩ :=
    exists_actual_physical_neighborhood_energy C g q hm hq Q p
  refine ⟨U,hU,hp,hUa,hUb,?_⟩
  intro ρ hρU
  obtain ⟨A,hA,hcut⟩ := exists_physical_cutoff_energy_bound C g q hm hq Q ρ
  refine ⟨B₀*A,mul_nonneg hB₀ hA,?_⟩
  intro α
  exact (hbound ρ hρU α).trans ((mul_le_mul_of_nonneg_left (hcut α) hB₀).trans_eq (mul_assoc _ _ _).symm)

end IndexTheory.Index.ActualCoulombLocalPeetre4
#print axioms IndexTheory.Index.ActualCoulombLocalPeetre4.exists_actual_local_Peetre
#lint- only unusedArguments simpNF synTaut
