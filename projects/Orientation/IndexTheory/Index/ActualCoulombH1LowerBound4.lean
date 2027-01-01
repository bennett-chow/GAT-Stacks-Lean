import IndexTheory.Index.ActualCoulombOriginalCharts4
import IndexTheory.Index.MetricCotangentH1Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombH1LowerBound4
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
universe uM
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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

open FirstOrderJetEnergy4 DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal

open ActualCoulombFinitePartition4 CovectorFiniteH1Relocalization4
  CovectorOriginalChartJets4 OrderedWordNorm FirstOrderJetCoordinates4 HermitianSectionH1

open ActualCoulombOriginalCharts4 MetricCotangentH1Real
/-- A genuine global first-order Coulomb lower estimate on the literal
original real H1 graph norm. Every localization, frozen-symbol coercivity,
IBP, physical density comparison, commutator, mixed frame transition, and
finite partition constant has been proved upstream. The coefficient L2
remainder is retained explicitly; no kernel coercivity is assumed. -/
theorem exists_actual_original_H1_lower_bound
    {J : Type*} [Fintype J] (σ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :
    ∃ K : ℝ, 0 < K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖realSmoothH1 Q σ a b ha hb α‖ ≤
        K * (‖smoothDeltaL2 Q α‖ +
          ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖ +
          ‖realSmoothEmbedding Q α‖) := by
  classical
  choose D hD hDb using fun j => exists_original_chart_L2_bounds C g q hm hq Q
    (a j) (b j) (σ j) (ha j) (hb j)
  let K : ℝ := 1 + ∑ j, (D j + ∑ _r : Fin (Module.finrank ℝ R4), D j)
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ =>
    add_nonneg (hD j).le (Finset.sum_nonneg (fun _ _ => (hD j).le))))
  refine ⟨K,hK,?_⟩
  intro α
  let s : SmoothL2 (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g) := Q.fromRealForm α
  have hsquare := smoothEmbeddingH1_norm_sq I g σ a b ha hb s
  have hsum : 0 ≤ ∑ j, ‖(graphMap I g σ a b ha hb s).snd j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsumsquare : (∑ j, ‖(graphMap I g σ a b ha hb s).snd j‖^2) ≤
      (∑ j, ‖(graphMap I g σ a b ha hb s).snd j‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  have hproduct : 0 ≤ ‖s‖ * ∑ j, ‖(graphMap I g σ a b ha hb s).snd j‖ := mul_nonneg (norm_nonneg s) hsum
  have hgraph : ‖smoothEmbeddingH1 I g σ a b ha hb s‖ ≤
      ‖s‖ + ∑ j, (‖smoothChartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j) s‖ +
        ∑ r : Fin (Module.finrank ℝ R4),
          ‖derivativeL2Linear I (a j) (b j) (σ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single r 1) (Q.fromRealForm α)‖) := by
    calc
      _ ≤ ‖s‖ + ∑ j, ‖(graphMap I g σ a b ha hb s).snd j‖ := by
        nlinarith [norm_nonneg (smoothEmbeddingH1 I g σ a b ha hb s),norm_nonneg s]
      _ = _ := by
        congr 1
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro j _
        rw [Fintype.sum_option]
        rfl
  have hs : ‖s‖ = ‖realSmoothEmbedding Q α‖ := by
    change ‖s‖ = ‖smoothEmbedding I (riemannianVolumeMeasure I M g) s‖
    exact (smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map s |>.symm
  have hbase : ‖s‖ ≤ physicalSize C g q hm hq Q α := by
    rw [hs]
    unfold physicalSize
    exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖smoothEmbeddingH1 I g σ a b ha hb s‖ ≤ K * physicalSize C g q hm hq Q α
  calc
    _ ≤ ‖s‖ + ∑ j, (‖smoothChartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j) s‖ +
        ∑ r : Fin (Module.finrank ℝ R4),
          ‖derivativeL2Linear I (a j) (b j) (σ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single r 1) (Q.fromRealForm α)‖) := hgraph
    _ ≤ physicalSize C g q hm hq Q α + ∑ j,
        (D j * physicalSize C g q hm hq Q α +
          ∑ _r : Fin (Module.finrank ℝ R4), D j * physicalSize C g q hm hq Q α) := by
      apply add_le_add hbase
      apply Finset.sum_le_sum
      intro j _
      exact add_le_add (hDb j α).1 (Finset.sum_le_sum (fun r _ => (hDb j α).2 r))
    _ = _ := by simp only [K,add_mul,one_mul,Finset.sum_mul]

end IndexTheory.Index.ActualCoulombH1LowerBound4
#print axioms IndexTheory.Index.ActualCoulombH1LowerBound4.exists_actual_original_H1_lower_bound
#lint- only unusedArguments simpNF synTaut
