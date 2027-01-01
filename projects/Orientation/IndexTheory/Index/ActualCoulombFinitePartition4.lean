import IndexTheory.Index.ActualCoulombLocalPeetre4
import IndexTheory.Index.FirstOrderJetEnergy4
import IndexTheory.Index.HermitianSectionChartCover
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombFinitePartition4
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
/-- The three ORIGINAL physical L2 norms, with their existing carriers. -/
def physicalSize (α : SmoothRealOneForm (I := I) (M := M)) : ℝ :=
  ‖smoothDeltaL2 Q α‖ +
  ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖ +
  ‖realSmoothEmbedding Q α‖

theorem physicalSize_nonneg (α : SmoothRealOneForm (I := I) (M := M)) :
    0 ≤ physicalSize C g q hm hq Q α :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Compactness constructs a finite actual partition on the proved coercive
neighborhoods. All local constants precede every smooth real covector. -/
theorem exists_actual_finite_partition_H1_bound :
    ∃ (J : Type uM) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I M univ) (c : J → M)
      (_ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (c j)).source)
      (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (c j)))
      (B : J → Fin 4 → ℝ),
      (∀ j r, 0 ≤ B j r) ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M)) (j : J) (r : Fin 4),
      MemWkp 1 2 (fun y => chartZeroVector (spinMetricCover C q hq) (c j) (c j) (ρ j) (hb j) α y r) univ ∧
      iteratedWeakSobolevNorm 1 2
        (fun y => chartZeroVector (spinMetricCover C q hq) (c j) (c j) (ρ j) (hb j) α y r) univ ≤
        ENNReal.ofReal (B j r) * ENNReal.ofReal (physicalSize C g q hm hq Q α) := by
  classical
  choose U hU hp hUa hUb hbound using fun p =>
    ActualCoulombLocalPeetre4.exists_actual_local_Peetre C g q hm hq Q p
  obtain ⟨J,hJ,ρ,c,ha,hρU⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds
    I U (fun p => (hU p).mem_nhds (hp p))
  let hb (j : J) : tsupport (ρ j) ⊆ C.baseSet (C.indexAt (c j)) := (hρU j).trans (hUb (c j))
  choose A hA hAb using fun j => hbound (c j) (ρ j) (hρU j)
  let L (r : Fin 4) : R4 →L[ℝ] ℝ := EuclideanSpace.proj r
  let B (j : J) (r : Fin 4) := ‖L r‖ * wordCount (Module.finrank ℝ R4) * Real.sqrt (A j)
  refine ⟨J,hJ,ρ,c,ha,hb,B,fun j r => mul_nonneg
    (mul_nonneg (norm_nonneg _) (wordCount_nonneg _)) (Real.sqrt_nonneg _),?_⟩
  intro α j r
  have hreg := chartZeroVector_regular (spinMetricCover C q hq) (c j) (c j) (ρ j) (ha j) (hb j) α
  have hsize := physicalSize_nonneg C g q hm hq Q α
  have henergy : ‖smoothDeltaL2 Q α‖^2 +
      ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖^2 +
      ‖realSmoothEmbedding Q α‖^2 ≤ (physicalSize C g q hm hq Q α) ^ 2 := by
    unfold physicalSize
    nlinarith [norm_nonneg (smoothDeltaL2 Q α),
      norm_nonneg (smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)),
      norm_nonneg (realSmoothEmbedding Q α),
      mul_nonneg (norm_nonneg (smoothDeltaL2 Q α))
        (norm_nonneg (smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α))),
      mul_nonneg (norm_nonneg (smoothDeltaL2 Q α)) (norm_nonneg (realSmoothEmbedding Q α)),
      mul_nonneg (norm_nonneg (smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)))
        (norm_nonneg (realSmoothEmbedding Q α))]
  have hbound' := (hAb j α).trans (mul_le_mul_of_nonneg_left henergy (hA j))
  have heq : A j * (physicalSize C g q hm hq Q α) ^ 2 =
      (Real.sqrt (A j) * physicalSize C g q hm hq Q α) ^ 2 := by rw [mul_pow,Real.sq_sqrt (hA j)]
  have ht := weakSobolev_one_le (L r) hreg.1 hreg.2.1
    (mul_nonneg (Real.sqrt_nonneg _) hsize) (hbound'.trans_eq heq)
  refine ⟨ht.1,ht.2.trans_eq ?_⟩
  rw [← ENNReal.ofReal_mul (show 0 ≤ B j r from mul_nonneg
    (mul_nonneg (norm_nonneg _) (wordCount_nonneg _)) (Real.sqrt_nonneg _))]
  congr 1
  dsimp [B]
  ring

end IndexTheory.Index.ActualCoulombFinitePartition4
#print axioms IndexTheory.Index.ActualCoulombFinitePartition4.exists_actual_finite_partition_H1_bound
#lint- only unusedArguments simpNF synTaut
