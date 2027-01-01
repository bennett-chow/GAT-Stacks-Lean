import IndexTheory.Index.ActualCoulombFinitePartition4
import IndexTheory.Index.CovectorFiniteH1Relocalization4
import IndexTheory.Index.FirstOrderJetCoordinates4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombOriginalCharts4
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
/-- The genuine local Coulomb estimates control every original covector
chart at order one. The finite cover, all mixed frame matrices, and the
actual base-chart diffeomorphisms are constructed, not assumed. -/
theorem exists_original_cutoff_weak_H1_bound (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ D : ℝ, 0 < D ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4),
      MemWkp 1 2 (fun y => chartZeroVector Q a b χ hb α y r) univ ∧
      iteratedWeakSobolevNorm 1 2 (fun y => chartZeroVector Q a b χ hb α y r) univ ≤
        ENNReal.ofReal D * ENNReal.ofReal (physicalSize C g q hm hq Q α) := by
  obtain ⟨J,hJ,ρ,c,hpa,hpb,B,hB,hlocal⟩ :=
    exists_actual_finite_partition_H1_bound C g q hm hq Q
  exact exists_cutoff_bound_of_finite_local_bounds (spinMetricCover C q hq) Q ρ c c
    hpa hpb (physicalSize C g q hm hq Q) B hB (fun α j r => (hlocal α j r).2) a b χ ha hb

/-- The literal original COMPLEX cotangent chart jet is controlled, after
proving that its real part is the estimated real vector and its imaginary
part vanishes. No auxiliary H1 norm replaces the existing graph norm. -/
theorem exists_original_chart_jet_bound (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      orderedJetNorm 1 (chartCoordinatesLinear I a b χ (Q.fromRealForm α)) ≤
        ENNReal.ofReal D * ENNReal.ofReal (physicalSize C g q hm hq Q α) := by
  obtain ⟨D,hD,hbound⟩ := exists_original_cutoff_weak_H1_bound C g q hm hq Q a b χ ha hb
  refine ⟨4*D,mul_pos (by norm_num) hD,?_⟩
  intro α
  calc
    _ ≤ ∑ r : Fin 4, iteratedWeakSobolevNorm 1 2
        (fun y => chartZeroVector Q a b χ hb α y r) univ := original_chart_jet_le Q a b χ ha hb α
    _ ≤ ∑ _r : Fin 4, ENNReal.ofReal D * ENNReal.ofReal (physicalSize C g q hm hq Q α) :=
      Finset.sum_le_sum (fun r _ => (hbound α r).2)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat,mul_assoc]
                norm_num

/-- Both value and derivative entries are the original ordinary-L2 entries
of the original H1 graph, with one constant before all smooth covectors. -/
theorem exists_original_chart_L2_bounds (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖smoothChartL2 I g a b χ.contMDiff ha hb (Q.fromRealForm α)‖ ≤
        D * physicalSize C g q hm hq Q α ∧
      ∀ r : Fin (Module.finrank ℝ R4),
      ‖derivativeL2Linear I a b χ.contMDiff ha hb (EuclideanSpace.single r 1) (Q.fromRealForm α)‖ ≤
        D * physicalSize C g q hm hq Q α := by
  obtain ⟨D,hD,hbound⟩ := exists_original_chart_jet_bound C g q hm hq Q a b χ ha hb
  refine ⟨D,hD,?_⟩
  intro α
  have hN := physicalSize_nonneg C g q hm hq Q α
  have hreal (v : ℝ≥0∞) (hv : v ≤ ENNReal.ofReal D * ENNReal.ofReal (physicalSize C g q hm hq Q α)) :
      v.toReal ≤ D * physicalSize C g q hm hq Q α := by
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hv
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD.le,ENNReal.toReal_ofReal hN] using ht
  constructor
  · change ‖(chartCoordinates_memLp I a b χ.contMDiff ha hb (Q.fromRealForm α)).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    exact hreal _ ((value_le_first_jet _).trans (hbound α))
  · intro r
    change ‖(chartCoordinates_fderiv_memLp I a b χ.contMDiff ha hb (Q.fromRealForm α) _).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    exact hreal _ ((derivative_le_first_jet _ r).trans (hbound α))

end IndexTheory.Index.ActualCoulombOriginalCharts4
#print axioms IndexTheory.Index.ActualCoulombOriginalCharts4.exists_original_chart_L2_bounds
#lint- only unusedArguments simpNF synTaut
