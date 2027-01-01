import IndexTheory.Index.CoulombCutoffPhysicalEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombPhysicalOutputNorm4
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
omit [BoundarylessManifold I M] in
/-- Exact squared norm of the genuine original scalar L2 codifferential. -/
theorem scalar_output_norm_sq (α : SmoothRealOneForm (I := I) (M := M)) :
    ‖smoothDeltaL2 Q α‖^2 = ∫ x, ‖delta0 Q α x‖^2 ∂riemannianVolumeMeasure I M g := by
  change ‖(delta0_memLp Q α).toLp (delta0 Q α)‖^2 = _
  rw [Lp.norm_toLp,toReal_eLpNorm_two_eq_sqrt_integral_norm_sq (delta0_memLp Q α),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

/-- The unchanged physical max-product energy is controlled by the squared
norms of the two actual named L2 outputs. -/
theorem coulomb_energy_le_physical_norms (α : SmoothRealOneForm (I := I) (M := M)) :
    (∫ x, ‖coulombValue C g q hm hq Q α x‖^2 ∂riemannianVolumeMeasure I M g) ≤
      ‖smoothDeltaL2 Q α‖^2 +
        ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖^2 := by
  have hδ := (delta0_memLp Q α).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hc : Continuous (fun x => ‖dPlus C g q hm hq α x‖) :=
    continuous_norm_section (dPlus C g q hm hq α).contMDiff.continuous
  have hd : Integrable (fun x => ‖dPlus C g q hm hq α x‖^2) (riemannianVolumeMeasure I M g) :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoulomb : Continuous (fun x => ‖coulombValue C g q hm hq Q α x‖^2) :=
    (((delta0_contMDiff Q α).continuous.norm).max hc).pow 2
  rw [scalar_output_norm_sq g Q α,norm_smoothEmbedding_sq]
  change _ ≤ (∫ x, ‖delta0 Q α x‖^2 ∂riemannianVolumeMeasure I M g)+
    ∫ x, ‖dPlus C g q hm hq α x‖^2 ∂riemannianVolumeMeasure I M g
  rw [←integral_add hδ hd]
  apply integral_mono (hcoulomb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hδ.add hd)
  intro x
  change (max ‖delta0 Q α x‖ ‖dPlus C g q hm hq α x‖)^2 ≤ _
  rcases le_total ‖delta0 Q α x‖ ‖dPlus C g q hm hq α x‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

end IndexTheory.Index.CoulombPhysicalOutputNorm4
#print axioms IndexTheory.Index.CoulombPhysicalOutputNorm4.coulomb_energy_le_physical_norms
#lint- only unusedArguments simpNF synTaut
