import IndexTheory.Index.CoulombCutoffCommutator4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombCutoffEnergy4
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
open CoulombCutoffCommutator4 CoulombPhysicalOutputNorm4
omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Literal physical squared L2 norm of the original real coefficient. -/
theorem covector_L2_norm_sq (α : SmoothRealOneForm (I := I) (M := M)) :
    ‖realSmoothEmbedding Q α‖^2 =
      ∫ x, ‖Q.fromRealForm α x‖^2 ∂riemannianVolumeMeasure I M g := by
  rw [realSmoothEmbedding_norm_sq]
  exact integral_congr_ae (Eventually.of_forall fun x => (Q.fromRealForm_norm_sq α x).symm)

private theorem coulomb_sq_integrable (α : SmoothRealOneForm (I := I) (M := M)) :
    Integrable (fun x => ‖coulombValue C g q hm hq Q α x‖^2) (riemannianVolumeMeasure I M g) := by
  have hc : Continuous (fun x => ‖dPlus C g q hm hq α x‖) :=
    continuous_norm_section (dPlus C g q hm hq α).contMDiff.continuous
  exact ((((delta0_contMDiff Q α).continuous.norm).max hc).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem covector_sq_integrable (α : SmoothRealOneForm (I := I) (M := M)) :
    Integrable (fun x => ‖Q.fromRealForm α x‖^2) (riemannianVolumeMeasure I M g) :=
  ((continuous_norm_section (Q.fromRealForm α).contMDiff.continuous).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The sum of the original two output norm-squares differs from their
physical max-product energy by at most the explicit factor two. -/
theorem physical_outputs_le_twice_energy (α : SmoothRealOneForm (I := I) (M := M)) :
    ‖smoothDeltaL2 Q α‖^2 +
      ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖^2 ≤
    2*(∫ x, ‖coulombValue C g q hm hq Q α x‖^2 ∂riemannianVolumeMeasure I M g) := by
  have hδ := (delta0_memLp Q α).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hd : Integrable (fun x => ‖dPlus C g q hm hq α x‖^2) (riemannianVolumeMeasure I M g) :=
    ((continuous_norm_section (dPlus C g q hm hq α).contMDiff.continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [scalar_output_norm_sq g Q α,norm_smoothEmbedding_sq]
  change (∫ x, ‖delta0 Q α x‖^2 ∂riemannianVolumeMeasure I M g)+
    (∫ x, ‖dPlus C g q hm hq α x‖^2 ∂riemannianVolumeMeasure I M g) ≤ _
  rw [←integral_add hδ hd,←integral_const_mul]
  apply integral_mono (hδ.add hd) ((coulomb_sq_integrable C g q hm hq Q α).const_mul 2)
  intro x
  have h1 := (sq_le_sq₀ (norm_nonneg (coulombValue C g q hm hq Q α x).1)
    (norm_nonneg (coulombValue C g q hm hq Q α x))).mpr (norm_fst_le _)
  have h2 := (sq_le_sq₀ (norm_nonneg (coulombValue C g q hm hq Q α x).2)
    (norm_nonneg (coulombValue C g q hm hq Q α x))).mpr (norm_snd_le _)
  change ‖delta0 Q α x‖^2≤_ at h1
  change ‖dPlus C g q hm hq α x‖^2≤_ at h2
  dsimp only [Pi.add_apply]
  nlinarith only [h1,h2]

/-- One genuine cutoff constant bounds the full three-term physical energy
of every cutoff covector by that of the original covector. No H1/H4 norm or
assumed commutator estimate enters this producer. -/
theorem exists_physical_cutoff_energy_bound (ρ : C^∞⟮I,M;ℝ⟯) :
    ∃ A : ℝ, 0≤A ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖smoothDeltaL2 Q (ρ • α)‖^2 +
        ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq (ρ • α))‖^2 +
        ‖realSmoothEmbedding Q (ρ • α)‖^2 ≤
      A*(‖smoothDeltaL2 Q α‖^2 +
        ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖^2 +
        ‖realSmoothEmbedding Q α‖^2) := by
  obtain ⟨R,hR,hbound⟩ := exists_cutoff_pointwise_bound C g q hm hq Q ρ
  refine ⟨5*R^2,mul_nonneg (by norm_num) (sq_nonneg R),?_⟩
  intro α
  have hout : (∫ x, ‖coulombValue C g q hm hq Q (ρ • α) x‖^2 ∂riemannianVolumeMeasure I M g) ≤
      (2*R^2)*((∫ x, ‖coulombValue C g q hm hq Q α x‖^2 ∂riemannianVolumeMeasure I M g)+
        ‖realSmoothEmbedding Q α‖^2) := by
    rw [covector_L2_norm_sq g Q α,←integral_add (coulomb_sq_integrable C g q hm hq Q α)
      (covector_sq_integrable g Q α),←integral_const_mul]
    apply integral_mono (coulomb_sq_integrable C g q hm hq Q (ρ • α))
      (((coulomb_sq_integrable C g q hm hq Q α).add (covector_sq_integrable g Q α)).const_mul _)
    intro x
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr
      (hbound α x).1
    have hp := mul_nonneg (sq_nonneg R)
      (sq_nonneg (‖coulombValue C g q hm hq Q α x‖-‖Q.fromRealForm α x‖))
    dsimp only [Pi.add_apply]
    nlinarith only [hs,hp]
  have hin : ‖realSmoothEmbedding Q (ρ • α)‖^2≤R^2*‖realSmoothEmbedding Q α‖^2 := by
    rw [covector_L2_norm_sq g Q (ρ • α),covector_L2_norm_sq g Q α,←integral_const_mul]
    apply integral_mono (covector_sq_integrable g Q (ρ • α)) ((covector_sq_integrable g Q α).const_mul _)
    intro x
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mpr (hbound α x).2
    simpa only [mul_pow] using hs
  have htwo := physical_outputs_le_twice_energy C g q hm hq Q (ρ • α)
  have hall := coulomb_energy_le_physical_norms C g q hm hq Q α
  have hprod := mul_le_mul_of_nonneg_left hall (by positivity : 0≤4*R^2)
  have hnonneg := mul_nonneg (sq_nonneg R)
    (add_nonneg (sq_nonneg ‖smoothDeltaL2 Q α‖)
      (sq_nonneg ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖))
  nlinarith only [hout,hin,htwo,hprod,hnonneg]

end IndexTheory.Index.CoulombCutoffEnergy4
#print axioms IndexTheory.Index.CoulombCutoffEnergy4.exists_physical_cutoff_energy_bound
#lint- only unusedArguments simpNF synTaut
