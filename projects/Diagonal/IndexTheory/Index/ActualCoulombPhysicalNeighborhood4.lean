import IndexTheory.Index.CoulombPhysicalOutputNorm4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombPhysicalNeighborhood4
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
/-- A genuine local covector H1 lower estimate in the ORIGINAL physical L2
norms. The open neighborhood and constant are chosen before every supported
cutoff and smooth covector; density, compact zero extension, and exact original
operator identities are all proved, not supplied as hypotheses. -/
theorem exists_actual_physical_neighborhood_energy (p : M) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ U ⊆ (chartAt H p).source ∧
      ∃ hUb : U ⊆ C.baseSet (C.indexAt p), ∃ B : ℝ, 0≤B ∧
        ∀ (ρ : C^∞⟮I,M;ℝ⟯) (hρU : tsupport (ρ : M → ℝ) ⊆ U)
          (α : SmoothRealOneForm (I := I) (M := M)),
        let u := chartZeroVector (spinMetricCover C q hq) p p ρ (hρU.trans hUb) α
        (∫ y, ‖u y‖^2)+(∫ y, ∑ k, ‖fderiv ℝ u y (EuclideanSpace.single k 1)‖^2) ≤
          B*(‖smoothDeltaL2 Q (ρ • α)‖^2 +
            ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq (ρ • α))‖^2 +
            ‖realSmoothEmbedding Q (ρ • α)‖^2) := by
  obtain ⟨V,hV,hpV,hVa,hVb,B₀,hB₀,hlocal⟩ := exists_actual_neighborhood_energy C g q hm hq Q p
  obtain ⟨K,hK,hpK,hKV⟩ := exists_compact_between isCompact_singleton hV (singleton_subset_iff.mpr hpV)
  obtain ⟨A,hA,D,hD,hphysical⟩ := exists_cutoff_physical_energy_le C g q hm hq Q p p hK
    (hKV.trans hVa) (hKV.trans hVb)
  let U := interior K
  have hUV : U⊆V := interior_subset.trans hKV
  refine ⟨U,isOpen_interior,hpK (mem_singleton p),hUV.trans hVa,hUV.trans hVb,
    B₀*(A+D),mul_nonneg hB₀ (add_nonneg hA hD),?_⟩
  intro ρ hρU α
  let P := ‖smoothDeltaL2 Q (ρ • α)‖^2 +
    ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq (ρ • α))‖^2
  let N := ‖realSmoothEmbedding Q (ρ • α)‖^2
  have hP : 0≤P := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hN : 0≤N := sq_nonneg _
  have hs := hphysical ρ (hρU.trans interior_subset) α
  have hout := hs.1.trans (mul_le_mul_of_nonneg_left
    (coulomb_energy_le_physical_norms C g q hm hq Q (ρ • α)) hA)
  have h := (hlocal ρ (hρU.trans hUV) α).trans
    (mul_le_mul_of_nonneg_left (add_le_add hout hs.2) hB₀)
  have hab : A*P+D*N ≤ (A+D)*(P+N) := by
    nlinarith only [mul_nonneg hA hN,mul_nonneg hD hP]
  exact h.trans ((mul_le_mul_of_nonneg_left hab hB₀).trans_eq (mul_assoc _ _ _).symm)

end IndexTheory.Index.ActualCoulombPhysicalNeighborhood4
#print axioms IndexTheory.Index.ActualCoulombPhysicalNeighborhood4.exists_actual_physical_neighborhood_energy
#lint- only unusedArguments simpNF synTaut
