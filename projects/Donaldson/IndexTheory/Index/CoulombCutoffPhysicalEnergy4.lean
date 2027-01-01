import IndexTheory.Index.SupportedChartIndicator4
import IndexTheory.Index.CovectorCoordinateNorm4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombCutoffPhysicalEnergy4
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
/-- The actual compact-buffer density comparison controls both original
physical output energy and covector input energy, uniformly before all cutoffs
and smooth covectors supported in that buffer. -/
theorem exists_cutoff_physical_energy_le (a b : M) {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source)
    (hKb : K ⊆ C.baseSet (C.indexAt b)) :
    ∃ A : ℝ, 0≤A ∧ ∃ D : ℝ, 0≤D ∧
      ∀ (ρ : C^∞⟮I,M;ℝ⟯) (hρK : tsupport (ρ : M → ℝ) ⊆ K)
        (α : SmoothRealOneForm (I := I) (M := M)),
      let L := (fun x => toEuclidean (extChartAt I a x)) '' tsupport (ρ : M → ℝ)
      ((∫ y, (L.indicator (fun z => ‖coulombValue C g q hm hq Q (ρ • α)
          (chartInverse (I := I) a z)‖) y)^2) ≤
        A*(∫ x, ‖coulombValue C g q hm hq Q (ρ • α) x‖^2 ∂riemannianVolumeMeasure I M g)) ∧
      ((∫ y, ‖chartZeroVector (spinMetricCover C q hq) a b ρ (hρK.trans hKb) α y‖^2) ≤
        D*‖realSmoothEmbedding Q (ρ • α)‖^2) := by
  obtain ⟨A,hA,hout⟩ := exists_pushed_energy_le (F := ℝ × C6) I g a hK hKa
  obtain ⟨D,hD,hin⟩ := exists_pushed_energy_le (F := R4) I g a hK hKa
  refine ⟨A,hA,D,hD,?_⟩
  intro ρ hρK α
  constructor
  · have h := hout (fixedValue C g q hm hq Q (C.indexAt b) (ρ • α))
      (fixed_cutoff_contMDiff C g q hm hq Q (C.indexAt b) ρ (hρK.trans hKb) α)
      ((fixed_cutoff_tsupport C g q hm hq Q (C.indexAt b) ρ α).trans hρK)
    simp_rw [norm_pushed_eq_image_indicator I a (hρK.trans hKa) _
      (fixed_cutoff_tsupport C g q hm hq Q (C.indexAt b) ρ α),
      fixed_cutoff_norm C g q hm hq Q (C.indexAt b) ρ (hρK.trans hKb) α] at h
    exact h
  · have h := hin (coefficientVector (spinMetricCover C q hq) b ρ (hρK.trans hKb) α)
      (coefficientVector_contMDiff (spinMetricCover C q hq) b ρ (hρK.trans hKb) α)
      ((coefficientVector_tsupport (spinMetricCover C q hq) b ρ (hρK.trans hKb) α).trans hρK)
    simp_rw [coefficientVector_norm_sq] at h
    rw [←realSmoothEmbedding_norm_sq Q (ρ • α)] at h
    exact h

end IndexTheory.Index.CoulombCutoffPhysicalEnergy4
#print axioms IndexTheory.Index.CoulombCutoffPhysicalEnergy4.exists_cutoff_physical_energy_le
#lint- only unusedArguments simpNF synTaut
