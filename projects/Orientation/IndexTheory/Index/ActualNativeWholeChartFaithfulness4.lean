import IndexTheory.Index.ActualPhysicalChartSupport4
import IndexTheory.Index.ActualExteriorImaginaryChart4
import IndexTheory.Index.ActualNativeImaginaryFaithfulness4
import IndexTheory.Index.ActualConjugationChart4
import IndexTheory.Index.ActualExteriorImaginaryL24
import IndexTheory.Index.PhysicalConjugationL2
import IndexTheory.Index.ActualCodifferentialTestCriterion4
import IndexTheory.Index.ActualCoulombH1KernelCharacterization4
import IndexTheory.Index.ActualCoulombH1WeakClosure4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeWholeChartFaithfulness4
open ActualPhysicalChartSupport4 ActualExteriorImaginaryChart4 ActualNativeImaginaryFaithfulness4 ActualTwoFormNativeEvaluation4
open ActualExteriorImaginaryL24 ActualConjugationChart4
open PhysicalConjugationL2
open ActualCodifferentialTestCriterion4 ActualCoulombH1KernelCharacterization4
private theorem zero_of_star_law {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : V → V) (x y : V) (hS : S 0 = 0)
    (h : S x = (2 : ℝ) • y - x) (hx : x = 0) : y = 0 := by
  rw [hx,hS,sub_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)

open ActualCoulombH1WeakClosure4 FullExteriorH1AntiSelfDual4
open FullExteriorH1StokesClosure4 ActualCoulombH1Kernel4 ActualExteriorSquarePrimitive4
open FullExteriorOnOriginalH1 PhysicalHodgeStarL2 DPlusOnOriginalH1 MetricTwoFormRange4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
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


open CovectorFirstDerivativeFrame4 MetricCovectorFiniteFrame4 ActualCoulombFrameFormula4
  CoulombCutoffCommutator4 HermitianSectionChartL2 HermitianSectionLocalL2
open Spin4.DiracChartEstimate4
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


open MeasureTheory FullExteriorChartUpper4 CoulombCutoffSupport4
open DifferentialGeometry.Integral.Measure HermitianSectionL2
open scoped ENNReal
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g


open MetricCotangentH1Real MetricCotangentL2Real MetricCotangentCodifferentialH1
  FullExteriorH1Upper4 FullExteriorFrame4
variable {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
/-- On the actual chart target, sixteen native evaluations detect the
ORIGINAL completed physical exterior chart value. Its imaginary range is
supplied by proved genuine geometry and density, never as an extra assumption. -/
theorem actual_completed_chart_zero_of_native_basis_tests
    (c d : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hρd : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (u : realH1Subspace Q σ a b ha hb)
    (htest : ∀ᵐ y ∂(volume : Measure EuStd), ∀ i k : Fin 4,
      y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c →
      nativeTwoEvaluation g (q (C.indexAt d)) c
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        ((extChartAt I c).symm (toEuclidean.symm y))
        (chartL2 (F := C6) (V := (complexCore C).Fiber)
          I g c d ρ.contMDiff hρc hρd (fullExterior1 C g q hm hq Q σ a b ha hb u) y)=0) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c →
      chartL2 (F := C6) (V := (complexCore C).Fiber)
        I g c d ρ.contMDiff hρc hρd (fullExterior1 C g q hm hq Q σ a b ha hb u) y=0 := by
  filter_upwards [fullExterior1_chart_imaginary_ae C g q hm hq Q σ a b ha hb c d ρ hρc hρd u,
    htest] with y him ht
  intro hy
  have hyt : toEuclidean.symm y ∈ (extChartAt I c).target := by
    obtain ⟨z,hz,hzy⟩ := hy
    simpa only [← hzy,ContinuousLinearEquiv.symm_apply_apply] using hz
  have hxa : (extChartAt I c).symm (toEuclidean.symm y) ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hyt
  exact native_basis_faithful_on_imaginary g (q (C.indexAt d)) c
    ((extChartAt I c).symm (toEuclidean.symm y)) hxa _ him (fun i k => ht i k hy)
theorem actual_completed_chart_Lp_zero_of_native_basis_tests
    (c d : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hρd : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (u : realH1Subspace Q σ a b ha hb)
    (htest : ∀ᵐ y ∂(volume : Measure EuStd), ∀ i k : Fin 4,
      y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c →
      nativeTwoEvaluation g (q (C.indexAt d)) c
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        ((extChartAt I c).symm (toEuclidean.symm y))
        (chartL2 (F := C6) (V := (complexCore C).Fiber)
          I g c d ρ.contMDiff hρc hρd (fullExterior1 C g q hm hq Q σ a b ha hb u) y)=0) :
    chartL2 (F := C6) (V := (complexCore C).Fiber)
      I g c d ρ.contMDiff hρc hρd (fullExterior1 C g q hm hq Q σ a b ha hb u)=0 := by
  have hin := actual_completed_chart_zero_of_native_basis_tests C g q hm hq Q σ a b ha hb
    c d ρ hρc hρd u htest
  have hout := chartL2_zero_outside_target C g c d ρ hρc hρd
    (fullExterior1 C g q hm hq Q σ a b ha hb u)
  apply Lp.ext
  have hzero : (0 : Lp C6 2 (volume : Measure EuStd)) =ᵐ[volume] (fun _ => (0 : C6)) := Lp.coeFn_zero C6 2 (volume : Measure EuStd)
  filter_upwards [hin,hout,hzero] with y hi ho hz
  rw [hz]
  by_cases hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c
  · exact hi hy
  · exact ho hy
end IndexTheory.Index.ActualNativeWholeChartFaithfulness4
#print axioms IndexTheory.Index.ActualNativeWholeChartFaithfulness4.actual_completed_chart_Lp_zero_of_native_basis_tests
#lint- only unusedArguments simpNF synTaut
