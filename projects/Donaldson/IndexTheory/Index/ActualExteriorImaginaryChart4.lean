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
namespace IndexTheory.Index.ActualExteriorImaginaryChart4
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
/-- Every actual supported chart representative of the original completed
physical exterior is imaginary almost everywhere. The original chart cutoff
and actual volume comparison remain; no arbitrary complex C6 range is assumed. -/
theorem fullExterior1_chart_imaginary_ae
    (c d : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hρd : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (u : realH1Subspace Q σ a b ha hb) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      conjugation (chartL2 (F := C6) (V := (complexCore C).Fiber)
        I g c d ρ.contMDiff hρc hρd (fullExterior1 C g q hm hq Q σ a b ha hb u) y) =
      -(chartL2 (F := C6) (V := (complexCore C).Fiber)
        I g c d ρ.contMDiff hρc hρd (fullExterior1 C g q hm hq Q σ a b ha hb u) y) := by
  let z := chartL2 (F := C6) (V := (complexCore C).Fiber)
    I g c d ρ.contMDiff hρc hρd (fullExterior1 C g q hm hq Q σ a b ha hb u)
  have he := chartL2_conjugateL2 C g c d ρ hρc hρd
    (fullExterior1 C g q hm hq Q σ a b ha hb u)
  let Jc := chartL2 (F := C6) (V := (complexCore C).Fiber)
    I g c d ρ.contMDiff hρc hρd
  have hD := conjugateL2_fullExterior1 C g q hm hq Q σ a b ha hb u
  have hJ := congrArg Jc hD
  have hn := map_neg Jc (fullExterior1 C g q hm hq Q σ a b ha hb u)
  have hz : conjugation.compLpL 2 (volume : Measure EuStd) z = -z :=
    he.symm.trans (hJ.trans hn)
  have hc := conjugation.coeFn_compLpL (p := 2) (μ := (volume : Measure EuStd)) z
  rw [hz] at hc
  filter_upwards [hc,Lp.coeFn_neg z] with y hy hneg
  exact hy.symm.trans hneg
end IndexTheory.Index.ActualExteriorImaginaryChart4
#print axioms IndexTheory.Index.ActualExteriorImaginaryChart4.fullExterior1_chart_imaginary_ae
#lint- only unusedArguments simpNF synTaut
