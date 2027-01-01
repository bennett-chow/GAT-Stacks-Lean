import IndexTheory.Index.FullExteriorOnOriginalH1
import IndexTheory.Index.PhysicalHodgeStarL2
import IndexTheory.Index.DPlusOnOriginalH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FullExteriorH1AntiSelfDual4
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

/- Exact smooth physical star law, retaining the accepted one-half projection convention. -/
omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
theorem star_fullExterior_smooth (α : SmoothRealOneForm (I := I) (M := M)) :
    starSection C (fullExterior C g q hm hq α) =
      (2 : ℝ) • dPlus C g q hm hq α - fullExterior C g q hm hq α := by
  ext x
  have h := dPlus_value C g q hm hq α x
  have he := congrArg (fun z : C6 => (2 : ℝ) • z) h
  rw [smul_smul,show (2 : ℝ)*(1/2)=1 by norm_num,one_smul] at he
  change starOperator (fiberEquiv C g q x (imaginaryExterior α x)) =
    (2 : ℝ) • (show C6 from dPlus C g q hm hq α x) -
      (show C6 from fiberEquiv C g q x (imaginaryExterior α x))
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using he.symm

/-- Genuine completed star law on the unchanged original H1 carrier. -/
theorem star_fullExterior1 (α : realH1Subspace Q σ a b ha hb) :
    starL2 C (riemannianVolumeMeasure I M g) (fullExterior1 C g q hm hq Q σ a b ha hb α) =
      (2 : ℝ) • dPlus1 C g q hm hq Q σ a b ha hb α -
        fullExterior1 C g q hm hq Q σ a b ha hb α := by
  have he := (denseRange_realSmoothH1 Q σ a b ha hb).equalizer
    ((starL2 C (riemannianVolumeMeasure I M g)).continuous.comp
      (fullExterior1 C g q hm hq Q σ a b ha hb).continuous)
    (((dPlus1 C g q hm hq Q σ a b ha hb).continuous.const_smul (2 : ℝ)).sub
      (fullExterior1 C g q hm hq Q σ a b ha hb).continuous)
    (funext fun u => by
      simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply]
      have hf := fullExterior1_smooth C g q hm hq Q σ a b ha hb u
      have hp := dPlus1_smooth C g q hm hq Q σ a b ha hb u
      have hs := starL2_smooth C (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq u)
      have hg := star_fullExterior_smooth C g q hm hq u
      let e := (smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I
        (riemannianVolumeMeasure I M g)).toLinearMap.restrictScalars ℝ
      have he : e (starSection C (fullExterior C g q hm hq u)) =
          (2 : ℝ) • e (dPlus C g q hm hq u) - e (fullExterior C g q hm hq u) := by
        rw [hg,e.map_sub,e.map_smul]
      exact ((congrArg (starL2 C (riemannianVolumeMeasure I M g)) hf).trans hs).trans
        (he.trans (congrArg₂ (fun y z => (2 : ℝ) • y - z) hp hf).symm))
  exact congrFun he α

/-- A vanishing actual positive exterior derivative makes the actual full
exterior image anti-self-dual; it does not force that image to vanish. -/
theorem fullExterior1_antiSelfDual_of_dPlus1_zero
    (α : realH1Subspace Q σ a b ha hb)
    (hα : dPlus1 C g q hm hq Q σ a b ha hb α=0) :
    starL2 C (riemannianVolumeMeasure I M g) (fullExterior1 C g q hm hq Q σ a b ha hb α) =
      -fullExterior1 C g q hm hq Q σ a b ha hb α := by
  simpa only [hα,smul_zero,zero_sub] using
    star_fullExterior1 C g q hm hq Q σ a b ha hb α
end IndexTheory.Index.FullExteriorH1AntiSelfDual4
#print axioms IndexTheory.Index.FullExteriorH1AntiSelfDual4.star_fullExterior1
#print axioms IndexTheory.Index.FullExteriorH1AntiSelfDual4.fullExterior1_antiSelfDual_of_dPlus1_zero
#lint- only unusedArguments simpNF synTaut
