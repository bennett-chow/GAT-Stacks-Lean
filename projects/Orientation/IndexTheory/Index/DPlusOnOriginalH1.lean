import IndexTheory.Index.DPlusOriginalH1Upper4
import IndexTheory.Index.ActualCoulombH1LowerBound4
import IndexTheory.Index.CompletedCoulombH1LowerBound4
import Mathlib.Analysis.Normed.Operator.Extend
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DPlusOnOriginalH1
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


open MeasureTheory CoulombOriginalChartUpper4 CoulombCutoffSupport4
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
  DPlusOriginalH1Upper4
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

/-- The actual smooth physical d-plus extends continuously to the SAME
original real H1 graph, using the newly proved defining-chart upper estimate. -/
def dPlus1 : realH1Subspace Q σ a b ha hb →L[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g) :=
  (dPlusSmoothL2 C g q hm hq).extendOfNorm (realSmoothH1 Q σ a b ha hb)

/-- The genuine smooth law is derived from the proved H1 bound, not stipulated. -/
theorem dPlus1_smooth (α : SmoothRealOneForm (I := I) (M := M)) :
    dPlus1 C g q hm hq Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α) := by
  obtain ⟨K,_,hK⟩ := exists_original_dPlus_H1_bound C g q hm hq Q σ a b ha hb
  exact LinearMap.extendOfNorm_eq (denseRange_realSmoothH1 Q σ a b ha hb) ⟨K,hK⟩ α

theorem exists_dPlus1_bound :
    ∃ K : ℝ, 0≤K ∧ ∀ α : realH1Subspace Q σ a b ha hb,
      ‖dPlus1 C g q hm hq Q σ a b ha hb α‖≤K*‖α‖ := by
  obtain ⟨K,hK,h⟩ := exists_original_dPlus_H1_bound C g q hm hq Q σ a b ha hb
  exact ⟨K,hK,fun α => LinearMap.norm_extendOfNorm_apply_le
    (denseRange_realSmoothH1 Q σ a b ha hb) K h α⟩

/-- Uniqueness follows from actual smooth density in the literal H1 carrier. -/
theorem dPlus1_unique
    (D : realH1Subspace Q σ a b ha hb →L[ℝ]
      L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g))
    (hD : ∀ α, D (realSmoothH1 Q σ a b ha hb α) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)) :
    D=dPlus1 C g q hm hq Q σ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrFun ((denseRange_realSmoothH1 Q σ a b ha hb).equalizer D.continuous
    (dPlus1 C g q hm hq Q σ a b ha hb).continuous
    (funext fun α => (hD α).trans (dPlus1_smooth C g q hm hq Q σ a b ha hb α).symm)) x

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Literal identity commuting law for the original real H1 smooth embedding. -/
theorem identity_smooth (α : SmoothRealOneForm (I := I) (M := M)) :
    (id : realH1Subspace Q σ a b ha hb → realH1Subspace Q σ a b ha hb)
      (realSmoothH1 Q σ a b ha hb α) = realSmoothH1 Q σ a b ha hb α := rfl

/-- The genuine first-order lower estimate on EVERY original real H1
coefficient, with actual continuous delta1 and physical dPlus1. The only
lower-order remainder is the original coefficient L2 inclusion. -/
abbrev exists_actual_H1_lower_bound :=
  completeOriginalFirstOrder%
    (denseRange_realSmoothH1 Q σ a b ha hb)
    continuous
      (continuous_id : Continuous (id : realH1Subspace Q σ a b ha hb → realH1Subspace Q σ a b ha hb)),
      ((delta1 Q σ a b ha hb).continuous),
      ((dPlus1 C g q hm hq Q σ a b ha hb).continuous),
      ((MetricCotangentH1Real.realInclusion Q σ a b ha hb).continuous)
    spaces
      (inferInstance : NormedAddCommGroup (realH1Subspace Q σ a b ha hb)),
      (inferInstance : NormedAddCommGroup (Lp ℝ 2 (riemannianVolumeMeasure I M g))),
      (HermitianSectionL2.l2NormedAddCommGroup (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g)),
      (inferInstance : NormedAddCommGroup (realSubspace Q))
    smooth
      (identity_smooth g Q σ a b ha hb),
      (delta1_smooth Q σ a b ha hb),
      (dPlus1_smooth C g q hm hq Q σ a b ha hb),
      (MetricCotangentH1Real.realInclusion_smooth Q σ a b ha hb)
    estimate (ActualCoulombH1LowerBound4.exists_actual_original_H1_lower_bound
      C g q hm hq Q σ a b ha hb)

end IndexTheory.Index.DPlusOnOriginalH1
#print axioms IndexTheory.Index.DPlusOnOriginalH1.exists_actual_H1_lower_bound
#lint- only unusedArguments simpNF synTaut
