import IndexTheory.Index.ActualRealH1ScalarMultiplier4
import IndexTheory.Index.HermitianSectionScalarMultiplier
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRealH1ScalarAlgebra4
open ActualRealH1CutoffBound4 ActualRealH1ScalarMultiplier4
open ActualCoulombH1WeakClosure4
open DPlusOnOriginalH1 ActualCoulombH1LowerBound4 CoulombCutoffEnergy4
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

include C q hm hq in
/-- Uniqueness of multiplication on the literal original H1 completion. -/
theorem cutoffH1_unique (ρ : C^∞⟮I,M;ℝ⟯)
    (T : realH1Subspace Q σ a b ha hb →L[ℝ] realH1Subspace Q σ a b ha hb)
    (hT : ∀ α, T (realSmoothH1 Q σ a b ha hb α) = realSmoothH1 Q σ a b ha hb (ρ • α)) :
    T = cutoffH1 g Q σ a b ha hb ρ := by
  apply ContinuousLinearMap.ext
  intro u
  exact congrFun ((denseRange_realSmoothH1 Q σ a b ha hb).equalizer T.continuous
    (cutoffH1 g Q σ a b ha hb ρ).continuous
    (funext fun α => (hT α).trans (cutoffH1_smooth C g q hm hq Q σ a b ha hb ρ α).symm)) u

include C q hm hq in
/-- Genuine products of smooth cutoffs compose on the SAME original H1 space. -/
theorem cutoffH1_mul (ρ τ : C^∞⟮I,M;ℝ⟯) :
    (cutoffH1 g Q σ a b ha hb ρ).comp (cutoffH1 g Q σ a b ha hb τ) =
      cutoffH1 g Q σ a b ha hb (ρ*τ) := by
  apply cutoffH1_unique C g q hm hq
  intro α
  simp only [ContinuousLinearMap.comp_apply,cutoffH1_smooth C g q hm hq,mul_smul]

include C q hm hq in
/-- The ORIGINAL defining finite partition reconstructs every original real H1
coefficient exactly, using the constructed multipliers and no new completion. -/
theorem sum_original_cutoffH1 (u : realH1Subspace Q σ a b ha hb) :
    (∑ j : J, cutoffH1 g Q σ a b ha hb (σ j) u) = u := by
  classical
  have he := (denseRange_realSmoothH1 Q σ a b ha hb).equalizer
    (continuous_finsetSum (Finset.univ : Finset J) (fun j _ => (cutoffH1 g Q σ a b ha hb (σ j)).continuous))
    continuous_id (funext fun α => by
      simp only [Function.comp_apply,cutoffH1_smooth C g q hm hq,id_eq]
      rw [←map_sum]
      apply congrArg (realSmoothH1 Q σ a b ha hb)
      apply ContMDiffSection.ext
      intro x
      let ev : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
        { toFun := fun β => β x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change ev (∑ j : J, σ j • α) = ev α
      rw [map_sum]
      change (∑ j : J, σ j x • α x) = α x
      have hsum : (∑ j : J, σ j x) = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using σ.sum_eq_one (Set.mem_univ x)
      rw [←Finset.sum_smul,hsum,one_smul])
  exact congrFun he u
end IndexTheory.Index.ActualRealH1ScalarAlgebra4
#print axioms IndexTheory.Index.ActualRealH1ScalarAlgebra4.sum_original_cutoffH1
#lint- only unusedArguments simpNF synTaut
