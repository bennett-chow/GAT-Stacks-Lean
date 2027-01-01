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
namespace IndexTheory.Index.ActualExteriorImaginaryL24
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

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
/-- Genuine physical full exterior is imaginary in the actual bundle,
with the existing moving-frame construction and physical i exactly once. -/
theorem conjugateSection_fullExterior
    (α : SmoothRealOneForm (I := I) (M := M)) :
    conjugateSection C (fullExterior C g q hm hq α) = -fullExterior C g q hm hq α := by
  ext x
  exact SmoothDPlus4.imaginaryExterior_coordinates_imaginary C g q α x

/-- The ORIGINAL completed exterior has the actual imaginary real structure.
This follows from genuine smooth geometry and original H1 density, not from an
assumed range premise or a replacement of the physical C6 completion. -/
theorem conjugateL2_fullExterior1
    (u : realH1Subspace Q σ a b ha hb) :
    conjugateL2 C (riemannianVolumeMeasure I M g)
      (fullExterior1 C g q hm hq Q σ a b ha hb u) =
      -fullExterior1 C g q hm hq Q σ a b ha hb u := by
  have he := (denseRange_realSmoothH1 Q σ a b ha hb).equalizer
    ((conjugateL2 C (riemannianVolumeMeasure I M g)).continuous.comp
      (fullExterior1 C g q hm hq Q σ a b ha hb).continuous)
    (fullExterior1 C g q hm hq Q σ a b ha hb).continuous.neg
    (funext fun α => by
      simp only [Function.comp_apply,fullExterior1_smooth,conjugateL2_smooth,
        conjugateSection_fullExterior,map_neg,Pi.neg_apply])
  exact congrFun he u
end IndexTheory.Index.ActualExteriorImaginaryL24
#print axioms IndexTheory.Index.ActualExteriorImaginaryL24.conjugateL2_fullExterior1
#lint- only unusedArguments simpNF synTaut
