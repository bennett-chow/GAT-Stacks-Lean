import IndexTheory.Index.ActualRealH1ScalarAlgebra4
import IndexTheory.Index.HermitianSectionScalarMultiplier
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRealH1PartitionOperators4
private theorem map_partition_sum {X Y J : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [Module ℝ X] [Module ℝ Y] [Fintype J]
    (T : X →ₗ[ℝ] Y) (f : J → X) (x : X) (h : ∑ j, f j = x) :
    ∑ j, T (f j) = T x := by
  rw [←map_sum,h]

open ActualRealH1CutoffBound4 ActualRealH1ScalarMultiplier4 ActualRealH1ScalarAlgebra4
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

/-- Actual full exterior images of the original finite localizations sum to
the genuine global exterior. No individual cutoff commutator is set to zero. -/
theorem fullExterior1_original_partition_sum (u : realH1Subspace Q σ a b ha hb) :
    (∑ j : J, fullExterior1 C g q hm hq Q σ a b ha hb
      (cutoffH1 g Q σ a b ha hb (σ j) u)) = fullExterior1 C g q hm hq Q σ a b ha hb u := by
  exact map_partition_sum (fullExterior1 C g q hm hq Q σ a b ha hb).toLinearMap
    (fun j => cutoffH1 g Q σ a b ha hb (σ j) u) u
    (sum_original_cutoffH1 C g q hm hq Q σ a b ha hb u)

include C q hm hq in
/-- The actual weak codifferential also respects the SAME finite localization. -/
theorem delta1_original_partition_sum (u : realH1Subspace Q σ a b ha hb) :
    (∑ j : J, delta1 Q σ a b ha hb (cutoffH1 g Q σ a b ha hb (σ j) u)) =
      delta1 Q σ a b ha hb u := by
  exact map_partition_sum (delta1 Q σ a b ha hb).toLinearMap
    (fun j => cutoffH1 g Q σ a b ha hb (σ j) u) u
    (sum_original_cutoffH1 C g q hm hq Q σ a b ha hb u)

/-- Actual Coulomb images reconstruct globally on the original H1 carrier. -/
theorem coulomb1_original_partition_sum (u : realH1Subspace Q σ a b ha hb) :
    (∑ j : J, coulomb1 C g q hm hq Q σ a b ha hb
      (cutoffH1 g Q σ a b ha hb (σ j) u)) = coulomb1 C g q hm hq Q σ a b ha hb u := by
  exact map_partition_sum (coulomb1 C g q hm hq Q σ a b ha hb).toLinearMap
    (fun j => cutoffH1 g Q σ a b ha hb (σ j) u) u
    (sum_original_cutoffH1 C g q hm hq Q σ a b ha hb u)
end IndexTheory.Index.ActualRealH1PartitionOperators4
#print axioms IndexTheory.Index.ActualRealH1PartitionOperators4.fullExterior1_original_partition_sum
#lint- only unusedArguments simpNF synTaut
