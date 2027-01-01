import IndexTheory.Index.ActualH1GradientClosure4
import IndexTheory.Index.CoulombH1KernelReduction4
import IndexTheory.Index.ActualCoulombH1WeakClosure4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualH1CoerciveFromGradient4
open ActualH1GradientClosure4 CoulombH1KernelReduction4
open ActualCoulombH1WeakClosure4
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

/-- The exact geometric premise needed for removing the original H1 kernel
projection: every genuine Coulomb-kernel L2 value lies in the closure of actual
smooth scalar gradients. This is retained as a premise, never an analytic axiom. -/
theorem kernelReduced_eq_self_of_gradient_closure
    (hgrad : ∀ u : realH1Subspace Q σ a b ha hb,
      coulomb1 C g q hm hq Q σ a b ha hb u=0 →
      MetricCotangentH1Real.realInclusion Q σ a b ha hb u ∈
        closure (Set.range (fun f : C^∞⟮I,M;ℝ⟯ =>
          realSmoothEmbedding Q (cutoffDifferential f.contMDiff))))
    (u : realH1Subspace Q σ a b ha hb) :
    kernelReduced C g q hm hq Q σ a b ha hb u = u := by
  let D := coulomb1 C g q hm hq Q σ a b ha hb
  let p := D.ker.starProjection u
  have hp : D p=0 := D.ker.starProjection_apply_mem u
  have hz : p=0 := coulomb_kernel_zero_of_smooth_gradient_closure C g q hm hq Q σ a b ha hb
    p hp (hgrad p hp)
  change u-p=u
  rw [hz,sub_zero]

/-- Conditional full original H1 coercivity from the actual geometric gradient
closure producer. The actual compact-error/closed-range estimate is reused;
no coefficient L2 remainder or abstract substitute carrier is introduced. -/
theorem exists_original_H1_full_bound_of_gradient_closure
    (hgrad : ∀ u : realH1Subspace Q σ a b ha hb,
      coulomb1 C g q hm hq Q σ a b ha hb u=0 →
      MetricCotangentH1Real.realInclusion Q σ a b ha hb u ∈
        closure (Set.range (fun f : C^∞⟮I,M;ℝ⟯ =>
          realSmoothEmbedding Q (cutoffDifferential f.contMDiff)))) :
    ∃ K : ℝ, 0≤K ∧ ∀ u : realH1Subspace Q σ a b ha hb,
      ‖u‖≤K*‖coulomb1 C g q hm hq Q σ a b ha hb u‖ := by
  obtain ⟨K,hK,hbound⟩ := exists_kernelReduced_bound C g q hm hq Q σ a b ha hb
  refine ⟨K,hK,fun u => ?_⟩
  have hr := kernelReduced_eq_self_of_gradient_closure C g q hm hq Q σ a b ha hb hgrad u
  calc
    ‖u‖ = ‖kernelReduced C g q hm hq Q σ a b ha hb u‖ := congrArg norm hr.symm
    _ ≤ K*‖coulomb1 C g q hm hq Q σ a b ha hb u‖ := hbound u
end IndexTheory.Index.ActualH1CoerciveFromGradient4
#print axioms IndexTheory.Index.ActualH1CoerciveFromGradient4.exists_original_H1_full_bound_of_gradient_closure
#lint- only unusedArguments simpNF synTaut
