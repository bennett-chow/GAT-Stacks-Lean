import IndexTheory.Index.FullExteriorH1StokesClosure4
import IndexTheory.Index.ActualCoulombH1Kernel4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombH1WeakClosure4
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

/-- Every genuine original H1 Coulomb-kernel element has zero actual
codifferential and zero actual completed full exterior image. This does not
assert that the one-form itself vanishes or identify a separate weak-jet carrier. -/
theorem actual_completed_closed_coclosed
    (u : realH1Subspace Q σ a b ha hb)
    (hu : coulomb1 C g q hm hq Q σ a b ha hb u = 0) :
    delta1 Q σ a b ha hb u = 0 ∧
      fullExterior1 C g q hm hq Q σ a b ha hb u = 0 := by
  have hδ : delta1 Q σ a b ha hb u = 0 := congrArg Prod.fst hu
  have hp : dPlus1 C g q hm hq Q σ a b ha hb u = 0 := congrArg Prod.snd hu
  exact ⟨hδ,fullExterior1_zero_of_dPlus1_zero C g q hm hq Q σ a b ha hb u hp⟩

/-- The literal genuine kernel is contained in the simultaneous kernels
of the actual codifferential and full exterior maps, on the same H1 carrier. -/
theorem actual_kernel_subset_closed_coclosed :
    LinearMap.ker (coulomb1 C g q hm hq Q σ a b ha hb).toLinearMap ≤
      LinearMap.ker (delta1 Q σ a b ha hb).toLinearMap ⊓
        LinearMap.ker (fullExterior1 C g q hm hq Q σ a b ha hb).toLinearMap := by
  intro u hu
  exact actual_completed_closed_coclosed C g q hm hq Q σ a b ha hb u (LinearMap.mem_ker.mp hu)
/-- The same genuine Coulomb-kernel element is distributionally co-closed
against every actual smooth scalar test, using the original real L2 inclusion. -/
theorem actual_kernel_weak_coclosed
    (u : realH1Subspace Q σ a b ha hb)
    (hu : coulomb1 C g q hm hq Q σ a b ha hb u = 0)
    (f : C^∞⟮I, M; ℝ⟯) :
    Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q σ a b ha hb u)
      (realSmoothEmbedding Q (cutoffDifferential f.contMDiff)) = 0 := by
  have hδ : delta1 Q σ a b ha hb u = 0 := congrArg Prod.fst hu
  rw [← delta1_weak_adjoint Q σ a b ha hb u f,hδ,inner_zero_left]

end IndexTheory.Index.ActualCoulombH1WeakClosure4
#print axioms IndexTheory.Index.ActualCoulombH1WeakClosure4.actual_kernel_subset_closed_coclosed
#lint- only unusedArguments simpNF synTaut
