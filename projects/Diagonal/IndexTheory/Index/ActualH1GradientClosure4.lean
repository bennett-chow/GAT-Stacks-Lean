import IndexTheory.Index.ActualCoulombH1WeakClosure4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualH1GradientClosure4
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

omit [BoundarylessManifold I M] in
/-- Concrete geometric interface: a co-closed original H1 covector vanishes
if its actual original L2 representative is approximable by genuine smooth
gradients. The gradient-closure premise remains explicit and is not proved here. -/
theorem zero_of_coclosed_of_smooth_gradient_closure
    (u : realH1Subspace Q σ a b ha hb) (hδ : delta1 Q σ a b ha hb u = 0)
    (hgrad : MetricCotangentH1Real.realInclusion Q σ a b ha hb u ∈
      closure (Set.range (fun f : C^∞⟮I, M; ℝ⟯ =>
        realSmoothEmbedding Q (cutoffDifferential f.contMDiff)))) : u = 0 := by
  have hc : IsClosed {v : realSubspace Q |
      Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q σ a b ha hb u) v = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hh : closure (Set.range (fun f : C^∞⟮I, M; ℝ⟯ =>
      realSmoothEmbedding Q (cutoffDifferential f.contMDiff))) ⊆
      {v : realSubspace Q |
        Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q σ a b ha hb u) v = 0} := by
    apply closure_minimal _ hc
    rintro v ⟨f,rfl⟩
    change Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q σ a b ha hb u)
      (realSmoothEmbedding Q (cutoffDifferential f.contMDiff)) = 0
    rw [← delta1_weak_adjoint Q σ a b ha hb u f,hδ,inner_zero_left]
  have hv : MetricCotangentH1Real.realInclusion Q σ a b ha hb u = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (hh hgrad)
  apply realInclusion_injective Q σ a b ha hb
  simpa only [map_zero] using hv

/-- The corresponding original Coulomb-kernel conclusion retains the genuine
smooth-gradient approximation premise. It asserts no unconditional kernel vanishing. -/
theorem coulomb_kernel_zero_of_smooth_gradient_closure
    (u : realH1Subspace Q σ a b ha hb)
    (hu : coulomb1 C g q hm hq Q σ a b ha hb u = 0)
    (hgrad : MetricCotangentH1Real.realInclusion Q σ a b ha hb u ∈
      closure (Set.range (fun f : C^∞⟮I, M; ℝ⟯ =>
        realSmoothEmbedding Q (cutoffDifferential f.contMDiff)))) : u = 0 :=
  zero_of_coclosed_of_smooth_gradient_closure g Q σ a b ha hb u (congrArg Prod.fst hu) hgrad
end IndexTheory.Index.ActualH1GradientClosure4
#print axioms IndexTheory.Index.ActualH1GradientClosure4.coulomb_kernel_zero_of_smooth_gradient_closure
#lint- only unusedArguments simpNF synTaut
