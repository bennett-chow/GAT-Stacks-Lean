import DifferentialGeometry.Tensor.Exterior.ZeroForm
import IndexTheory.Index.ActualCoulombH1WeakClosure4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualExactGradientExterior4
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

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
/-- The genuine smooth scalar gradient is exactly the pinned degree-zero
exterior derivative as a tangent one-form. This uses the actual mvfderiv,
not an asserted weak representative or a coordinate-only substitute. -/
theorem ofCotangent_gradient_eq_exterior (f : C^∞⟮I,M;ℝ⟯) :
    DifferentialForm.ofCotangent (fun x => cutoffDifferential f.contMDiff x)
      (cutoffDifferential f.contMDiff).contMDiff =
    DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction f f.contMDiff) := by
  ext x v
  have hv : v=(fun _ : Fin 1 => v 0) := funext (fun i => congrArg v (Subsingleton.elim i 0))
  rw [hv]
  exact (DifferentialForm.exteriorDerivative_ofFunction_apply f f.contMDiff x (v 0)).symm

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
/-- Genuine scalar gradients are closed for the pinned actual exterior
operator. The manifold exterior square-zero theorem supplies the proof. -/
theorem realExterior_gradient_zero (f : C^∞⟮I,M;ℝ⟯) :
    SmoothDPlus4.realExterior (cutoffDifferential f.contMDiff)=0 := by
  change DifferentialForm.exteriorDerivative
    (DifferentialForm.ofCotangent (fun x => cutoffDifferential f.contMDiff x)
      (cutoffDifferential f.contMDiff).contMDiff)=0
  rw [ofCotangent_gradient_eq_exterior]
  exact DifferentialForm.exteriorDerivative_sq _

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
/-- Physical multiplication by i occurs exactly once and preserves d²=0. -/
theorem imaginaryExterior_gradient_zero (f : C^∞⟮I,M;ℝ⟯) :
    SmoothDPlus4.imaginaryExterior (cutoffDifferential f.contMDiff)=0 := by
  ext x v
  rw [SmoothDPlus4.imaginaryExterior_apply,realExterior_gradient_zero]
  change Complex.I * (0 : ℂ)=0
  exact mul_zero _

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
/-- The original full physical six-component exterior section vanishes on
actual scalar gradients; no self-dual projection is used for this conclusion. -/
theorem fullExterior_gradient_zero (f : C^∞⟮I,M;ℝ⟯) :
    fullExterior C g q hm hq (cutoffDifferential f.contMDiff)=0 := by
  ext x
  change fiberEquiv C g q x (SmoothDPlus4.imaginaryExterior (cutoffDifferential f.contMDiff) x)=0
  have hz := congrArg (fun α : SmoothComplexTwoForm (I := I) (M := M) => α x)
    (imaginaryExterior_gradient_zero f)
  exact (congrArg (fiberEquiv C g q x) hz).trans (map_zero _)

/-- The SAME original H1 embedding of an actual smooth gradient lies in the
kernel of the genuine completed full exterior operator. -/
theorem fullExterior1_gradient_zero (f : C^∞⟮I,M;ℝ⟯) :
    fullExterior1 C g q hm hq Q σ a b ha hb
      (realSmoothH1 Q σ a b ha hb (cutoffDifferential f.contMDiff))=0 := by
  have hs := fullExterior1_smooth C g q hm hq Q σ a b ha hb (cutoffDifferential f.contMDiff)
  have hz := congrArg (smoothEmbedding I (riemannianVolumeMeasure I M g))
    (fullExterior_gradient_zero C g q hm hq f)
  exact hs.trans (hz.trans (map_zero _))
end IndexTheory.Index.ActualExactGradientExterior4
#print axioms IndexTheory.Index.ActualExactGradientExterior4.fullExterior1_gradient_zero
#lint- only unusedArguments simpNF synTaut
