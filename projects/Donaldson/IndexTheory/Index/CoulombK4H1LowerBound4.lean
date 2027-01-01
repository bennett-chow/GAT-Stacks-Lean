import IndexTheory.Index.CompletedCoulombH1LowerBound4
import IndexTheory.Index.FirstOrderKernelBound
import IndexTheory.Index.MetricCotangentCoulombH4
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombK4H1LowerBound4

open Lean Meta Elab Term in
elab "restrictOriginalFirstOrder% " ht:term " inclusion " jt:term " kernel " hδt:term : term => do
  let h ← elabTerm ht none
  let J ← elabTerm jt none
  let hδ ← elabTerm hδt none
  let raw ← whnf h
  unless raw.isAppOfArity ``DenseFirstOrderBound.from_smooth_agreements 30 do
    throwError "Expected the proved actual full-H4 lower estimate"
  let a := raw.getAppArgs
  let jt ← instantiateMVars (← inferType J)
  unless jt.isForall do throwError "Expected original real-coordinate Coulomb inclusion"
  let P := jt.bindingDomain!
  return mkAppN (mkConst ``FirstOrderKernelBound.restrict_to_zero
    [← getDecLevel P,← getDecLevel a[1]!,← getDecLevel a[2]!,← getDecLevel a[3]!,
      ← getDecLevel a[4]!,← getDecLevel a[5]!])
    #[P,a[1]!,a[2]!,a[3]!,a[4]!,a[5]!,a[7]!,a[8]!,a[9]!,a[10]!,
      a[13]!,a[14]!,a[15]!,a[16]!,h,J,hδ]
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open MetricCotangentCodifferentialH1
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩



/-- The original K4 kernel law, expressed in the genuine real-coordinate
codifferential. No smooth Coulomb density is requested or assumed. -/
abbrev actual_K4_delta_zero (κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀) :=
  (ProCoulomb4.mem_K4_iff_real Q σ a₀ b₀ ha₀ hb₀ κ.1).mp κ.2

/-- Literal original Coulomb H4 coefficients satisfy the genuine original H1
lower estimate, with only physical completed d-plus and coefficient L2 on
the right. Both the kernel and the selected operator are the existing ones. -/
abbrev actual_K4_H1_lower_bound :=
  restrictOriginalFirstOrder%
    (CompletedCoulombH1LowerBound4.actual_completed_H1_lower_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    inclusion (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm κ.1)
    kernel (actual_K4_delta_zero (g := g) Q σ a₀ b₀ ha₀ hb₀)
end IndexTheory.Index.CoulombK4H1LowerBound4
#lint- only unusedArguments simpNF synTaut
