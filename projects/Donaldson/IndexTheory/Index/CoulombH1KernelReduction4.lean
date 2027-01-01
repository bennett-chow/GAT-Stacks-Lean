import IndexTheory.Index.ActualCoulombH1Kernel4
import IndexTheory.Index.KernelOrthogonalReduction
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombH1KernelReduction4
open Lean Meta Elab Term in
elab "originalKernelReduction% " which:ident " from " ht:term : term => do
  let h ← elabTerm ht none
  let raw ← whnf h
  unless raw.isAppOfArity ``CoulombMaxPeetre.consequences 17 do
    throwError "Expected the proved actual compact-error consequences"
  let a := raw.getAppArgs
  let name ← match which.getId with
    | `map => pure ``KernelOrthogonalReduction.reduced
    | `output => pure ``KernelOrthogonalReduction.reduced_output
    | `mem => pure ``KernelOrthogonalReduction.reduced_mem
    | `bound => pure ``KernelOrthogonalReduction.exists_reduced_bound
    | _ => throwError "Expected map, output, mem, or bound"
  let mut args := #[a[0]!,a[1]!,a[2]!,a[4]!,a[5]!,a[6]!,a[7]!,a[8]!,a[9]!,a[10]!,a[13]!]
  if which.getId==`bound then
    let ty ← whnf (← inferType h)
    unless ty.isAppOfArity ``And 2 && ty.getAppArgs[1]!.isAppOfArity ``And 2 do
      throwError "Expected finite kernel, closed range, and actual lower bound"
    let ha := ty.getAppArgs
    let tail := mkAppN (mkConst ``And.right) #[ha[0]!,ha[1]!,h]
    let hb := ha[1]!.getAppArgs
    let anti := mkAppN (mkConst ``And.right) #[hb[0]!,hb[1]!,tail]
    args := args.push anti
  return mkAppN (mkConst name [← getDecLevel a[0]!,← getDecLevel a[1]!,← getDecLevel a[2]!]) args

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


open DPlusOnOriginalH1

open ActualCoulombH1Kernel4
/-- Remove precisely the actual finite-dimensional Coulomb kernel using
the original real H1 inner product and unchanged carrier. -/
abbrev kernelReduced := originalKernelReduction% map from
  (actual_Coulomb_H1_consequences C g q hm hq Q σ a b ha hb)

/-- Removing the genuine kernel leaves the actual operator output unchanged. -/
abbrev coulomb_kernelReduced := originalKernelReduction% output from
  (actual_Coulomb_H1_consequences C g q hm hq Q σ a b ha hb)

/-- The reduced coefficient belongs to the actual kernel orthogonal complement. -/
abbrev kernelReduced_mem := originalKernelReduction% mem from
  (actual_Coulomb_H1_consequences C g q hm hq Q σ a b ha hb)

/-- Every original H1 coefficient has a controlled kernel-reduced part,
without a coefficient L2 remainder or a kernel-vanishing premise. -/
abbrev exists_kernelReduced_bound := originalKernelReduction% bound from
  (actual_Coulomb_H1_consequences C g q hm hq Q σ a b ha hb)

end IndexTheory.Index.CoulombH1KernelReduction4
#print axioms IndexTheory.Index.CoulombH1KernelReduction4.exists_kernelReduced_bound
#lint- only unusedArguments simpNF synTaut
