import IndexTheory.Index.DPlusOnOriginalH1
import IndexTheory.Index.RealCovectorH1Rellich
import IndexTheory.Index.CoulombMaxPeetre
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombH1Kernel4
open Lean Meta Elab Term in
elab "originalMaxPeetre% " ht:term : term => do
  let h ← elabTerm ht none
  let raw ← whnf h
  unless raw.isAppOfArity ``DenseFirstOrderBound.from_smooth_agreements 30 do
    throwError "Expected the proved original H1 density extension"
  let a := raw.getAppArgs
  return mkAppN (mkConst ``CoulombMaxPeetre.from_three_norms
    [← getDecLevel a[1]!,← getDecLevel a[3]!,← getDecLevel a[4]!,← getDecLevel a[5]!])
    #[a[1]!,a[3]!,a[4]!,a[5]!,a[7]!,a[8]!,a[9]!,a[10]!,a[14]!,a[15]!,a[16]!,h]

open Lean Meta Elab Term in
elab "originalCompactConsequences% " ht:term
    " maps " dt:term ", " jt:term " compact " hct:term
    " inner " iet:term " complete " cet:term
    " spaces " nzt:term ", " nwt:term ", " nvt:term : term => do
  let h ← elabTerm ht none
  let D ← elabTerm dt none
  let J ← elabTerm jt none
  let hc ← elabTerm hct none
  let ie ← elabTerm iet none
  let ce ← elabTerm cet none
  let nz ← elabTerm nzt none
  let nw ← elabTerm nwt none
  let nv ← elabTerm nvt none
  let raw ← whnf h
  unless raw.isAppOfArity ``CoulombMaxPeetre.from_three_norms 12 do
    throwError "Expected the proved actual original max-product estimate"
  let a := raw.getAppArgs
  return mkAppN (mkConst ``CoulombMaxPeetre.consequences
    [← getDecLevel a[0]!,← getDecLevel a[1]!,← getDecLevel a[2]!,← getDecLevel a[3]!])
    #[a[0]!,a[1]!,a[2]!,a[3]!,a[4]!,ie,ce,a[5]!,nz,a[6]!,nw,a[7]!,nv,D,J,hc,h]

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
/-- The genuine first-order Coulomb operator on the original real H1
carrier, with the unchanged max norm on its scalar/physical-two-form product. -/
def coulomb1 : realH1Subspace Q σ a b ha hb →L[ℝ]
    (Lp ℝ 2 (riemannianVolumeMeasure I M g) ×
      L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  (delta1 Q σ a b ha hb).prod (dPlus1 C g q hm hq Q σ a b ha hb)

/-- The original max product norm gives a genuine completed first-order
estimate with the original compact L2 remainder. -/
abbrev exists_original_Coulomb_H1_estimate :=
  originalMaxPeetre% (exists_actual_H1_lower_bound C g q hm hq Q σ a b ha hb)

/-- All compact-error consequences are instantiated once using the exact
actual norm dictionaries, genuine operator and proved original Rellich map. -/
abbrev actual_Coulomb_H1_consequences :=
  originalCompactConsequences%
    (exists_original_Coulomb_H1_estimate C g q hm hq Q σ a b ha hb)
    maps (coulomb1 C g q hm hq Q σ a b ha hb),
      (MetricCotangentH1Real.realInclusion Q σ a b ha hb)
    compact (RealCovectorH1Rellich.isCompactOperator_realInclusion Q σ a b ha hb)
    inner (MetricCotangentH1Real.realH1InnerProductSpace Q σ a b ha hb)
    complete (inferInstance : CompleteSpace (realH1Subspace Q σ a b ha hb))
    spaces
      (inferInstance : NormedSpace ℝ (Lp ℝ 2 (riemannianVolumeMeasure I M g))),
      (inferInstance : NormedSpace ℝ (L2Space (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g))),
      (inferInstance : NormedSpace ℝ (realSubspace Q))

/-- The genuine original completed Coulomb kernel is finite dimensional,
from the proved actual first-order estimate and original Rellich inclusion. -/
abbrev finiteDimensional_actual_Coulomb_kernel :=
  (actual_Coulomb_H1_consequences C g q hm hq Q σ a b ha hb).1

/-- The actual completed Coulomb operator has closed range in the unchanged
scalar/physical-two-form max-product L2 space. -/
abbrev isClosed_range_actual_Coulomb :=
  (actual_Coulomb_H1_consequences C g q hm hq Q σ a b ha hb).2.1

/-- The actual original operator is bounded below on its genuine kernel
orthogonal complement; no kernel vanishing or surjectivity is asserted. -/
abbrev antilipschitz_actual_kernel_orthogonal :=
  (actual_Coulomb_H1_consequences C g q hm hq Q σ a b ha hb).2.2

end IndexTheory.Index.ActualCoulombH1Kernel4
#print axioms IndexTheory.Index.ActualCoulombH1Kernel4.finiteDimensional_actual_Coulomb_kernel
#lint- only unusedArguments simpNF synTaut
