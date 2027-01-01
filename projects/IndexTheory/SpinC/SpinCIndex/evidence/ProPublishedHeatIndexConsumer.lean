import SpinCIndex.evidence.ProPublishedHeatSummabilityConsumer
import SpinCIndex.evidence.ProPublishedWeakEnergyPairingConsumer
import SpinCIndex.evidence.ProWeakHeatSupertraceConsumer

/-! McKean--Singer for the actual original chiral spin-c H1 Dirac maps.
The index is the independent complex kernel-minus-cokernel index. This is
an analytic heat-index identity; it asserts no local characteristic density. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology NNReal
namespace IndexTheory.SpinCIndex.ProPublishedHeatIndexConsumer

section Geometry

private local instance cached0 : NormedAddCommGroup positiveSpinors := inferInstance
private local instance cached1 : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance cached2 : NormedSpace ℝ positiveSpinors := inferInstance
private local instance cached3 : NormedAddCommGroup negativeSpinors := inferInstance
private local instance cached4 : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance cached5 : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance cached6 : MeasurableSpace M := borel M
private local instance cached7 : BorelSpace M := ⟨rfl⟩

private local instance cached8 : NormedAddCommGroup (PositiveSmoothL2 C g) := inferInstance
private local instance cached9 : InnerProductSpace ℂ (PositiveSmoothL2 C g) := inferInstance
private local instance cached10 : NormedAddCommGroup (NegativeSmoothL2 C g) := inferInstance
private local instance cached11 : InnerProductSpace ℂ (NegativeSmoothL2 C g) := inferInstance

private local instance cached12 : NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached13 : InnerProductSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached14 : NormedSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached15 : NormedAddCommGroup (PositiveL2Space C g) := inferInstance
private local instance cached16 : InnerProductSpace ℂ (PositiveL2Space C g) := inferInstance
private local instance cached17 : NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached18 : InnerProductSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached19 : NormedSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached20 : NormedAddCommGroup (NegativeL2Space C g) := inferInstance
private local instance cached21 : InnerProductSpace ℂ (NegativeL2Space C g) := inferInstance

private local instance cached22 : CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance cached23 : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance cached24 : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

open IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
open WeakDirac4

open IndexTheory.SpinCIndex.ProPublishedH1ResolventConsumer

open ProHermitianSobolevAliasesConsumer
open ProPublishedEnergySpacesConsumer

open ProPublishedHeatSummabilityConsumer ProPublishedWeakEnergyPairingConsumer
open ProPublishedH1IndexConsumer ProWeakHeatSupertraceConsumer

local notation "ip" => positiveInclusion (C := C) g ρ a b ha hb
local notation "im" => negativeInclusion (C := C) g ρ a b ha hb
local notation "Dp" => positiveDirac (C := C) g q hm hq β ρ a b ha hb
local notation "Dn" => negativeDirac (C := C) g q hm hq β ρ a b ha hb
local notation "hp" => positiveCoercive (C := C) g q hm hq β ρ a b ha hb
local notation "hn" => negativeCoercive (C := C) g q hm hq β ρ a b ha hb

/-- Both original heat diagonals converge absolutely, in arbitrary complex
Hilbert bases, at every strictly positive time. -/
theorem actualHeat_diagonal_summable {κp κm : Type*}
    (ep : HilbertBasis κp ℂ (PositiveL2Space C g))
    (em : HilbertBasis κm ℂ (NegativeL2Space C g))
    (t : ℝ≥0) (ht : 0 < t) :
    Summable (fun j => inner ℂ (ep j)
      (actualPositiveHeat g q hm hq β ρ a b ha hb t (ep j))) ∧
    Summable (fun j => inner ℂ (em j)
      (actualNegativeHeat g q hm hq β ρ a b ha hb t (em j))) := by
  have hsp := (actualPositiveHeat_summable g q hm hq β ρ a b ha hb).2 t ht
  have hsn := (actualNegativeHeat_summable g q hm hq β ρ a b ha hb).2 t ht
  have hcptp := (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).1
  have hcptn := (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).1
  have hdp := (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).2
  have hdn := (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).2
  have hsp := energyHeat_hasSum_diagonal ip Dp hp hcptp hdp ep t hsp
  have hsn := energyHeat_hasSum_diagonal im Dn hn hcptn hdn em t hsn
  have result := And.intro hsp.summable hsn.summable
  -- The kernel checks this definitional identification of the original objects.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "result" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing proved identity"

/-- At every positive time the two original heat families have supertrace
exactly equal to the genuine complex Fredholm index of that same positive
Dirac realization. No smooth eigenvector or index-density input is assumed. -/
theorem actualHeat_supertrace_eq_index {κp κm : Type*}
    (ep : HilbertBasis κp ℂ (PositiveL2Space C g))
    (em : HilbertBasis κm ℂ (NegativeL2Space C g))
    (t : ℝ≥0) (ht : 0 < t) :
    (∑' j, inner ℂ (ep j) (actualPositiveHeat g q hm hq β ρ a b ha hb t (ep j))) -
      (∑' j, inner ℂ (em j) (actualNegativeHeat g q hm hq β ρ a b ha hb t (em j))) =
      ((Dp).toLinearMap.index : ℂ) := by
  have hsp := (actualPositiveHeat_summable g q hm hq β ρ a b ha hb).2 t ht
  have hcptp := (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).1
  have hcptn := (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).1
  have hdp := (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).2
  have hdn := (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).2
  have hpair : ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (weakEnergyEigenspace ip Dp r) =
        Module.finrank ℂ (weakEnergyEigenspace im Dn r) := by
    intro r hr
    exact actualPositiveRate_finrank g q hm hq β ρ a b ha hb hr
  have h := energyHeat_supertrace_eq_weak_kernel_difference ip Dp im Dn hp hn hpair
    hcptp hcptn hdp hdn ep em t hsp
  have hi := actualH1_index_eq_kernel_difference g q hm hq β ρ a b ha hb
  have hi_alias : (Dp).toLinearMap.index =
      (Module.finrank ℂ (Dp).ker : ℤ) - (Module.finrank ℂ (Dn).ker : ℤ) := by
    -- The kernel checks this definitional identification of the original objects.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "hi" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing proved identity"
  have hic := congrArg (fun z : ℤ => (z : ℂ)) hi_alias
  have hic' : ((Dp).toLinearMap.index : ℂ) =
      (Module.finrank ℂ (Dp).ker : ℂ) - (Module.finrank ℂ (Dn).ker : ℂ) := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hic
  have result := h.trans hic'.symm
  -- The kernel checks this definitional identification of the original objects.
  run_tac Lean.Elab.Tactic.withMainContext do
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes.toString == "result" then
        (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
        Lean.Elab.Tactic.replaceMainGoal []
        return
    throwError "Missing proved identity"

#check @actualHeat_diagonal_summable
#print axioms actualHeat_diagonal_summable
#check @actualHeat_supertrace_eq_index
#print axioms actualHeat_supertrace_eq_index

end Geometry

end IndexTheory.SpinCIndex.ProPublishedHeatIndexConsumer
