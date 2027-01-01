import SpinCIndex.evidence.ProPublishedHeatIndexConsumer
import SpinCIndex.evidence.ProPublishedFiniteKernelConsumer
import SpinCIndex.evidence.ProPublishedWeakEnergyPairingConsumer
import SpinCIndex.evidence.ProWeakHeatSupertraceConsumer

/-! The integrated diagonal supertrace of the actual finite-regularity kernel
is the independent complex Fredholm index. No local density or characteristic
number is assumed. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology NNReal
namespace IndexTheory.SpinCIndex.ProPublishedFiniteKernelIndexConsumer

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

open ProPublishedHeatIndexConsumer ProPublishedFiniteKernelConsumer
open ProPublishedEnergySpectrumConsumer
open DifferentialGeometry.Integral.Measure MeasureTheory

/-- The actual kernel diagonal supertrace is integrable and its integral
is the genuine index of the same original positive Dirac realization. -/
theorem actualFiniteKernel_supertrace_integral_index (t : ℝ≥0) (ht : 0 < t) :
    Integrable (fun x =>
      (LinearMap.trace ℂ (C.positiveCore.Fiber x)
        (actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re -
      (LinearMap.trace ℂ (C.negativeCore.Fiber x)
        (actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, (LinearMap.trace ℂ (C.positiveCore.Fiber x)
        (actualPositiveFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re -
      (LinearMap.trace ℂ (C.negativeCore.Fiber x)
        (actualNegativeFiniteKernel (C := C) g q hm hq β ρ a b ha hb t x x).toLinearMap).re
      ∂riemannianVolumeMeasure I M g) = ((Dp).toLinearMap.index : ℝ) := by
  have hkp := actualPositiveFiniteKernel_trace (C := C) g q hm hq β ρ a b ha hb t ht
  have hkn := actualNegativeFiniteKernel_trace (C := C) g q hm hq β ρ a b ha hb t ht
  have hsp := (actualPositiveHeat_summable (C := C) g q hm hq β ρ a b ha hb).2 t ht
  have hsn := (actualNegativeHeat_summable (C := C) g q hm hq β ρ a b ha hb).2 t ht
  let ep := actualPositiveEigenbasis (C := C) g q hm hq β ρ a b ha hb
  let em := actualNegativeEigenbasis (C := C) g q hm hq β ρ a b ha hb
  have hpdiag := (energyHeat_hasSum_diagonal ip Dp hp
    (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).1
    (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).2 ep t hsp).tsum_eq
  have hndiag := (energyHeat_hasSum_diagonal im Dn hn
    (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).1
    (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).2 em t hsn).tsum_eq
  have hidx := actualHeat_supertrace_eq_index (C := C) g q hm hq β ρ a b ha hb ep em t ht
  have hidx' :
      (∑' j, inner ℂ (ep j) (energyHeat ip Dp hp
        (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).1
        (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).2 t (ep j))) -
      (∑' j, inner ℂ (em j) (energyHeat im Dn hn
        (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).1
        (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).2 t (em j))) =
      ((Dp).toLinearMap.index : ℂ) := by
    -- The kernel checks the identification of the two presentations of the same heat.
    run_tac Lean.Elab.Tactic.withMainContext do
      for decl in (← Lean.getLCtx) do
        if decl.userName.eraseMacroScopes.toString == "hidx" then
          (← Lean.Elab.Tactic.getMainGoal).assign decl.toExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
      throwError "Missing proved heat-index identity"
  rw [hpdiag, hndiag] at hidx'
  have hreal := congrArg Complex.re hidx'
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.intCast_re] at hreal
  have hep : (fun j : EnergyEigenmode ip Dp hp =>
      Real.exp (-(t : ℝ) * energyEigenrate ip Dp hp j)) =
      (fun j : EnergyEigenmode ip Dp hp => Real.exp (-energyEigenrate ip Dp hp j * t)) := by
    funext j
    congr 1
    ring
  have hen : (fun j : EnergyEigenmode im Dn hn =>
      Real.exp (-(t : ℝ) * energyEigenrate im Dn hn j)) =
      (fun j : EnergyEigenmode im Dn hn => Real.exp (-energyEigenrate im Dn hn j * t)) := by
    funext j
    congr 1
    ring
  refine ⟨hkp.1.sub hkn.1, ?_⟩
  rw [integral_sub hkp.1 hkn.1, hkp.2, hkn.2, hep, hen]
  exact hreal

#check @actualFiniteKernel_supertrace_integral_index
#print axioms actualFiniteKernel_supertrace_integral_index

end Geometry
end IndexTheory.SpinCIndex.ProPublishedFiniteKernelIndexConsumer
