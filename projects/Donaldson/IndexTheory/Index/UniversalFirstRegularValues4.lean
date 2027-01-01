import IndexTheory.Index.UniversalFirstParameter4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalFirstRegularValues4
open Set Topology Filter
open scoped ContDiff
open LevelSetFredholmCriticalValues

private theorem regular_parameters {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hcP : CompleteSpace P) (hcPE : CompleteSpace (P × E))
    (hsc : SecondCountableTopology (P × E))
    (f : P × E → F) (u : E) (hf : ContDiff ℝ ∞ f)
    (hsplit : ∀ x : P × E, u+x.2 ≠ 0 → f x = 0 →
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ f x).comp S = ContinuousLinearMap.id ℝ F)
    (hfred : ∀ x : P × E, u+x.2 ≠ 0 → f x = 0 →
      (restrictedDerivative f Prod.fst x).IsFredholm) :
    IsOpen {x : P × E | u+x.2 ≠ 0} ∧
      IsMeagre (criticalValuesWithin f Prod.fst {x | u+x.2 ≠ 0} 0) ∧
      regularValuesWithin f Prod.fst {x | u+x.2 ≠ 0} 0 ∈ residual P ∧
      ∀ W : Set P, IsOpen W → W.Nonempty → ∃ p ∈ W,
        ∀ x : P × E, u+x.2 ≠ 0 → f x = 0 → x.1 = p →
          Function.Surjective (restrictedDerivative f Prod.fst x) := by
  let := hcP
  let := hcPE
  let := hsc
  have ho : IsOpen {x : P × E | u+x.2 ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add continuous_snd)
  have hg : ContDiffOn ℝ ∞ (Prod.fst : P × E → P) {x | u+x.2 ≠ 0} :=
    (ContinuousLinearMap.fst ℝ P E).contDiff.contDiffOn
  have hm := isMeagre_criticalValuesWithin ho hf.contDiffOn hg hsplit hfred
  have hr := regularValuesWithin_mem_residual ho hf.contDiffOn hg hsplit hfred
  refine ⟨ho,hm,hr,?_⟩
  intro W hW hne
  obtain ⟨p,hpW,hp⟩ := (dense_of_mem_residual hr).inter_open_nonempty W hW hne
  exact ⟨p,hpW,hp⟩

/- Supply the actual SAME fixed map, all-point split, actual original Banach
and countable structures; retain the original parameter topology. -/
open Lean Meta Elab Term in
elab "storedFirstSard% " ct:term " spinor " ut:term " split " st:term
    " fredholm " ft:term " complete " pt:term ", " et:term " countable " qt:term : term => do
  let hc ← elabTerm ct none
  let u ← elabTerm ut none
  let hs ← elabTerm st none
  let hf ← elabTerm ft none
  let cp ← elabTerm pt none
  let ce ← elabTerm et none
  let cq ← elabTerm qt none
  let cd ← instantiateMVars (← inferType hc)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected SAME fixed shifted map"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
  let hfred ← forallTelescopeReducing (← inferType hf) fun xs conclusion => do
    unless xs.size == 3 && conclusion.isAppOfArity ``And 2 do
      throwError "Expected actual all-point restricted Fredholm proof"
    let first := mkAppN (mkConst ``And.left)
      #[conclusion.getAppArgs[0]!,conclusion.getAppArgs[1]!,mkAppN hf xs]
    mkLambdaFVars xs first
  let up ← getDecLevel prod[0]!
  let ue ← getDecLevel prod[1]!
  let uf ← getDecLevel ca[5]!
  return mkAppN (mkConst ``regular_parameters [up,ue,uf])
    #[prod[0]!,prod[1]!,ca[5]!,ng[2]!,ns[6]!,ng[3]!,ns[7]!,ca[6]!,ca[7]!,
      cp,ce,cq,ca[9]!,u,hc,hs,hfred]
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- Actual first-projection critical values on the fixed nonzero Dirac level
are meagre; every nonempty open set of literal K4 contains a regular parameter. -/
abbrev positive_first_critical_values
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))

    (β : realH4Subspace Q ρ a b ha hb)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    [ConnectedSpace M] :=
  storedFirstSard%
    ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    spinor u
    split (UniversalAllPoints4.positive_fderiv_split_at_all_points
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    fredholm (UniversalFirstParameter4.positive_first_projection_at_all_points
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    complete (CoulombBanach4.K4CompleteSpace Q ρ a b ha hb),
      (CoulombBanach4.K4PositiveH4ProductCompleteSpace Q ρ a b ha hb C η c d hc hd)
    countable (UniversalSecondCountable4.K4PositiveH4_secondCountable
      Q ρ a b ha hb C η c d hc hd)
end IndexTheory.Index.UniversalFirstRegularValues4
#lint- only unusedArguments simpNF synTaut
