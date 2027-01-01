import IndexTheory.Index.UniversalFirstRegularValues4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalPositiveIndex4
open Set Topology
open LevelSetFredholmCriticalValues
open scoped ContDiff

private theorem nonzero_kernel_of_positive_index {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : E →L[ℂ] F) (hk : 0 < D.toLinearMap.index) :
    ∃ v : E, v ≠ 0 ∧ D v = 0 := by
  by_contra hn
  have hz (v : E) (hv : D v = 0) : v = 0 := by
    by_contra hne
    exact hn ⟨v,hne,hv⟩
  have hi : Function.Injective D := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,hvw,sub_self]
  have he := LinearMap.index_of_injective (f := D.toLinearMap) hi
  rw [he] at hk
  have hnn : (0 : ℤ) ≤ (Module.finrank ℂ (F ⧸ D.range) : ℤ) := Int.natCast_nonneg _
  omega

private theorem positive_selection {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : P → E →L[ℂ] F) (f : P × E → F) (u : E)
    (hf : f = fun x => D x.1 (u+x.2)) (k : ℤ)
    (hi : ∀ p, (D p).IsFredholm ∧ (D p).toLinearMap.index = k)
    (hreg : ∀ W : Set P, IsOpen W → W.Nonempty → ∃ p ∈ W,
      ∀ x : P × E, u+x.2 ≠ 0 → f x = 0 → x.1 = p →
        Function.Surjective (restrictedDerivative f Prod.fst x))
    (hd : ∀ x : P × E, u+x.2 ≠ 0 → f x = 0 →
      Function.Surjective (restrictedDerivative f Prod.fst x) → Function.Surjective (D x.1)) :
    0 < k → ∀ W : Set P, IsOpen W → W.Nonempty → ∃ p ∈ W,
      (D p).IsFredholm ∧ Function.Surjective (D p) ∧
      (Module.finrank ℂ (D p).ker : ℤ) = k ∧ ∃ v : E, v ≠ 0 ∧ D p v = 0 := by
  intro hk W hW hne
  obtain ⟨p,hp,hr⟩ := hreg W hW hne
  have hpos : 0 < (D p).toLinearMap.index := by rw [(hi p).2]; exact hk
  obtain ⟨v,hv,hker⟩ := nonzero_kernel_of_positive_index (D p) hpos
  have huv : u+(v-u) = v := (add_comm u (v-u)).trans (sub_add_cancel v u)
  have hv' : u+(v-u) ≠ 0 := by rw [huv]; exact hv
  have hker' : f (p,v-u) = 0 := by
    rw [hf]
    change D p (u+(v-u)) = 0
    rw [huv]
    exact hker
  have hs : Function.Surjective (D p) := hd (p,v-u) hv' hker' (hr (p,v-u) hv' hker' rfl)
  have hdim : (Module.finrank ℂ (D p).ker : ℤ) = k :=
    (LinearMap.index_of_surjective hs).symm.trans (hi p).2
  exact ⟨p,hp,(hi p).1,hs,hdim,v,hv,hker⟩

/- The actual named family and its reference index are extracted from their
existing kernel-checked producers; no new operator or index is chosen. -/
open Lean Meta Elab Term in
elab "storedPositiveIndex% " rt:term " projection " pt:term " smooth " ct:term
    " spinor " ut:term " complex " ent:term ", " fnt:term " index " it:term : term => do
  let hr ← elabTerm rt none
  let hp ← elabTerm pt none
  let hc ← elabTerm ct none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let hi ← elabTerm it none
  let cd ← instantiateMVars (← inferType hc)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual fixed shifted map"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
  let f := ca[9]!
  let mut reg := hr
  let mut rty ← whnf (← inferType hr)
  for _ in [:3] do
    unless rty.isAppOfArity ``And 2 do throwError "Expected actual regular-value package"
    reg := mkAppN (mkConst ``And.right) #[rty.getAppArgs[0]!,rty.getAppArgs[1]!,reg]
    rty ← whnf rty.getAppArgs[1]!
  let hd ← forallTelescopeReducing (← inferType hp) fun xs conclusion => do
    unless xs.size == 3 && conclusion.isAppOfArity ``And 2 do
      throwError "Expected actual all-point restricted projection"
    let tail := conclusion.getAppArgs[1]!
    let first := mkAppN (mkConst ``And.right) #[conclusion.getAppArgs[0]!,tail,mkAppN hp xs]
    unless tail.isAppOfArity ``And 2 do throwError "Expected same-operator index and implication"
    let proof := mkAppN (mkConst ``And.right) #[tail.getAppArgs[0]!,tail.getAppArgs[1]!,first]
    mkLambdaFVars xs proof
  let up ← getDecLevel prod[0]!
  let ue ← getDecLevel prod[1]!
  let uf ← getDecLevel ca[5]!
  withLocalDeclD `p prod[0]! fun p => do
    withLocalDeclD `v prod[1]! fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[prod[0]!,prod[1]!,p,v]
      let mut value := (mkApp f pair).headBeta
      while value.isApp && value.getAppFn.isLambda do value := value.headBeta
      let d := value.appFn!.getAppArgs.back!
      let reducePair := fun e =>
        match e with
        | .proj ``Prod 0 pair =>
          if pair.isAppOfArity ``Prod.mk 4 then some pair.getAppArgs[2]! else none
        | _ =>
          if e.isAppOfArity ``Prod.fst 3 && e.getAppArgs[2]!.isAppOfArity ``Prod.mk 4 then
            some e.getAppArgs[2]!.getAppArgs[2]!
          else none
      let d := ((d.replace reducePair).replace reducePair).replace reducePair
      let D ← mkLambdaFVars #[p] d
      let hidx := mkApp hi d.getAppArgs.back!
      let ity ← whnf (← inferType hidx)
      unless ity.isAppOfArity ``And 2 do throwError "Expected actual named Fredholm/index proof"
      let ip := mkAppN (mkConst ``And.left) #[ity.getAppArgs[0]!,ity.getAppArgs[1]!,hidx]
      let itail := ity.getAppArgs[1]!
      unless itail.isAppOfArity ``And 2 do throwError "Expected H1 and reference index comparisons"
      let itp := mkAppN (mkConst ``And.right) #[ity.getAppArgs[0]!,itail,hidx]
      let iref := mkAppN (mkConst ``And.right) #[itail.getAppArgs[0]!,itail.getAppArgs[1]!,itp]
      let eq := itail.getAppArgs[1]!
      unless eq.isAppOfArity ``Eq 3 do throwError "Expected same reference complex index"
      let k := eq.getAppArgs[2]!
      let both := mkAppN (mkConst ``And.intro) #[ity.getAppArgs[0]!,eq,ip,iref]
      let hfamily ← mkLambdaFVars #[p] both
      let heq ← mkEqRefl f
      return mkAppN (mkConst ``positive_selection [up,ue,uf])
        #[prod[0]!,prod[1]!,ca[5]!,ng[2]!,ns[6]!,ng[3]!,en,ca[6]!,fn,
          D,f,u,heq,k,hfamily,reg,hd]
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- Positive SAME reference complex index supplies a nonzero kernel; every
nonempty open K4 set contains a parameter with onto named Dirac and kernel dimension k. -/
abbrev positive_index_regular_kernel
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
  storedPositiveIndex%
    (UniversalFirstRegularValues4.positive_first_critical_values
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    projection (UniversalFirstParameter4.positive_first_projection_at_all_points
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    smooth ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace,
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    index (RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
      Q ρ a b ha hb q hm hq η c d hc hd)
end IndexTheory.Index.UniversalPositiveIndex4
#lint- only unusedArguments simpNF synTaut
