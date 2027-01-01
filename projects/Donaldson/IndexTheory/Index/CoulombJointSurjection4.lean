import IndexTheory.Index.CoulombJointCalculus4
import IndexTheory.Index.UniversalDirac4
import IndexTheory.Index.StrongCoulombGlobalUnconditional4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombJointSurjection4
open scoped ContDiff
private theorem derivative_from_universal
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f V : P × E → F)
    {Q R S : (P × E →L[ℝ] F) → Prop} {A : Prop}
    (h : ContDiff ℝ ∞ f ∧ ∃ T : P × E →L[ℝ] F,
      HasFDerivAt f T 0 ∧ ∀ z, T z = V z)
    (hU : ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = V (p,v)) ∧ Q U ∧ R U ∧ (A → S U)) (hA : A) :
    ContDiff ℝ ∞ f ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = V (p,v)) ∧ Q U ∧ R U ∧ S U ∧ HasFDerivAt f U 0 := by
  obtain ⟨T,hT,hTv⟩ := h.2
  obtain ⟨U,hUv,hQ,hR,hS⟩ := hU
  have hTU : T = U := by
    apply ContinuousLinearMap.ext
    intro z
    exact (hTv z).trans (hUv z.1 z.2).symm
  exact ⟨h.1,U,hUv,hQ,hR,hS hA,hTU ▸ hT⟩

open Lean Meta Elab Term in
elab "storedUniversalDerivative% " ht:term " with " ut:term " annihilator " ant:term : term => do
  let h ← elabTerm ht none
  let univ ← elabTerm ut none
  let ann ← elabTerm ant none
  let hty ← whnf (← inferType h)
  unless hty.isAppOfArity ``And 2 do throwError "Expected actual Coulomb calculus conjunction"
  let cd := hty.getAppArgs[0]!
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual real smoothness"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
  let dex ← whnf hty.getAppArgs[1]!
  unless dex.isAppOfArity ``Exists 2 do throwError "Expected actual derivative witness"
  lambdaTelescope dex.getAppArgs[1]! fun ts db => do
    unless ts.size == 1 do throwError "Expected one derivative map"
    let db ← whnf db
    forallTelescopeReducing db.getAppArgs[1]! fun zs eq => do
      unless zs.size == 1 do throwError "Expected derivative formula for all directions"
      let eq ← whnf eq
      let V ← mkLambdaFVars zs eq.getAppArgs[2]!
      let uty ← whnf (← inferType univ)
      unless uty.isAppOfArity ``Exists 2 do throwError "Expected actual universal witness"
      lambdaTelescope uty.getAppArgs[1]! fun us ub => do
        unless us.size == 1 do throwError "Expected one universal map"
        let ub ← whnf ub
        let rest ← whnf ub.getAppArgs[1]!
        let Q ← mkLambdaFVars us rest.getAppArgs[0]!
        let rest ← whnf rest.getAppArgs[1]!
        let R ← mkLambdaFVars us rest.getAppArgs[0]!
        let implication ← whnf rest.getAppArgs[1]!
        unless implication.isForall do throwError "Expected last annihilator implication"
        let A := implication.bindingDomain!
        let S ← mkLambdaFVars us implication.bindingBody!
        let up ← getDecLevel prod[0]!
        let ue ← getDecLevel prod[1]!
        let uf ← getDecLevel ca[5]!
        return mkAppN (mkConst ``derivative_from_universal [up,ue,uf])
          #[prod[0]!,prod[1]!,ca[5]!,ng[2]!,ns[6]!,ng[3]!,ns[7]!,
            ca[6]!,ca[7]!,ca[9]!,V,Q,R,S,A,h,univ,ann]

open Lean Elab Term in
elab "storedApply3% " ft:term " args " aa:term ", " bt:term ", " ct:term : term => do
  let f ← elabTerm ft none
  let a ← elabTerm aa none
  let b ← elabTerm bt none
  let c ← elabTerm ct none
  return mkAppN f #[a,b,c]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The SAME named K4 affine slice has the actual constructed universal map as
its derivative at zero; at a nonzero genuine kernel spinor this derivative is onto. -/
abbrev positive_nonzero_kernel_calculus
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
    [ConnectedSpace M] (hu : u ≠ 0)
    (hker : RoughH4CompletedOperator4.positiveH4Dirac
      Q ρ a b ha hb q hm hq η c d hc hd β u = 0) :=
  storedUniversalDerivative%
    (CoulombJointCalculus4.positive_coulomb_joint_calculus Q ρ a b ha hb q hm hq η c d hc hd β u)
    with (UniversalDirac4.exists_positive_universal Q ρ a b ha hb q hm hq η c d hc hd β u)
    annihilator (storedApply3%
      (StrongCoulombGlobalUnconditional4.positive_strong_annihilator_eq_zero
        Q ρ a b ha hb q hm hq η c d hc hd β) args u, hu, hker)
end IndexTheory.Index.CoulombJointSurjection4
#lint- only unusedArguments simpNF synTaut
