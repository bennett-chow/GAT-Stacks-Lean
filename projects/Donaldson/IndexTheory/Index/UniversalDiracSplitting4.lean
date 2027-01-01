import IndexTheory.Index.UniversalDirac4
import IndexTheory.Index.CoulombJointSurjection4
import IndexTheory.Index.StrongCoulombGlobalUnconditional4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalDiracSplitting4
open scoped ContDiff

private theorem split_from_slice {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : E →L[ℂ] F) (hD : D.IsFredholm)
    (U : P × E →L[ℝ] F) (hUD : ∀ v, U (0,v) = D v)
    (hU : Function.Surjective U) :
    ∃ S : F →L[ℝ] P × E, U.comp S = ContinuousLinearMap.id ℝ F := by
  let DR := D.restrictScalars ℝ
  let B := U.comp (ContinuousLinearMap.inl ℝ P E)
  have hswap (v : E) (p : P) : (DR.coprod B) (v,p) = U (p,v) := by
    change D v + U (p,0) = U (p,v)
    rw [← hUD v, ← map_add U]
    congr 1
    simp
  have hs : Function.Surjective (DR.coprod B) := by
    intro y
    obtain ⟨⟨p,v⟩,hy⟩ := hU y
    exact ⟨(v,p),(hswap v p).trans hy⟩
  obtain ⟨T,hT⟩ := exists_rightInverse_coprod_of_fredholm_surjective
    DR B (isFredholm_realification D hD) hs
  refine ⟨(ContinuousLinearEquiv.prodComm ℝ E P).toContinuousLinearMap.comp T, ?_⟩
  ext y
  change U ((T y).2,(T y).1) = y
  exact (hswap (T y).1 (T y).2).symm.trans
    (congrArg (fun L : F →L[ℝ] F => L y) hT)

private theorem enrich_calculus {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : E →L[ℂ] F) (hD : D.IsFredholm) (f : P × E → F)
    {B : P → F} {Q R : (P × E →L[ℝ] F) → Prop}
    (h : ContDiff ℝ ∞ f ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + B p) ∧ Q U ∧ R U ∧
      Function.Surjective U ∧ HasFDerivAt f U 0) :
    ContDiff ℝ ∞ f ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + B p) ∧ Q U ∧ R U ∧
      Function.Surjective U ∧ HasFDerivAt f U 0 ∧
      ∃ S : F →L[ℝ] P × E, U.comp S = ContinuousLinearMap.id ℝ F := by
  obtain ⟨hc,U,hf,hq,hr,hs,hd⟩ := h
  have hb : B 0 = 0 := by
    have hz := hf 0 0
    change U 0 = D 0 + B 0 at hz
    simpa only [map_zero,zero_add] using hz.symm
  refine ⟨hc,U,hf,hq,hr,hs,hd,split_from_slice D hD U ?_ hs⟩
  intro v
  exact (hf 0 v).trans (by rw [hb,add_zero])

/- Use the literal product structures and entire actual smooth-surjective
witness. The result is an ordinary application checked by the Lean kernel. -/
open Lean Meta Elab Term in
elab "storedCalculusSplit% " ht:term " complex " ent:term ", " fnt:term
    " dirac " dt:term " fredholm " ft:term : term => do
  let h ← elabTerm ht none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let d ← elabTerm dt none
  let f ← elabTerm ft none
  let ht ← whnf (← inferType h)
  unless ht.isAppOfArity ``And 2 do throwError "Expected actual smooth-surjective conjunction"
  let cd := ht.getAppArgs[0]!
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual Coulomb ContDiff"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
  unless prod.size == 2 && ng.size == 4 && ns.size == 8 do
    throwError "Expected literal inherited product structures"
  let witness ← whnf ht.getAppArgs[1]!
  unless witness.isAppOfArity ``Exists 2 do throwError "Expected universal witness"
  let ta := witness.getAppArgs
  withLocalDeclD `U ta[0]! fun u => do
    let body ← whnf (mkApp ta[1]! u)
    unless body.isAppOfArity ``And 2 do throwError "Expected formula conjunction"
    let ba := body.getAppArgs
    let rest ← whnf ba[1]!
    unless rest.isAppOfArity ``And 2 do throwError "Expected closed-range conjunction"
    let ra := rest.getAppArgs
    let tail ← whnf ra[1]!
    unless tail.isAppOfArity ``And 2 do throwError "Expected dual-criterion conjunction"
    let Q ← mkLambdaFVars #[u] ra[0]!
    let R ← mkLambdaFVars #[u] tail.getAppArgs[0]!
    forallTelescopeReducing ba[0]! fun xs eq => do
      unless xs.size == 2 && eq.isAppOfArity ``Eq 3 do throwError "Expected both-slot formula"
      let rhs := eq.getAppArgs[2]!
      unless rhs.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected Dirac plus variation"
      let variation := rhs.getAppArgs[5]!.replace fun e =>
        match e with
        | .proj ``Prod 0 pair =>
          if pair.isAppOfArity ``Prod.mk 4 then some pair.getAppArgs[2]! else none
        | _ =>
          if e.isAppOfArity ``Prod.fst 3 && e.getAppArgs[2]!.isAppOfArity ``Prod.mk 4 then
            some e.getAppArgs[2]!.getAppArgs[2]!
          else none
      let B ← mkLambdaFVars #[xs[0]!] variation
      let ue ← getDecLevel prod[1]!
      let uf ← getDecLevel ca[5]!
      let up ← getDecLevel prod[0]!
      return mkAppN (mkConst ``enrich_calculus [ue,uf,up])
        #[prod[1]!,ca[5]!,prod[0]!,ng[3]!,en,ca[6]!,fn,ng[2]!,ns[6]!,
          d,f,ca[9]!,B,Q,R,h]

open Lean Elab Term in
elab "splitApply4% " ft:term " args " aa:term ", " bt:term ", " ct:term ", " dt:term : term => do
  let f ← elabTerm ft none
  let a ← elabTerm aa none
  let b ← elabTerm bt none
  let c ← elabTerm ct none
  let d ← elabTerm dt none
  return mkAppN f #[a,b,c,d]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The SAME actual Coulomb universal map admits a bounded real-linear right
inverse at every nonzero named Dirac kernel spinor. The genuine Fredholm
slice supplies the splitting, with the original K4-first product norm. -/
abbrev exists_positive_universal_split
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
  storedCalculusSplit%
    (splitApply4%
      (CoulombJointSurjection4.positive_nonzero_kernel_calculus
        Q ρ a b ha hb q hm hq η c d hc hd β)
      args u, (inferInstance : ConnectedSpace M), hu, hker)
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace,
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    dirac (RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β)
    fredholm (RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
      Q ρ a b ha hb q hm hq η c d hc hd β).1
end IndexTheory.Index.UniversalDiracSplitting4
