import IndexTheory.Index.UniversalDiracSplitting4
import IndexTheory.Index.CoulombBanach4
import IndexTheory.Index.FredholmRestrictedParameter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalParameter4
open Set Topology
open scoped ContDiff
section Ordinary
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- The literal first projection on the actual K-first universal kernel. -/
def projection (U : P × E →L[ℝ] F) : U.ker →L[ℝ] P :=
  (ContinuousLinearMap.fst ℝ P E).domRestrict U.ker

private theorem block_formula (D : E →L[ℝ] F) (U : P × E →L[ℝ] F)
    (h : ∀ e, U (0,e) = D e) (p : P) (e : E) :
    U (p,e) = D e + (U.comp (ContinuousLinearMap.inl ℝ P E)) p := by
  have he : (p,e) = (p,0)+(0,e) := by simp
  rw [he,map_add,h,add_comm]
  rfl

private def kernelSwap (D : E →L[ℝ] F) (U : P × E →L[ℝ] F)
    (h : ∀ e, U (0,e) = D e) :
    U.ker ≃L[ℝ] (RestrictedParameter.augmentedMap D
      (U.comp (ContinuousLinearMap.inl ℝ P E))).ker := by
  let A := RestrictedParameter.augmentedMap D (U.comp (ContinuousLinearMap.inl ℝ P E))
  let S := ContinuousLinearEquiv.prodComm ℝ P E
  let T : U.ker →L[ℝ] A.ker := (S.toContinuousLinearMap.comp U.ker.subtypeL).codRestrict A.ker (by
    intro x
    change D x.val.2 + (U.comp (ContinuousLinearMap.inl ℝ P E)) x.val.1 = 0
    exact (block_formula D U h x.val.1 x.val.2).symm.trans x.property)
  let R : A.ker →L[ℝ] U.ker := (S.symm.toContinuousLinearMap.comp A.ker.subtypeL).codRestrict U.ker (by
    intro x
    change U (x.val.2,x.val.1) = 0
    exact (block_formula D U h x.val.2 x.val.1).trans x.property)
  exact ContinuousLinearEquiv.equivOfInverse T R (fun x => Subtype.ext rfl) (fun x => Subtype.ext rfl)

private theorem projection_fredholm_index [CompleteSpace E] [CompleteSpace P]
    (D : E →L[ℝ] F) (U : P × E →L[ℝ] F)
    (h : ∀ e, U (0,e) = D e) (hD : D.IsFredholm) (hU : Function.Surjective U) :
    (projection U).IsFredholm ∧ (projection U).toLinearMap.index = D.toLinearMap.index ∧
      (Function.Surjective (projection U) → Function.Surjective D) := by
  let B := U.comp (ContinuousLinearMap.inl ℝ P E)
  have hs : Function.Surjective (RestrictedParameter.augmentedMap D B) := by
    intro y
    obtain ⟨x,hx⟩ := hU y
    exact ⟨(x.2,x.1),(block_formula D U h x.1 x.2).symm.trans hx⟩
  let S := kernelSwap D U h
  have he : projection U = (RestrictedParameter.parameterProjection D B).comp S.toContinuousLinearMap := by
    ext x
    rfl
  have hp := RestrictedParameter.isFredholm_parameterProjection D B hD hs
  refine ⟨he ▸ (ContinuousLinearMap.isFredholm_comp_equiv.mpr hp),?_,?_⟩
  · rw [he,hp.index_comp S.isFredholm]
    have hS : S.toContinuousLinearMap.toLinearMap.index = 0 :=
      LinearMap.index_of_bijective S.bijective
    rw [hS,add_zero]
    exact RestrictedParameter.parameterProjection_index D B hs
  · intro hproj
    apply RestrictedParameter.surjective_of_parameterProjection_surjective D B hs
    intro p
    obtain ⟨x,hx⟩ := hproj p
    refine ⟨S x,?_⟩
    rw [he] at hx
    exact hx
end Ordinary

private theorem enrich_projection {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hcE : CompleteSpace E) (hcP : CompleteSpace P)
    (D : E →L[ℂ] F) (hD : D.IsFredholm) (f : P × E → F)
    {B : P → F} {Q R : (P × E →L[ℝ] F) → Prop}
    (h : ContDiff ℝ ∞ f ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + B p) ∧ Q U ∧ R U ∧
      Function.Surjective U ∧ HasFDerivAt f U 0) :
    ContDiff ℝ ∞ f ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + B p) ∧ Q U ∧ R U ∧
      Function.Surjective U ∧ HasFDerivAt f U 0 ∧
      (projection U).IsFredholm ∧
      (projection U).toLinearMap.index = 2*D.toLinearMap.index ∧
      (Function.Surjective (projection U) → Function.Surjective D) := by
  let := hcE
  let := hcP
  obtain ⟨hc,U,hf,hq,hr,hs,hd⟩ := h
  have hb : B 0 = 0 := by
    have hz := hf 0 0
    change U 0 = D 0 + B 0 at hz
    simpa only [map_zero,zero_add] using hz.symm
  have hslice (v : E) : U (0,v) = D v := (hf 0 v).trans (by rw [hb,add_zero])
  have hp := projection_fredholm_index (D.restrictScalars ℝ) U hslice
    (isFredholm_realification D hD) hs
  exact ⟨hc,U,hf,hq,hr,hs,hd,hp.1,hp.2.1.trans (index_realification D),hp.2.2⟩

/- Retain the SAME actual universal derivative and original structures.
The adapter only assembles an ordinary kernel-checked application. -/
open Lean Meta Elab Term in
elab "storedProjectionIndex% " ht:term " complex " ent:term ", " fnt:term
    " dirac " dt:term " fredholm " ft:term
    " complete " cet:term ", " cpt:term : term => do
  let ce ← elabTerm cet none
  let cp ← elabTerm cpt none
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
      return mkAppN (mkConst ``enrich_projection [ue,uf,up])
        #[prod[1]!,ca[5]!,prod[0]!,ng[3]!,en,ca[6]!,fn,ng[2]!,ns[6]!,
          ce,cp,d,f,ca[9]!,B,Q,R,h]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The literal K4 projection on the SAME actual universal tangent kernel is
Fredholm of real index twice the genuine complex Dirac index. -/
abbrev positive_parameter_fredholm_index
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
  storedProjectionIndex%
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
    complete (HermitianSectionH4.h4Complete
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd),
      (CoulombBanach4.K4CompleteSpace Q ρ a b ha hb)
end IndexTheory.Index.UniversalParameter4
#lint- only unusedArguments simpNF synTaut
