import IndexTheory.Index.UniversalAllPoints4
import IndexTheory.Index.UniversalParameter4
import IndexTheory.Index.CoulombBanach4
import IndexTheory.Index.UniversalSecondCountable4
import IndexTheory.Index.LevelSetFredholmCriticalValues
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalFirstParameter4
open Set Topology
open scoped ContDiff
section Ordinary
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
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
    (UniversalParameter4.projection U).IsFredholm ∧ (UniversalParameter4.projection U).toLinearMap.index = D.toLinearMap.index ∧
      (Function.Surjective (UniversalParameter4.projection U) → Function.Surjective D) := by
  let B := U.comp (ContinuousLinearMap.inl ℝ P E)
  have hs : Function.Surjective (RestrictedParameter.augmentedMap D B) := by
    intro y
    obtain ⟨x,hx⟩ := hU y
    exact ⟨(x.2,x.1),(block_formula D U h x.1 x.2).symm.trans hx⟩
  let S := kernelSwap D U h
  have he : UniversalParameter4.projection U = (RestrictedParameter.parameterProjection D B).comp S.toContinuousLinearMap := by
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

private theorem restricted_fst_eq {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × E → F) (x : P × E) :
    LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x =
      UniversalParameter4.projection (fderiv ℝ f x) := by
  unfold LevelSetFredholmCriticalValues.restrictedDerivative UniversalParameter4.projection
  rw [show fderiv ℝ (Prod.fst : P × E → P) x = ContinuousLinearMap.fst ℝ P E from
    (ContinuousLinearMap.fst ℝ P E).fderiv]
  rfl

private theorem first_projection_at {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hcP : CompleteSpace P) (hcE : CompleteSpace E)
    (D : E →L[ℂ] F) (hD : D.IsFredholm) (f : P × E → F) (x : P × E)
    {B : P → F} {Q R : (P × E →L[ℝ] F) → Prop}
    (h : ContDiff ℝ ∞ f ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + B p) ∧ Q U ∧ R U ∧
      Function.Surjective U ∧ HasFDerivAt f U x ∧
      ∃ S : F →L[ℝ] P × E, U.comp S = ContinuousLinearMap.id ℝ F) :
    (LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x).toLinearMap.index =
        2*D.toLinearMap.index ∧
      (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x) →
        Function.Surjective D) := by
  let := hcP
  let := hcE
  obtain ⟨_,U,hf,_,_,hs,hd,_,_⟩ := h
  have hb : B 0 = 0 := by
    have hz := hf 0 0
    change U 0 = D 0 + B 0 at hz
    simpa only [map_zero,zero_add] using hz.symm
  have hslice (v : E) : U (0,v) = D v := (hf 0 v).trans (by rw [hb,add_zero])
  have hp := projection_fredholm_index (D.restrictScalars ℝ) U hslice
    (isFredholm_realification D hD) hs
  rw [restricted_fst_eq,hd.fderiv]
  exact ⟨hp.1,hp.2.1.trans (index_realification D),hp.2.2⟩

/- Extract the existing all-point formula and specialize the ordinary proof
with the SAME named D and exact original inherited structures. -/
open Lean Meta Elab Term in
elab "storedFirstProjection% " ht:term " complex " ent:term ", " fnt:term
    " fredholm " ft:term " complete " cpt:term ", " cet:term : term => do
  let h ← elabTerm ht none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let hf ← elabTerm ft none
  let cp ← elabTerm cpt none
  let ce ← elabTerm cet none
  forallTelescopeReducing (← inferType h) fun xs conclusion => do
    unless xs.size == 3 && conclusion.isAppOfArity ``And 2 do
      throwError "Expected all actual nonzero zero-level points"
    let cd := conclusion.getAppArgs[0]!
    unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected SAME fixed smooth map"
    let ca := cd.getAppArgs
    let prod := ca[2]!.getAppArgs
    let ng := ca[3]!.getAppArgs
    let ns := ca[4]!.getAppArgs
    let ex ← whnf conclusion.getAppArgs[1]!
    withLocalDeclD `U ex.getAppArgs[0]! fun v => do
      let b ← whnf (mkApp ex.getAppArgs[1]! v)
      let formula := b.getAppArgs[0]!
      let b ← whnf b.getAppArgs[1]!
      let Q ← mkLambdaFVars #[v] b.getAppArgs[0]!
      let b ← whnf b.getAppArgs[1]!
      let R ← mkLambdaFVars #[v] b.getAppArgs[0]!
      forallTelescopeReducing formula fun pv eq => do
        unless pv.size == 2 && eq.isAppOfArity ``Eq 3 do throwError "Expected actual Dirac-slice formula"
        let rhs := eq.getAppArgs[2]!
        unless rhs.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected actual Dirac plus variation"
        let reducePair := fun e =>
          match e with
          | .proj ``Prod 0 pair =>
            if pair.isAppOfArity ``Prod.mk 4 then some pair.getAppArgs[2]! else none
          | _ =>
            if e.isAppOfArity ``Prod.fst 3 && e.getAppArgs[2]!.isAppOfArity ``Prod.mk 4 then
              some e.getAppArgs[2]!.getAppArgs[2]!
            else none
        let d := rhs.getAppArgs[4]!.appFn!.getAppArgs.back!
        let d := ((d.replace reducePair).replace reducePair).replace reducePair
        let variation := rhs.getAppArgs[5]!.replace reducePair
        let B ← mkLambdaFVars #[pv[0]!] variation
        let df := mkApp hf d.getAppArgs.back!
        let dft ← whnf (← inferType df)
        unless dft.isAppOfArity ``And 2 do throwError "Expected genuine named Dirac Fredholm/index proof"
        let dproof := mkAppN (mkConst ``And.left) #[dft.getAppArgs[0]!,dft.getAppArgs[1]!,df]
        let up ← getDecLevel prod[0]!
        let ue ← getDecLevel prod[1]!
        let uf ← getDecLevel ca[5]!
        let proof := mkAppN (mkConst ``first_projection_at [up,ue,uf])
          #[prod[0]!,prod[1]!,ca[5]!,ng[2]!,ns[6]!,ng[3]!,en,ca[6]!,fn,
            cp,ce,d,dproof,ca[9]!,xs[0]!,B,Q,R,mkAppN h xs]
        mkLambdaFVars xs proof

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- At every point of the SAME fixed nonzero level, the literal restricted
first derivative is Fredholm, with twice the actual complex Dirac index. -/
abbrev positive_first_projection_at_all_points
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
  storedFirstProjection%
    (UniversalAllPoints4.positive_split_at_all_points
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace,
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    fredholm (RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
      Q ρ a b ha hb q hm hq η c d hc hd)
    complete (CoulombBanach4.K4CompleteSpace Q ρ a b ha hb),
      (HermitianSectionH4.h4Complete
        (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
end IndexTheory.Index.UniversalFirstParameter4
#lint- only unusedArguments simpNF synTaut
