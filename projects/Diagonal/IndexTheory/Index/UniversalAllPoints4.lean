import IndexTheory.Index.UniversalDiracSplitting4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 30000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.UniversalAllPoints4
open scoped ContDiff
private theorem recenter_identity
    {K E F B : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [AddCommGroup E]
    [TopologicalSpace B] [AddCommMonoid B] [Module ℝ B]
    (A : B × E → F) (r : K →L[ℝ] B) (β : B) (u : E) (x z : K × E) :
    A ((β+r x.1)+r (z-x).1,(u+x.2)+(z-x).2) = A (β+r z.1,u+z.2) := by
  congr 1
  apply Prod.ext
  · change (β+r x.1)+r (z.1-x.1) = β+r z.1
    rw [add_assoc,← map_add,add_sub_cancel]
  · change (u+x.2)+(z.2-x.2) = u+z.2
    rw [add_assoc,add_sub_cancel]

private theorem recenter_split
    {K E F B : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [AddCommMonoid B] [Module ℝ B]
    (A : B × E → F) (r : K →L[ℝ] B) (β : B) (u : E) (x : K × E)
    {P Q R : (K × E →L[ℝ] F) → Prop}
    (h : ContDiff ℝ ∞ (fun z : K × E => A ((β+r x.1)+r z.1,(u+x.2)+z.2)) ∧
      ∃ U : K × E →L[ℝ] F, P U ∧ Q U ∧ R U ∧ Function.Surjective U ∧
        HasFDerivAt (fun z : K × E => A ((β+r x.1)+r z.1,(u+x.2)+z.2)) U 0 ∧
        ∃ S : F →L[ℝ] K × E, U.comp S = ContinuousLinearMap.id ℝ F) :
    ContDiff ℝ ∞ (fun z : K × E => A (β+r z.1,u+z.2)) ∧
      ∃ U : K × E →L[ℝ] F, P U ∧ Q U ∧ R U ∧ Function.Surjective U ∧
        HasFDerivAt (fun z : K × E => A (β+r z.1,u+z.2)) U x ∧
        ∃ S : F →L[ℝ] K × E, U.comp S = ContinuousLinearMap.id ℝ F := by
  obtain ⟨hc,U,hp,hq,hr,hs,hd,S,hS⟩ := h
  have he : (fun z : K × E => A ((β+r x.1)+r (z-x).1,(u+x.2)+(z-x).2)) =
      (fun z : K × E => A (β+r z.1,u+z.2)) := funext (recenter_identity A r β u x)
  refine ⟨?_,U,hp,hq,hr,hs,?_,S,hS⟩
  · exact he ▸ hc.comp (contDiff_id.sub contDiff_const)
  · have hd' : HasFDerivAt (fun z : K × E => A ((β+r x.1)+r z.1,(u+x.2)+z.2)) U (x-x) := by
      simpa only [sub_self] using hd
    have hh := hd'.comp (f := fun z : K × E => z-x) x (hasFDerivAt_sub_const x)
    rw [ContinuousLinearMap.comp_id] at hh
    exact he ▸ hh

private theorem fderiv_split {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) {P Q R : (E →L[ℝ] F) → Prop}
    (h : ContDiff ℝ ∞ f ∧ ∃ U : E →L[ℝ] F,
      P U ∧ Q U ∧ R U ∧ Function.Surjective U ∧ HasFDerivAt f U x ∧
      ∃ S : F →L[ℝ] E, U.comp S = ContinuousLinearMap.id ℝ F) :
    ∃ S : F →L[ℝ] E, (fderiv ℝ f x).comp S = ContinuousLinearMap.id ℝ F := by
  obtain ⟨_,U,_,_,_,_,hd,S,hS⟩ := h
  exact ⟨S, hd.fderiv.symm ▸ hS⟩

open Lean Meta Elab Term in
elab "storedAllFDerivSplit% " ht:term : term => do
  let h ← elabTerm ht none
  forallTelescopeReducing (← inferType h) fun xs conclusion => do
    unless xs.size == 3 && conclusion.isAppOfArity ``And 2 do
      throwError "Expected all actual nonzero zero-level points"
    let cd := conclusion.getAppArgs[0]!
    unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected SAME fixed smooth map"
    let ca := cd.getAppArgs
    let ex ← whnf conclusion.getAppArgs[1]!
    withLocalDeclD `U ex.getAppArgs[0]! fun v => do
      let b ← whnf (mkApp ex.getAppArgs[1]! v)
      let P ← mkLambdaFVars #[v] b.getAppArgs[0]!
      let b ← whnf b.getAppArgs[1]!
      let Q ← mkLambdaFVars #[v] b.getAppArgs[0]!
      let b ← whnf b.getAppArgs[1]!
      let R ← mkLambdaFVars #[v] b.getAppArgs[0]!
      let ue ← getDecLevel ca[2]!
      let uf ← getDecLevel ca[5]!
      let proof := mkAppN (mkConst ``fderiv_split [ue,uf])
        #[ca[2]!,ca[5]!,ca[3]!,ca[4]!,ca[6]!,ca[7]!,ca[9]!,xs[0]!,P,Q,R,mkAppN h xs]
      mkLambdaFVars xs proof

/- Recenter the FULL actual split witness using its stored original dictionaries.
Only ordinary applications and lambdas are returned; Lean's kernel checks them. -/
open Lean Meta Elab Term in
elab "storedAllPoints% " ft:term " at " bt:term ", " ut:term " connected " ct:term : term => do
  let thm ← elabTerm ft none
  let beta ← elabTerm bt none
  let u ← elabTerm ut none
  let conn ← elabTerm ct none
  let base := mkAppN thm #[beta,u,conn]
  forallTelescopeReducing (← inferType base) fun _ result => do
    unless result.isAppOfArity ``And 2 do throwError "Expected actual full split conclusion"
    let cd := result.getAppArgs[0]!
    unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual shifted map"
    let ca := cd.getAppArgs
    let prod := ca[2]!.getAppArgs
    let ng := ca[3]!.getAppArgs
    let ns := ca[4]!.getAppArgs
    unless prod.size == 2 && ng.size == 4 && ns.size == 8 do
      throwError "Expected inherited K4-first product"
    lambdaTelescope ca[9]! fun zs body => do
      unless zs.size == 1 do throwError "Expected one product argument"
      let pair := body.getAppArgs.back!
      unless pair.isAppOfArity ``Prod.mk 4 do throwError "Expected named parameter pair"
      let first := pair.getAppArgs[2]!
      unless first.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected coefficient addition"
      let appliedR := first.getAppArgs[5]!
      let r := appliedR.getAppArgs[appliedR.getAppArgs.size-2]!
      let rt ← whnf (← inferType r)
      unless rt.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected inverse-i CLM"
      let ra := rt.getAppArgs
      withLocalDeclD `x ca[2]! fun x => do
        let bp := first.replaceFVar zs[0]! x
        let up := pair.getAppArgs[3]!.replaceFVar zs[0]! x
        let actual := mkAppN thm #[bp,up,conn]
        forallTelescopeReducing (← inferType actual) fun hyps conclusion => do
          unless hyps.size == 2 do throwError "Expected only actual nonzero and kernel conditions"
          let hrec := mkAppN actual hyps
          let ex ← whnf conclusion.getAppArgs[1]!
          unless ex.isAppOfArity ``Exists 2 do throwError "Expected recentered universal witness"
          withLocalDeclD `U ex.getAppArgs[0]! fun v => do
            let b ← whnf (mkApp ex.getAppArgs[1]! v)
            let P ← mkLambdaFVars #[v] b.getAppArgs[0]!
            let b ← whnf b.getAppArgs[1]!
            let Q ← mkLambdaFVars #[v] b.getAppArgs[0]!
            let b ← whnf b.getAppArgs[1]!
            let R ← mkLambdaFVars #[v] b.getAppArgs[0]!
            let uk ← getDecLevel prod[0]!
            let ue ← getDecLevel prod[1]!
            let uf ← getDecLevel ca[5]!
            let ub ← getDecLevel ra[8]!
            let proof := mkAppN (mkConst ``recenter_split [uk,ue,uf,ub])
              #[prod[0]!,prod[1]!,ca[5]!,ra[8]!,ng[2]!,ns[6]!,ng[3]!,ns[7]!,
                ca[6]!,ca[7]!,ra[9]!,ra[10]!,ra[12]!,body.appFn!,r,beta,u,x,P,Q,R,hrec]
            mkLambdaFVars (#[x] ++ hyps) proof

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
/-- At EVERY actual nonzero zero-level point, the SAME fixed named shifted
Dirac map has a surjective derivative with a bounded right inverse. -/
abbrev positive_split_at_all_points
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
  storedAllPoints%
    (UniversalDiracSplitting4.exists_positive_universal_split
      Q ρ a b ha hb q hm hq η c d hc hd)
    at β, u connected (inferInstance : ConnectedSpace M)
/-- Exact all-point fderiv splitting required by the actual level-set
critical-values theorem, with no supplied splitting or calculus premise. -/
abbrev positive_fderiv_split_at_all_points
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
  storedAllFDerivSplit% (positive_split_at_all_points
    Q ρ a b ha hb q hm hq η c d hc hd β u)
end IndexTheory.Index.UniversalAllPoints4
#lint- only unusedArguments simpNF synTaut
