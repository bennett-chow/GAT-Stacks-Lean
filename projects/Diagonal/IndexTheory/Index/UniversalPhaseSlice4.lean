import IndexTheory.Index.UniversalCircle4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalPhaseSlice4
open Set Topology Metric
open CirclePhaseSlice
/-- The actual nonzero kernel patch detected by a fixed complex functional. -/
def phasePatch {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] (f : P × E → F) (u : E) (ℓ : E →L[ℂ] ℂ) : Set (P × E) :=
  {x | x ∈ UniversalCircle4.nonzeroKernel f u ∧ ℓ (u+x.2)≠0}
/-- Positive-real representatives still solve the SAME shifted equation. -/
def phaseSliceSet {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] (f : P × E → F) (u : E) (ℓ : E →L[ℂ] ℂ) : Set (P × E) :=
  {x | f x=0 ∧ u+x.2 ∈ CirclePhaseSlice.sliceSet ℓ}
private theorem physical_sub {E : Type*} [AddCommGroup E] (u v : E) : u+(v-u)=v :=
  (add_comm u (v-u)).trans (sub_add_cancel v u)

private def physicalChart {P E F : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : P → E →L[ℂ] F) (u : E) (ℓ : E →L[ℂ] ℂ) :
    phasePatch (fun x => D x.1 (u+x.2)) u ℓ ≃ₜ
      {x : P × Chart ℓ // D x.1 x.2=0} where
  toFun x := ⟨(x.1.1,⟨u+x.1.2,x.2.2⟩),x.2.1.1⟩
  invFun x := ⟨(x.1.1,(x.1.2 : E)-u),⟨by
    change D x.1.1 (u+((x.1.2 : E)-u))=0
    rw [physical_sub]
    exact x.2,by
    change u+((x.1.2 : E)-u)≠0
    rw [physical_sub]
    intro he
    exact x.1.2.2 (by rw [he,map_zero])⟩,by
    change ℓ (u+((x.1.2 : E)-u))≠0
    rw [physical_sub]
    exact x.1.2.2⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext; rfl; dsimp; abel
  right_inv x := by apply Subtype.ext; apply Prod.ext; rfl; apply Subtype.ext; exact physical_sub u _
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    ((continuous_const.add continuous_subtype_val.snd).subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.fst.prodMk
    ((continuous_subtype_val.comp continuous_subtype_val.snd).sub continuous_const)).subtype_mk _

private def physicalSlice {P E F : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : P → E →L[ℂ] F) (u : E) (ℓ : E →L[ℂ] ℂ) :
    {x : P × (Circle × Slice ℓ) // D x.1 x.2.2=0} ≃ₜ
      Circle × phaseSliceSet (fun x => D x.1 (u+x.2)) u ℓ where
  toFun x := (x.1.2.1,⟨(x.1.1,(x.1.2.2 : E)-u),by
    change D x.1.1 (u+((x.1.2.2 : E)-u))=0
    rw [physical_sub]
    exact x.2,by
    change u+((x.1.2.2 : E)-u) ∈ sliceSet ℓ
    rw [physical_sub]
    exact x.1.2.2.2⟩)
  invFun x := ⟨(x.2.1.1,(x.1,⟨u+x.2.1.2,x.2.2.2⟩)),x.2.2.1⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact physical_sub u _
  right_inv x := by apply Prod.ext; rfl; apply Subtype.ext; apply Prod.ext; rfl; dsimp; abel
  continuous_toFun := continuous_subtype_val.snd.fst.prodMk
    ((continuous_subtype_val.fst.prodMk
      ((continuous_subtype_val.comp continuous_subtype_val.snd.snd).sub continuous_const)).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_snd).fst.prodMk
    (continuous_fst.prodMk
      ((continuous_const.add (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _))).subtype_mk _

private def kernelPhaseHomeo {P E F : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : P → E →L[ℂ] F) (u : E) (ℓ : E →L[ℂ] ℂ) :
    phasePatch (fun x => D x.1 (u+x.2)) u ℓ ≃ₜ
      Circle × phaseSliceSet (fun x => D x.1 (u+x.2)) u ℓ :=
  (physicalChart D u ℓ).trans
    ((invariantConnectionPhaseHomeomorph ℓ {x : P × E | D x.1 x.2=0}
      (fun p z v => by
        change D p ((z : ℂ) • v)=0 ↔ D p v=0
        rw [map_smul,smul_eq_zero]
        exact or_iff_right (Circle.coe_ne_zero z))).trans (physicalSlice D u ℓ))

private theorem phase_package {P E F : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hf : f = fun x => D x.1 (u+x.2)) :
    ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      IsOpen {x : P × E | ℓ (u+x.2)≠0} ∧
      IsOpen {x : UniversalCircle4.nonzeroKernel f u | ℓ (u+x.1.2)≠0} ∧
      x0 ∈ phasePatch f u ℓ ∧
      ∃ e : phasePatch f u ℓ ≃ₜ Circle × phaseSliceSet f u ℓ,
        (∀ x, (e x).1=phase ⟨ℓ (u+x.1.2),x.2.2⟩) ∧
        (∀ x, ((e x).2 : P × E)=
          (x.1.1,normalizeScalar ℓ (u+x.1.2)-u)) ∧
        (∀ (z : Circle) y, (e.symm (z,y) : P × E)=
          UniversalCircle4.shiftCircle u z y) ∧
        (∀ x, ((e x).2 : P × E).1=x.1.1 ∧
          ‖u+((e x).2 : P × E).2‖=‖u+x.1.2‖) ∧
        (∀ x : phasePatch f u ℓ, ∃! y : phaseSliceSet f u ℓ,
          ∃ z : Circle, UniversalCircle4.shiftCircle u z y=(x : P × E)) ∧
        (∀ (z : Circle) (x : phasePatch f u ℓ),
          ∃ y : phasePatch f u ℓ,
            (y : P × E)=UniversalCircle4.shiftCircle u z x ∧
            e y=(z*(e x).1,(e x).2)) := by
  subst f
  intro x0 hx0
  dsimp only
  let ℓ := innerSL ℂ (u+x0.2)
  let e := kernelPhaseHomeo D u ℓ
  have he (z : Circle) y : (e.symm (z,y) : P × E)=
      UniversalCircle4.shiftCircle u z y := by
    apply Prod.ext
    · rfl
    · rfl
  have hnorm (x : phasePatch (fun x => D x.1 (u+x.2)) u ℓ) :
      ‖u+((e x).2 : P × E).2‖=‖u+x.1.2‖ := by
    have hh := congrArg (fun v : Chart ℓ => ‖(v : E)‖)
      (restore_phase_normalize ℓ ⟨u+x.1.2,x.2.2⟩)
    change ‖(chartPhase ℓ ⟨u+x.1.2,x.2.2⟩ : ℂ) •
      normalizeScalar ℓ (u+x.1.2)‖=‖u+x.1.2‖ at hh
    rw [norm_smul,Circle.norm_coe,one_mul] at hh
    change ‖u+(normalizeScalar ℓ (u+x.1.2)-u)‖=‖u+x.1.2‖
    rw [physical_sub]
    exact hh
  refine ⟨isOpen_ne_fun (ℓ.continuous.comp (continuous_const.add continuous_snd)) continuous_const,
    isOpen_ne_fun (ℓ.continuous.comp (continuous_const.add continuous_subtype_val.snd)) continuous_const,
    ⟨hx0,?_⟩,e,fun _ => rfl,fun _ => rfl,he,fun x => ⟨rfl,hnorm x⟩,?_,?_⟩
  · exact inner_self_ne_zero.mpr hx0.2
  · intro x
    refine ⟨(e x).2,⟨(e x).1,?_⟩,?_⟩
    · have hh := he (e x).1 (e x).2
      rw [Prod.mk.eta,e.symm_apply_apply] at hh
      exact hh.symm
    · intro y hy
      obtain ⟨z,hz⟩ := hy
      have hh : e.symm (z,y)=x := Subtype.ext ((he z y).trans hz)
      have hj : (z,y)=e x := e.symm.injective (by rw [hh,e.symm_apply_apply])
      exact congrArg Prod.snd hj
  · intro z x
    refine ⟨e.symm (z*(e x).1,(e x).2),?_,e.apply_symm_apply _⟩
    rw [he]
    have hh := he (e x).1 (e x).2
    rw [Prod.mk.eta,e.symm_apply_apply] at hh
    rw [hh]
    apply Prod.ext
    · rfl
    · change ((z*(e x).1 : Circle) : ℂ) • (u+((e x).2 : P × E).2)-u =
        (z : ℂ) • (u+(((e x).1 : ℂ) • (u+((e x).2 : P × E).2)-u))-u
      rw [physical_sub]
      simp only [Circle.coe_mul,mul_smul]

open Lean Meta Elab Term in
elab "storedPhaseSlice% " ht:term " spinor " ut:term " complex " ent:term ", " fnt:term : term => do
  let h ← elabTerm ht none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let cd ← instantiateMVars (← inferType h)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual shifted Coulomb smoothness"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  unless prod.size == 2 && ng.size == 4 do throwError "Expected original K4-first product"
  let P := prod[0]!
  let E := prod[1]!
  let F := ca[5]!
  let f := ca[9]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  withLocalDeclD `p P fun p => do
    withLocalDeclD `v E fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,p,v]
      let mut value := (mkApp f pair).headBeta
      while value.isApp && value.getAppFn.isLambda do
        value := value.headBeta
      let da := value.appFn!.getAppArgs
      unless da.size > 0 do throwError "Expected actual complex-linear application, expression: {value}"
      let d := da.back!
      let dty ← inferType d
      unless dty.isAppOfArity ``ContinuousLinearMap 13 do
        throwError "Expected original named complex CLM, found {dty}"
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
      let hf ← mkEqRefl f
      return mkAppN (mkConst ``phase_package [up,ue,uf])
        #[P,E,F,ng[2]!,ng[3]!,en,ca[6]!,fn,f,D,u,hf]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The actual original-H4 pairing at each physical nonzero kernel spinor
gives continuous local Circle-product coordinates on the SAME shifted level. -/
abbrev positive_local_phase_slice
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
 :=
  storedPhaseSlice%
    ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd),
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
end IndexTheory.Index.UniversalPhaseSlice4

#lint- only unusedArguments simpNF synTaut
