import IndexTheory.Index.UniversalPhaseSlice4
import IndexTheory.Index.UniversalAllPoints4
import IndexTheory.Index.CoulombBanach4
import IndexTheory.Index.RegularPhaseSlice
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalPhaseSplit4
open Set Filter Topology Metric
open scoped ContDiff
open CirclePhaseSlice RegularPhaseSlice UniversalPhaseSlice4
private theorem originalTower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance
private theorem physical_sub {E : Type*} [AddCommGroup E] (u v : E) : u+(v-u)=v :=
  (add_comm u (v-u)).trans (sub_add_cancel v u)

/-- The SAME shifted equation and the physical-spinor real phase constraint. -/
def jointEquation {P E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : P × E → F) (u ψ0 : E) (x : P × E) : F × ℝ :=
  (f x,(Inner.inner ℂ ψ0 (u+x.2)).im)

private theorem shifted_orbit_kernel {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    (D : P → E →L[ℂ] F) (u : E) (x : P × E)
    (hc : DifferentiableAt ℝ (fun y : P × E => D y.1 (u+y.2)) x)
    (hx : D x.1 (u+x.2)=0) :
    fderiv ℝ (fun y : P × E => D y.1 (u+y.2)) x (0,Complex.I • (u+x.2))=0 := by
  let f := fun y : P × E => D y.1 (u+y.2)
  have ho : HasDerivAt (fun t : ℝ => UniversalCircle4.shiftCircle u (Circle.exp t) x)
      (0,Complex.I • (u+x.2)) 0 := by
    convert (RegularPhaseSlice.hasDerivAt_orbit (x.1,u+x.2)).sub_const (0,u) using 1
    · funext t
      apply Prod.ext
      · simp [UniversalCircle4.shiftCircle]
      · rfl
    · rfl
  have hz : UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x=x := by
    ext <;> simp [UniversalCircle4.shiftCircle]
  have hd : HasFDerivAt f (fderiv ℝ f x)
      (UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x) := hz.symm ▸ hc.hasFDerivAt
  have hh := hd.comp_hasDerivAt 0 ho
  have he : (fun t : ℝ => f (UniversalCircle4.shiftCircle u (Circle.exp t) x))=
      fun _ => (0 : F) := by
    funext t
    change D x.1 (u+((Circle.exp t : ℂ) • (u+x.2)-u))=0
    rw [physical_sub,map_smul,hx,smul_zero]
  change HasDerivAt (fun t : ℝ => f (UniversalCircle4.shiftCircle u (Circle.exp t) x)) _ _ at hh
  rw [he] at hh
  exact hh.unique (hasDerivAt_const 0 (0 : F))

private theorem phase_split_package {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    (f : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hf : f=fun x => D x.1 (u+x.2))
    (hc : ContDiff ℝ ∞ f)
    (hs : ∀ x : P × E, u+x.2≠0 → f x=0 →
      ∃ R : F →L[ℝ] P × E, (fderiv ℝ f x).comp R=ContinuousLinearMap.id ℝ F) :
    ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      let J := jointEquation f u (u+x0.2)
      let L := phaseFunctional (A := P) ℓ
      x0 ∈ phaseSliceSet f u ℓ ∧ ContDiff ℝ ∞ J ∧
      ∀ x : P × E, x ∈ phaseSliceSet f u ℓ →
        (fderiv ℝ f x) (0,Complex.I • (u+x.2))=0 ∧
        L (0,Complex.I • (u+x.2))=(ℓ (u+x.2)).re ∧
        ∃ R : F →L[ℝ] P × E,
          (fderiv ℝ f x).comp R=ContinuousLinearMap.id ℝ F ∧
          HasFDerivAt J ((fderiv ℝ f x).prod L) x ∧
          (fderiv ℝ J x).comp (jointRightInverse R L (0,Complex.I • (u+x.2)))=
            ContinuousLinearMap.id ℝ (F × ℝ) ∧
          (∀ y : F × ℝ,
            jointRightInverse R L (0,Complex.I • (u+x.2)) y=
              R y.1+((y.2-L (R y.1))/(ℓ (u+x.2)).re) • (0,Complex.I • (u+x.2))) ∧
          ∃ S : F →L[ℝ] L.ker,
            ((fderiv ℝ f x).comp L.ker.subtypeL).comp S=ContinuousLinearMap.id ℝ F := by
  subst f
  intro x0 hx0
  dsimp only
  let f := fun x : P × E => D x.1 (u+x.2)
  let ℓ := innerSL ℂ (u+x0.2)
  let L := phaseFunctional (A := P) ℓ
  have hphase : (fun x : P × E => (ℓ (u+x.2)).im)=
      fun x => (ℓ u).im+L x := by
    funext x
    simp only [map_add,Complex.add_im]
    rfl
  have hpc : ContDiff ℝ ∞ (fun x : P × E => (ℓ (u+x.2)).im) := by
    rw [hphase]
    exact contDiff_const.add L.contDiff
  refine ⟨⟨hx0.1,?_,?_⟩,hc.prodMk hpc,?_⟩
  · exact inner_self_im (𝕜 := ℂ) (u+x0.2)
  · exact (re_inner_self_pos (𝕜 := ℂ)).mpr hx0.2
  intro x hx
  have hnx : u+x.2≠0 := by
    intro hz
    have hp := hx.2.2
    rw [hz,map_zero] at hp
    exact lt_irrefl 0 hp
  obtain ⟨R,hR⟩ := hs x hnx hx.1
  have ho := shifted_orbit_kernel D u x (hc.differentiable (by simp) x) hx.1
  have hLo : L (0,Complex.I • (u+x.2))=(ℓ (u+x.2)).re :=
    imaginaryFunctional_orbit_direction ℓ (u+x.2)
  have hL : HasFDerivAt (fun y : P × E => (ℓ (u+y.2)).im) L x := by
    rw [hphase]
    exact L.hasFDerivAt.const_add (ℓ u).im
  have hJ := (hc.differentiable (by simp) x).hasFDerivAt.prodMk hL
  have hj := joint_comp_rightInverse (fderiv ℝ f x) R hR L
    (0,Complex.I • (u+x.2)) ho (by rw [hLo]; exact ne_of_gt hx.2.2)
  refine ⟨ho,hLo,R,hR,hJ,?_,?_,?_⟩
  · change (fderiv ℝ (fun y : P × E => (f y,(ℓ (u+y.2)).im)) x).comp
      (jointRightInverse R L (0,Complex.I • (u+x.2)))=ContinuousLinearMap.id ℝ (F × ℝ)
    rw [hJ.fderiv]
    exact hj
  · intro y
    rw [jointRightInverse_apply,hLo]
  · obtain ⟨S,hS,_⟩ := exists_restricted_rightInverse (fderiv ℝ f x) R hR L
      (0,Complex.I • (u+x.2)) ho (by rw [hLo]; exact ne_of_gt hx.2.2)
    exact ⟨S,hS⟩

open Lean Meta Elab Term in
elab "storedPhaseSplit% " ht:term " split " st:term " spinor " ut:term " complex " ent:term ", " fnt:term : term => do
  let h ← elabTerm ht none
  let hs ← elabTerm st none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let cd ← instantiateMVars (← inferType h)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual shifted Coulomb smoothness"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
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
      let tower := mkAppN (mkConst ``originalTower [ue]) #[E,ng[3]!,en]
      return mkAppN (mkConst ``phase_split_package [up,ue,uf])
        #[P,E,F,ng[2]!,ns[6]!,ng[3]!,en,ns[7]!,tower,ca[6]!,fn,ca[7]!,f,D,u,hf,h,hs]


private theorem phase_chart_package {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hcomplete : CompleteSpace (P × E))
    (f : P × E → F) (u : E) (h :
    ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      let J := jointEquation f u (u+x0.2)
      let L := phaseFunctional (A := P) ℓ
      x0 ∈ phaseSliceSet f u ℓ ∧ ContDiff ℝ ∞ J ∧
      ∀ x : P × E, x ∈ phaseSliceSet f u ℓ →
        (fderiv ℝ f x) (0,Complex.I • (u+x.2))=0 ∧
        L (0,Complex.I • (u+x.2))=(ℓ (u+x.2)).re ∧
        ∃ R : F →L[ℝ] P × E,
          (fderiv ℝ f x).comp R=ContinuousLinearMap.id ℝ F ∧
          HasFDerivAt J ((fderiv ℝ f x).prod L) x ∧
          (fderiv ℝ J x).comp (jointRightInverse R L (0,Complex.I • (u+x.2)))=
            ContinuousLinearMap.id ℝ (F × ℝ) ∧
          (∀ y : F × ℝ,
            jointRightInverse R L (0,Complex.I • (u+x.2)) y=
              R y.1+((y.2-L (R y.1))/(ℓ (u+x.2)).re) • (0,Complex.I • (u+x.2))) ∧
          ∃ S : F →L[ℝ] L.ker,
            ((fderiv ℝ f x).comp L.ker.subtypeL).comp S=ContinuousLinearMap.id ℝ F ) :
    ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      let J := jointEquation f u (u+x0.2)
      ∀ x : P × E, x ∈ phaseSliceSet f u ℓ →
        ∃ B : (F × ℝ) →L[ℝ] P × E,
          ∃ hB : (fderiv ℝ J x).comp B=ContinuousLinearMap.id ℝ (F × ℝ),
          ∃ e : OpenPartialHomeomorph (P × E) ((fderiv ℝ J x).ker × (F × ℝ)),
            (e : (P × E) → (fderiv ℝ J x).ker × (F × ℝ))=
              SplitSubmersionLevelSet.coordinateMap (fderiv ℝ J x) B hB J ∧
            x ∈ e.source ∧
            (∀ y ∈ e.source, 0<(ℓ (u+y.2)).re) ∧
            ContDiffOn ℝ ∞ e.symm e.target ∧
            ContDiffOn ℝ ∞ (SplitSubmersionLevelSet.parametrization e 0)
              (SplitSubmersionLevelSet.parameterDomain e 0) ∧
            IsOpen (SplitSubmersionLevelSet.parameterDomain e 0) ∧
            SplitSubmersionLevelSet.kernelProjection (fderiv ℝ J x) B hB x ∈
              SplitSubmersionLevelSet.parameterDomain e 0 ∧
            SplitSubmersionLevelSet.parametrization e 0
              (SplitSubmersionLevelSet.kernelProjection (fderiv ℝ J x) B hB x)=x ∧
            (∀ v ∈ SplitSubmersionLevelSet.parameterDomain e 0,
              SplitSubmersionLevelSet.parametrization e 0 v ∈ phaseSliceSet f u ℓ) ∧
            (∀ y ∈ e.source, y ∈ phaseSliceSet f u ℓ →
              SplitSubmersionLevelSet.parametrization e 0
                (SplitSubmersionLevelSet.kernelProjection (fderiv ℝ J x) B hB y)=y) := by
  let := hcomplete
  intro x0 hx0
  dsimp only
  let ℓ := innerSL ℂ (u+x0.2)
  let J := jointEquation f u (u+x0.2)
  obtain ⟨_,hc,hs⟩ := h x0 hx0
  intro x hx
  obtain ⟨_,_,R,_,_,hB,_,_⟩ := hs x hx
  let B := jointRightInverse R (phaseFunctional (A := P) ℓ) (0,Complex.I • (u+x.2))
  let t : Set (P × E) := {y | 0<(ℓ (u+y.2)).re}
  have ht : IsOpen t := isOpen_lt continuous_const
    (Complex.continuous_re.comp (ℓ.continuous.comp (continuous_const.add continuous_snd)))
  obtain ⟨e,he,hxe,het,hei⟩ := SplitSubmersionLevelSet.exists_smooth_coordinateChart
    ht hc.contDiffOn (show x ∈ t from hx.2.2) B hB
  have hxJ : J x=0 := Prod.ext hx.1 hx.2.1
  refine ⟨B,hB,e,he,hxe,het,hei,
    SplitSubmersionLevelSet.contDiffOn_parametrization e hei 0,
    SplitSubmersionLevelSet.isOpen_parameterDomain e 0,?_,?_,?_,?_⟩
  · have hh := SplitSubmersionLevelSet.basePoint_mem_parameterDomain e he hxe
    rw [show jointEquation f u (u+x0.2) x=0 from hxJ] at hh
    exact hh
  · exact SplitSubmersionLevelSet.parametrization_kernelProjection e he hxe hxJ
  · intro v hv
    have hj := SplitSubmersionLevelSet.parametrization_equation e he 0 hv
    exact ⟨congrArg Prod.fst hj,congrArg Prod.snd hj,het (e.map_target hv)⟩
  · intro y hy hys
    exact SplitSubmersionLevelSet.parametrization_kernelProjection e he hy
      (Prod.ext hys.1 hys.2.1)

open Lean Meta Elab Term in
elab "storedPhaseChart% " ht:term " smooth " ct:term " input " ut:term
    " inner " et:term " complete " cpt:term : term => do
  let h ← elabTerm ht none
  let hc ← elabTerm ct none
  let u ← elabTerm ut none
  let ips ← elabTerm et none
  let cp ← elabTerm cpt none
  let cd ← instantiateMVars (← inferType hc)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual original smooth map"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
  unless prod.size == 2 && ng.size == 4 && ns.size == 8 do
    throwError "Expected original inherited K4-first product"
  let P := prod[0]!
  let E := prod[1]!
  let F := ca[5]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let tower := mkAppN (mkConst ``originalTower [ue]) #[E,ng[3]!,ips]
  return mkAppN (mkConst ``phase_chart_package [up,ue,uf])
    #[P,E,F,ng[2]!,ns[6]!,ng[3]!,ips,ns[7]!,tower,ca[6]!,ca[7]!,cp,ca[9]!,u,h]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The SAME original shifted Dirac map and physical H4 phase equation
are smooth and have an internally constructed bounded joint right inverse. -/
abbrev positive_joint_phase_split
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
  storedPhaseSplit%
    ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    split (UniversalAllPoints4.positive_fderiv_split_at_all_points
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd),
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
/-- Actual smooth local phase-slice parametrization on the SAME kernel level,
using the inherited complete max-norm product and internally constructed split. -/
abbrev positive_local_phase_chart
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
  storedPhaseChart%
    (positive_joint_phase_split Q ρ a b ha hb q hm hq η c d hc hd β u)
    smooth ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    input u
    inner (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    complete (CoulombBanach4.K4PositiveH4ProductCompleteSpace
      Q ρ a b ha hb C η c d hc hd)
end IndexTheory.Index.UniversalPhaseSplit4
#lint- only unusedArguments simpNF synTaut
