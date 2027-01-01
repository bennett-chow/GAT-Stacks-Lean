import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.CoulombJointCalculus4
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.CirclePhaseSlice
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalCircle4
variable {P E F : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
/-- Constant phase acts on the physical spinor, leaving the connection direction fixed. -/
def shiftCircle (u : E) (z : Circle) (x : P × E) : P × E :=
  (x.1,(z : ℂ) • (u+x.2)-u)
omit [NormedAddCommGroup P] in
private theorem physical_shift (u : E) (z : Circle) (x : P × E) :
    u + (shiftCircle u z x).2 = (z : ℂ) • (u+x.2) := by
  simp only [shiftCircle]
  abel
omit [NormedAddCommGroup P] in
private theorem shifted_one (u : E) (x : P × E) : shiftCircle u 1 x = x := by
  ext
  · rfl
  · simp [shiftCircle]
omit [NormedAddCommGroup P] in
private theorem shifted_mul (u : E) (z t : Circle) (x : P × E) :
    shiftCircle u (z*t) x = shiftCircle u z (shiftCircle u t x) := by
  apply Prod.ext
  · rfl
  · change ((z*t : Circle) : ℂ) • (u+x.2)-u = (z : ℂ) • (u+(shiftCircle u t x).2)-u
    rw [physical_shift]
    simp only [Circle.coe_mul,smul_smul]
private theorem shifted_continuous (u : E) : Continuous (fun p : Circle × (P × E) =>
    shiftCircle u p.1 p.2) := by
  unfold shiftCircle
  exact continuous_snd.fst.prodMk
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_const.add continuous_snd.snd) |>.sub continuous_const)
omit [NormedAddCommGroup P] in
private theorem shifted_free (u : E) (z : Circle) (x : P × E)
    (hx : u+x.2 ≠ 0) (hz : shiftCircle u z x = x) : z = 1 := by
  apply Circle.ext
  have hs : (z : ℂ) • (u+x.2) = (1 : ℂ) • (u+x.2) := by
    rw [one_smul,← physical_shift u z x,hz]
  exact smul_left_injective ℂ hx hs

/-- The literal nonzero kernel subset of the shifted map. -/
def nonzeroKernel (f : P × E → F) (u : E) : Set (P × E) :=
  {x | f x = 0 ∧ u+x.2 ≠ 0}

private theorem circle_package (f : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hf : f = fun x => D x.1 (u+x.2)) :
    (∀ (z : Circle) (x : P × E), (shiftCircle u z x).1 = x.1 ∧
      u+(shiftCircle u z x).2 = (z : ℂ) • (u+x.2)) ∧
    (∀ x : P × E, shiftCircle u 1 x = x) ∧
    (∀ (z t : Circle) (x : P × E), shiftCircle u (z*t) x = shiftCircle u z (shiftCircle u t x)) ∧
    Continuous (fun p : Circle × (P × E) => shiftCircle u p.1 p.2) ∧
    (∀ (z : Circle) (x : P × E), f (shiftCircle u z x) = (z : ℂ) • f x) ∧
    (∀ (z : Circle) (x : P × E), ‖u+(shiftCircle u z x).2‖ = ‖u+x.2‖) ∧
    (∀ (z : Circle) (x : P × E), shiftCircle u z x ∈ nonzeroKernel f u ↔ x ∈ nonzeroKernel f u) ∧
    (∀ (z : Circle) (x : P × E), u+x.2 ≠ 0 → shiftCircle u z x = x → z = 1) := by
  have heq (z : Circle) (x : P × E) : f (shiftCircle u z x) = (z : ℂ) • f x := by
    rw [hf]
    change D x.1 (u+(shiftCircle u z x).2) = (z : ℂ) • D x.1 (u+x.2)
    rw [physical_shift,map_smul]
  refine ⟨fun z x => ⟨rfl,physical_shift u z x⟩,shifted_one u,shifted_mul u,
    shifted_continuous u,heq,?_,?_,shifted_free u⟩
  · intro z x
    rw [physical_shift,norm_smul,Circle.norm_coe,one_mul]
  · intro z x
    change (f (shiftCircle u z x) = 0 ∧ u+(shiftCircle u z x).2 ≠ 0) ↔ _
    rw [heq,physical_shift]
    simp only [nonzeroKernel,Set.mem_ofPred_eq,ne_eq,smul_eq_zero,Circle.coe_ne_zero,false_or]

/- Extract the actual complex-linear slice of the already typed original shifted
map. The returned theorem is an ordinary application checked by the kernel. -/
open Lean Meta Elab Term in
elab "storedCircle% " ht:term " spinor " ut:term " complex " ent:term ", " fnt:term : term => do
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
      return mkAppN (mkConst ``circle_package [up,ue,uf])
        #[P,E,F,ng[2]!,ng[3]!,en,ca[6]!,fn,f,D,u,hf]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The original shifted Dirac map has the actual continuous constant-Circle
action, complex equivariance, norm preservation and free nonzero-kernel level.
The K4 coordinate is fixed; the physical spinor is u plus the increment. -/
abbrev positive_shifted_circle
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
  storedCircle%
    ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace,
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
end IndexTheory.Index.UniversalCircle4
