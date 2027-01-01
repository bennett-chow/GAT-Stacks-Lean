import IndexTheory.Index.SWCurvatureCalculus4
import IndexTheory.Index.QuadraticCircleCompatibility4
import IndexTheory.Index.UniversalCircleQuotient4
import Mathlib.Topology.Constructions
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWParameterQuotient4
open Set Topology
open scoped ContDiff

private theorem physical_sub {E : Type*} [AddCommGroup E] (u v : E) :
    u+(v-u)=v := (add_comm u (v-u)).trans (sub_add_cancel v u)

private theorem signed_maps_invariant {P E R : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (L : P →L[ℝ] R) (B : E →L[ℝ] E →L[ℝ] R)
    (hB : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (c : R) (u : E) (f1 f2 : P × E → R)
    (h1 : f1 = fun x => B (u+x.2) (u+x.2) - (c+L x.1))
    (h2 : f2 = fun x => -(c+L x.1)) :
    (∀ (z : Circle) x, f1 (UniversalCircle4.shiftCircle u z x)=f1 x) ∧
    (∀ (z : Circle) x, f2 (UniversalCircle4.shiftCircle u z x)=f2 x) := by
  subst f1; subst f2
  constructor
  · intro z x
    change B (u+((z : ℂ) • (u+x.2)-u)) (u+((z : ℂ) • (u+x.2)-u)) -
      (c+L x.1)=B (u+x.2) (u+x.2) - (c+L x.1)
    rw [physical_sub,hB]
  · intro z x
    rfl

private theorem invariant_pair_descends {X R : Type*}
    [TopologicalSpace X] [TopologicalSpace R] (a : MulAction Circle X)
    (f1 f2 : X → R)
    (h1 : ∀ (z : Circle) x, f1 (@SMul.smul Circle X a.toSMul z x)=f1 x)
    (h2 : ∀ (z : Circle) x, f2 (@SMul.smul Circle X a.toSMul z x)=f2 x)
    (hc1 : Continuous f1) (hc2 : Continuous f2) :
    letI := a
    ∃ p1 p2 : UniversalCircleQuotient4.orbitQuotient a → R,
      Continuous p1 ∧ Continuous p2 ∧
      ∀ x, p1 (Quotient.mk (MulAction.orbitRel Circle X) x)=f1 x ∧
        p2 (Quotient.mk (MulAction.orbitRel Circle X) x)=f2 x := by
  let := a
  have hr1 : ∀ x y, MulAction.orbitRel Circle X x y → f1 x=f1 y := by
    intro x y h
    obtain ⟨z,hz⟩ := h
    exact (congrArg f1 hz).symm.trans (h1 z y)
  have hr2 : ∀ x y, MulAction.orbitRel Circle X x y → f2 x=f2 y := by
    intro x y h
    obtain ⟨z,hz⟩ := h
    exact (congrArg f2 hz).symm.trans (h2 z y)
  refine ⟨Quotient.lift f1 hr1,Quotient.lift f2 hr2,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
  · exact continuous_quot_lift _ hc1
  · exact continuous_quot_lift _ hc2


private theorem actual_level_descent {P E R : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (S : Set (P × E)) (a : MulAction Circle S) (u : E)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (L : P →L[ℝ] R) (B : E →L[ℝ] E →L[ℝ] R)
    (hB : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (c : R) (f1 f2 : P × E → R)
    (h1 : f1 = fun x => B (u+x.2) (u+x.2) - (c+L x.1))
    (h2 : f2 = fun x => -(c+L x.1))
    (hc1 : ContDiff ℝ ∞ f1) (hc2 : ContDiff ℝ ∞ f2) :
    (∀ (z : Circle) x, f1 (UniversalCircle4.shiftCircle u z x)=f1 x) ∧
    (∀ (z : Circle) x, f2 (UniversalCircle4.shiftCircle u z x)=f2 x) ∧
    (letI := a
    ∃ p1 p2 : UniversalCircleQuotient4.orbitQuotient a → R,
      Continuous p1 ∧ Continuous p2 ∧
      ∀ x : S, p1 (Quotient.mk (MulAction.orbitRel Circle S) x)=f1 x.val ∧
        p2 (Quotient.mk (MulAction.orbitRel Circle S) x)=f2 x.val) := by
  have hi := signed_maps_invariant L B hB c u f1 f2 h1 h2
  refine ⟨hi.1,hi.2,?_⟩
  apply invariant_pair_descends a (fun x : S => f1 x.val) (fun x : S => f2 x.val)
  · intro z x
    rw [ha]
    exact hi.1 z x.val
  · intro z x
    rw [ha]
    exact hi.2 z x.val
  · exact hc1.continuous.comp continuous_subtype_val
  · exact hc2.continuous.comp continuous_subtype_val

/- Ordinary checked application on the exact exported map/action types. -/
open Lean Meta Elab Term in
elab "storedSWQuotient% " ht:term " circle " bt:term " complex " et:term : term => do
  let h ← elabTerm ht none
  -- Reuse the exact geometry arguments of the actual calculus export.
  -- These are ordinary applications of the exported actual action/topology
  -- theorems; final elaboration and the kernel check all their types.
  let hv := h.getAppArgs
  unless h.getAppFn.isConstOf ``SWCurvatureCalculus4.positive_parameter_calculus && hv.size == 36 do
    throwError "Expected exact actual curvature-calculus producer"
  let levels := [← getDecLevel hv[0]!, ← getDecLevel hv[3]!,
    ← getDecLevel hv[25]!, ← getDecLevel hv[27]!,
    ← getDecLevel hv[12]!, ← getDecLevel hv[18]!]
  let order : Array Nat := #[0,1,2,3,4,5,6,25,14,26,7,9,10,27,28,29,30,31,32,33,
    12,13,15,16,17,11,8,18,19,20,21,22,23,24,34,35]
  let args := order.map (fun i => hv[i]!)
  let a := mkAppN (mkConst ``UniversalCircleQuotient4.positive_level_action levels) args
  let topology := mkAppN (mkConst ``UniversalCircleQuotient4.positive_quotient_topology levels) args
  let topTy ← whnf (← inferType topology)
  unless topTy.isAppOfArity ``And 2 do throwError "Expected actual quotient action law"
  let ha := mkAppN (mkConst ``And.left) #[topTy.getAppArgs[0]!,topTy.getAppArgs[1]!,topology]
  let hb ← elabTerm bt none
  let en ← elabTerm et none
  let ty ← whnf (← inferType h)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual curvature calculus"
  let cd1 := ty.getAppArgs[0]!
  let rest := ty.getAppArgs[1]!
  unless rest.isAppOfArity ``And 2 do throwError "Expected actual curvature-only map"
  let cd2 := rest.getAppArgs[0]!
  unless cd1.isAppOfArity ``ContDiff 10 && cd2.isAppOfArity ``ContDiff 10 do
    throwError "Expected SAME actual ContDiff maps"
  let c1 := cd1.getAppArgs
  let c2 := cd2.getAppArgs
  let h1 := mkAppN (mkConst ``And.left) #[cd1,rest,h]
  let hr := mkAppN (mkConst ``And.right) #[cd1,rest,h]
  let h2 := mkAppN (mkConst ``And.left) #[cd2,rest.getAppArgs[1]!,hr]
  let prod := c1[2]!.getAppArgs
  let ng := c1[3]!.getAppArgs
  let ns := c1[4]!.getAppArgs
  let f1 := c1[9]!
  let f2 := c2[9]!
  let fv := f1.getAppArgs
  unless fv.size >= 4 do throwError "Expected chosen L/B/reference/spinor map"
  let L := fv[fv.size-4]!
  let B := fv[fv.size-3]!
  let c := fv[fv.size-2]!
  let u := fv[fv.size-1]!
  let aty ← whnf (← inferType a)
  unless aty.isAppOfArity ``MulAction 3 do throwError "Expected actual level Circle action, found {aty}"
  let subtype := aty.getAppArgs[1]!
  unless subtype.isAppOfArity ``Subtype 2 do throwError "Expected original level subtype"
  let S := subtype.getAppArgs[1]!
  let hf1 ← mkEqRefl f1
  let hf2 ← mkEqRefl f2
  let up ← getDecLevel prod[0]!
  let ue ← getDecLevel prod[1]!
  let ur ← getDecLevel c1[5]!
  return mkAppN (mkConst ``actual_level_descent [up,ue,ur])
    #[prod[0]!,prod[1]!,c1[5]!,ng[2]!,ns[6]!,ng[3]!,ns[7]!,en,c1[6]!,c1[7]!,
      S,a,u,ha,L,B,hb,c,f1,f2,hf1,hf2,h1,h2]

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DeterminantCurvatureDescent4
open DeterminantCurvatureVariation4 SmoothDPlus4
open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

variable {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- The two SAME actual curvature maps are physical-phase invariant and
descend continuously to the SAME actual nonzero named-kernel orbit quotient. -/
abbrev positive_parameter_quotient
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedSWQuotient%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    circle (fun z v => QuadraticClosedCircle4.quadratic_circle
      (C := C) g q hm hq ρ a b ha hb z v)
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace

end IndexTheory.Index.SWParameterQuotient4
#lint- only unusedArguments simpNF synTaut
