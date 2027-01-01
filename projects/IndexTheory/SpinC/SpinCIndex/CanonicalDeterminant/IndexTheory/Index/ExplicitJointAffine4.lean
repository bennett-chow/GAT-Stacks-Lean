import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.RoughH4NamedAffine4
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Lean
macro "jointParameterDict%" n:ident : term => do
  let base := Lean.Name.num `_private.SpinCIndex.CanonicalDeterminant.IndexTheory.Index.RoughH4CoreParameter4 0
  return Lean.mkIdent (base ++ `IndexTheory.Index.RoughH4CoreParameter4 ++ n.getId)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 30000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.InferredJointAffine4
open scoped ContDiff
private theorem joint_of_affine
    {B E F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F]
    (W : B →L[ℝ] (E →L[ℂ] F))
    {D : E →L[ℂ] F} {A : B → E →L[ℂ] F}
    (hA : ∀ b, A b = D + W b) :
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    ContDiff ℝ ∞ (fun p : B × E => A p.1 p.2) ∧
    ∀ p : B × E, ∃ T : (B × E) →L[ℝ] F,
      HasFDerivAt (fun r : B × E => A r.1 r.2) T p ∧
      ∀ r : B × E, T r = A p.1 r.2 + W r.1 p.2 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let R : (E →L[ℂ] F) →L[ℝ] (E →L[ℝ] F) :=
    ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  let V := (R.comp W).comp (ContinuousLinearMap.fst ℝ B E)
  let P := ContinuousLinearMap.snd ℝ B E
  let Dp := (D.restrictScalars ℝ).comp P
  have he : (fun p : B × E => A p.1 p.2) = fun p => Dp p + V p (P p) := by
    funext p
    rw [hA p.1]
    rfl
  rw [he]
  refine ⟨Dp.contDiff.add (V.contDiff.clm_apply P.contDiff), ?_⟩
  intro p
  refine ⟨Dp + ((V p).comp P + V.flip (P p)),
    Dp.hasFDerivAt.add (V.hasFDerivAt.clm_apply P.hasFDerivAt), ?_⟩
  intro r
  rw [hA p.1]
  change D r.2 + (W p.1 r.2 + W r.1 p.2) = (D r.2 + W p.1 r.2) + W r.1 p.2
  exact (add_assoc _ _ _).symm
open Lean Meta Elab Term in
elab "storedJoint% " wt:term " using " ht:term : term => do
  let w ← elabTerm wt none
  let wType ← instantiateMVars (← inferType w)
  unless wType.isAppOfArity ``ContinuousLinearMap 13 do
    throwError "storedJoint expects the literal nested CLM type"
  let wa := wType.getAppArgs
  let op := wa[8]!
  unless op.isAppOfArity ``ContinuousLinearMap 13 do
    throwError "storedJoint expects the literal complex CLM codomain"
  let oa := op.getAppArgs
  let bng := wa[7]!.getAppArgs[1]!.getAppArgs[1]!
  let bns := wa[11]!.getAppArgs[4]!
  let eng := oa[7]!.getAppArgs[1]!.getAppArgs[1]!
  let ens := oa[11]!.getAppArgs[4]!
  let fng := oa[10]!.getAppArgs[1]!.getAppArgs[1]!
  let fcs := oa[12]!.getAppArgs[4]!
  let om := wa[12]!.getAppArgs
  let frs := om[14]!.getAppArgs[4]!
  let tower := om[15]!.getAppArgs[9]!
  let h ← elabTerm ht none
  forallTelescopeReducing (← inferType h) fun xs body => do
    unless xs.size == 1 do throwError "Expected one affine parameter"
    let eq ← whnf body
    unless eq.isAppOfArity ``Eq 3 do throwError "Expected an affine equality"
    let ea := eq.getAppArgs
    let lhs := ea[1]!
    let rhs := ea[2]!
    unless rhs.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected literal affine sum"
    let a := lhs.appFn!
    let d := rhs.getAppArgs[4]!
    let ub ← decLevel (← getLevel wa[5]!)
    let ue ← decLevel (← getLevel oa[5]!)
    let uf ← decLevel (← getLevel oa[8]!)
    return mkAppN (mkConst ``joint_of_affine [ub,ue,uf])
      #[wa[5]!,oa[5]!,oa[8]!,bng,bns,eng,ens,fng,fcs,frs,tower,w,d,a,h]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real Spin4
open scoped Manifold ContDiff Topology
/-- Joint real smoothness and the true derivative of the SAME named original
H4-to-H3 positive Dirac family. The parameter term is its actual selected bounded
variation; no joint-regularity premise is supplied. -/
abbrev positive_joint_calculus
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
 :=
  let h := RoughH4CoreParameter4.positive_affine_parameter Q ρ a b ha hb q hm hq η c d hc hd
  let hA := fun β =>
    (RoughH4CoreParameterConsumer.positive_named_affine_estimate
      Q ρ a b ha hb q hm hq η c d hc hd β).1
  storedJoint% h.choose using hA
end IndexTheory.Index.InferredJointAffine4
