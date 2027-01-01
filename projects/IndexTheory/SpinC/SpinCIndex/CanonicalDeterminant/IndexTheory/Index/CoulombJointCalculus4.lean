import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.JointVariationBridge4
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentCoulombH4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 30000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombJointCalculus4
open scoped ContDiff
private theorem affine_slice
    {B E F P : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A W V : B → E → F) (r : P →L[ℝ] B)
    (h : ContDiff ℝ ∞ (fun p : B × E => A p.1 p.2) ∧
      ∀ p : B × E, ∃ T : B × E →L[ℝ] F,
        HasFDerivAt (fun z : B × E => A z.1 z.2) T p ∧
        ∀ z : B × E, T z = A p.1 z.2 + W z.1 p.2)
    (hWV : ∀ b u, W b u = V b u) (β : B) (u : E) :
    ContDiff ℝ ∞ (fun z : P × E => A (β + r z.1) (u + z.2)) ∧
      ∃ T : P × E →L[ℝ] F,
        HasFDerivAt (fun z : P × E => A (β + r z.1) (u + z.2)) T 0 ∧
        ∀ z : P × E, T z = A β z.2 + V (r z.1) u := by
  let S : P × E →L[ℝ] B × E :=
    (r.comp (ContinuousLinearMap.fst ℝ P E)).prod (ContinuousLinearMap.snd ℝ P E)
  have hs : ContDiff ℝ ∞ (fun z : P × E => (β,u) + S z) := contDiff_const.add S.contDiff
  have hd : HasFDerivAt (fun z : P × E => (β,u) + S z) S 0 :=
    S.hasFDerivAt.const_add (β,u)
  refine ⟨h.1.comp hs, ?_⟩
  obtain ⟨T, hT, hTs⟩ := h.2 (β,u)
  refine ⟨T.comp S, ?_, ?_⟩
  · have ht : HasFDerivAt (fun z : B × E => A z.1 z.2) T ((β,u) + S 0) := by
      simpa only [map_zero, add_zero] using hT
    exact ht.comp 0 hd
  · intro z
    exact (hTs (S z)).trans (congrArg (fun y => A β z.2 + y) (hWV (r z.1) u))

private def inverse_restrict {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [Module ℝ X] [Module ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (P : Submodule ℝ Y) :=
  e.symm.toLinearIsometry.toContinuousLinearMap.comp P.subtypeL



private abbrev affine_slice_submodule
    {B E F Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A W V : B → E → F) (e : B ≃ₗᵢ[ℝ] Y) (P : Submodule ℝ Y)
    (h : ContDiff ℝ ∞ (fun p : B × E => A p.1 p.2) ∧
      ∀ p : B × E, ∃ T : B × E →L[ℝ] F,
        HasFDerivAt (fun z : B × E => A z.1 z.2) T p ∧
        ∀ z : B × E, T z = A p.1 z.2 + W z.1 p.2)
    (hWV : ∀ b u, W b u = V b u) (β : B) (u : E) :=
  affine_slice A W V (inverse_restrict e P) h hWV β u

macro "sliceCoulombDict%" n:ident : term => do
  let base := Lean.Name.num `_private.SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentCoulombH4 0
  return Lean.mkIdent (base ++ `IndexTheory.Index.ProCoulomb4 ++ n.getId)

open Lean Meta Elab Term in
elab "storedSlice% " ht:term " via " et:term " on " pt:term
    " spaces " ngt:term ", " nst:term " with " bt:term " at " beta:term ", " ut:term : term => do
  let h ← elabTerm ht none
  let e ← elabTerm et none
  let p ← elabTerm pt none
  let b ← elabTerm bt none
  let yn ← elabTerm ngt none
  let ys ← elabTerm nst none
  let beta ← elabTerm beta none
  let u ← elabTerm ut none
  let hty ← whnf (← inferType h)
  unless hty.isAppOfArity ``And 2 do throwError "Expected joint smoothness/derivative conjunction"
  let cd := hty.getAppArgs[0]!
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual real ContDiff"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
  let ety ← whnf (← inferType e)
  unless ety.isAppOfArity ``LinearIsometryEquiv 14 do throwError "Expected actual inverse-i equivalence"
  let Y := ety.getAppArgs[9]!
  forallTelescopeReducing (← inferType b) fun xs body => do
    unless xs.size == 2 do throwError "Expected parameter and spinor bridge arguments"
    let eq ← whnf body
    unless eq.isAppOfArity ``Eq 3 do throwError "Expected exact variation bridge"
    let ea := eq.getAppArgs
    let W ← mkLambdaFVars xs ea[1]!
    let V ← mkLambdaFVars xs ea[2]!
    let pair ← mkAppM ``Prod.mk #[xs[0]!,xs[1]!]
    let A ← mkLambdaFVars xs (mkApp ca[9]! pair)
    let ub ← getDecLevel prod[0]!
    let ue ← getDecLevel prod[1]!
    let uf ← getDecLevel ca[5]!
    let uy ← getDecLevel Y
    return mkAppN (mkConst ``affine_slice_submodule [ub,ue,uf,uy])
      #[prod[0]!,prod[1]!,ca[5]!,Y,ng[2]!,ns[6]!,ng[3]!,ns[7]!,
        ca[6]!,ca[7]!,yn,ys,A,W,V,e,p,h,b,beta,u]

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- The SAME named Dirac family on the actual K4 affine slice, with its derivative
expressed using the literal selected H3 variation and original H4-to-H3 map. -/
abbrev positive_coulomb_joint_calculus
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
  (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  storedSlice% (InferredJointAffine4.positive_joint_calculus Q ρ a b ha hb q hm hq η c d hc hd)
    via (realToImaginaryH4 Q ρ a b ha hb) on (ProCoulomb4.K4 Q ρ a b ha hb)
    spaces ((sliceCoulombDict% imaginaryH4NG) Q ρ a b ha hb),
      ((sliceCoulombDict% imaginaryH4NS) Q ρ a b ha hb)
    with (JointVariationBridge4.positive_parameter_apply Q ρ a b ha hb q hm hq η c d hc hd) at β, u
end IndexTheory.Index.CoulombJointCalculus4
