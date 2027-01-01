import IndexTheory.Index.ExplicitJointAffine4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 30000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.JointVariationBridge4
private theorem cancel_operators {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D V W : E →L[ℂ] F) (h : D + V = D + W) : ∀ u, W u = V u := by
  intro u
  exact congrArg (fun T : E →L[ℂ] F => T u) (add_left_cancel h).symm

/- Construct only an ordinary kernel-checked application with exact stored parents. -/
open Lean Meta Elab Term in
elab "cancelBridge% " ht:term : term => do
  let h ← elabTerm ht none
  forallTelescopeReducing (← inferType h) fun xs body => do
    unless xs.size == 1 do throwError "Expected one actual coefficient parameter"
    let eq ← whnf body
    unless eq.isAppOfArity ``Eq 3 do throwError "Expected actual affine equality"
    let ea := eq.getAppArgs
    let op := ea[0]!
    unless op.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected actual complex operator"
    let oa := op.getAppArgs
    let rhs := ea[2]!
    unless rhs.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected affine sum"
    let mut lhs := ea[1]!
    for _ in [:4] do
      if lhs.isAppOfArity ``HAdd.hAdd 6 then break
      let some next ← unfoldDefinition? lhs true | throwError "Could not expose actual core sum"
      lhs := next
    unless lhs.isAppOfArity ``HAdd.hAdd 6 do throwError "Core did not expose its actual sum"
    let eng := oa[7]!.getAppArgs[1]!.getAppArgs[1]!
    let ens := oa[11]!.getAppArgs[4]!
    let fng := oa[10]!.getAppArgs[1]!.getAppArgs[1]!
    let fcs := oa[12]!.getAppArgs[4]!
    let ue ← decLevel (← getLevel oa[5]!)
    let uf ← decLevel (← getLevel oa[8]!)
    let pr := mkAppN (mkConst ``cancel_operators [ue,uf])
      #[oa[5]!,oa[8]!,eng,ens,fng,fcs,rhs.getAppArgs[4]!,lhs.getAppArgs[5]!,
        rhs.getAppArgs[5]!,mkApp h xs[0]!]
    mkLambdaFVars xs pr
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real Spin4
open scoped Manifold ContDiff Topology
/-- The SAME affine W acts by the actual chosen H3 family after the original H4-to-H3 map. -/
abbrev positive_parameter_apply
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
  let hw := h.choose_spec.1
  cancelBridge% hw
end IndexTheory.Index.JointVariationBridge4
#lint- only unusedArguments simpNF synTaut
