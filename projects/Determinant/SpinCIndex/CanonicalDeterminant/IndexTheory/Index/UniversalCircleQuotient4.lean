import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.UniversalCircle4
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.UniversalSecondCountable4
import Mathlib.Topology.Algebra.ProperAction.Basic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.UniversalCircleQuotient4
/-- The actual invariant level uses the nonzero-first order of the original
second-countability producer. The ambient action is restricted, not replaced. -/
abbrev levelAction {X : Type*} (G N : X → Prop) (A : Circle → X → X)
    (h1 : ∀ x, A 1 x = x) (hm : ∀ z t x, A (z*t) x = A z (A t x))
    (hs : ∀ z x, (G (A z x) ∧ N (A z x)) ↔ (G x ∧ N x)) :
    MulAction Circle {x : X // N x ∧ G x} where
  smul z x := ⟨A z x.val, ((hs z x.val).mpr x.property.symm).symm⟩
  one_smul x := Subtype.ext (h1 x.val)
  mul_smul z t x := Subtype.ext (hm z t x.val)
/-- The genuine orbit quotient of the given action; its topology is the standard
quotient topology of the original level subtype. -/
abbrev orbitQuotient {X : Type*} (a : MulAction Circle X) :=
  letI := a
  Quotient (MulAction.orbitRel Circle X)
private theorem compact_circle_proper {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction Circle X] [ContinuousSMul Circle X] : ProperSMul Circle X := by
  constructor
  exact isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
    continuous_snd isProperMap_snd_of_compactSpace
private theorem level_quotient_properties {X : Type*} [NormedAddCommGroup X]
    (G N : X → Prop) (A : Circle → X → X)
    (h1 : ∀ x, A 1 x = x) (hm : ∀ z t x, A (z*t) x = A z (A t x))
    (hs : ∀ z x, (G (A z x) ∧ N (A z x)) ↔ (G x ∧ N x))
    (hc : Continuous (fun p : Circle × X => A p.1 p.2))
    (hf : ∀ z x, N x → A z x = x → z = 1)
    (hsc : SecondCountableTopology {x : X // N x ∧ G x}) :
    letI a := levelAction G N A h1 hm hs
    (∀ z (x : {x : X // N x ∧ G x}), (z • x).val = A z x.val) ∧
    ContinuousSMul Circle {x : X // N x ∧ G x} ∧
    ProperSMul Circle {x : X // N x ∧ G x} ∧
    T2Space (orbitQuotient a) ∧ SecondCountableTopology (orbitQuotient a) ∧
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Circle {x : X // N x ∧ G x})) ∧
    (∀ (x y : {x : X // N x ∧ G x}),
      Quotient.mk (MulAction.orbitRel Circle _) x = Quotient.mk (MulAction.orbitRel Circle _) y ↔
        ∃ z : Circle, A z y.val = x.val) ∧
    (∀ (z : Circle) (x : {x : X // N x ∧ G x}), z • x = x → z = 1) := by
  let a := levelAction G N A h1 hm hs
  let := hsc
  have hcont : ContinuousSMul Circle {x : X // N x ∧ G x} := by
    constructor
    apply Continuous.subtype_mk
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let := hcont
  have hproper : ProperSMul Circle {x : X // N x ∧ G x} := compact_circle_proper
  let := hproper
  refine ⟨fun _ _ => rfl, hcont, hproper, inferInstance,
    ContinuousConstSMul.secondCountableTopology, MulAction.isOpenQuotientMap_quotientMk, ?_, ?_⟩
  · intro x y
    rw [Quotient.eq]
    change (∃ z : Circle, z • y = x) ↔ _
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg Subtype.val hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  · intro z x hz
    exact hf z x.val x.property.1 (congrArg Subtype.val hz)

open Lean Meta Elab Term in
private def actualCircleData (h : Expr) : TermElabM (Array Expr) := do
  let mut proof := h
  let mut ty ← whnf (← inferType h)
  let mut pieces : Array Expr := #[]
  for _ in [:7] do
    unless ty.isAppOfArity ``And 2 do throwError "Expected all actual Circle action conjuncts"
    let aa := ty.getAppArgs
    pieces := pieces.push (mkAppN (mkConst ``And.left) #[aa[0]!,aa[1]!,proof])
    proof := mkAppN (mkConst ``And.right) #[aa[0]!,aa[1]!,proof]
    ty ← whnf aa[1]!
  let hone := pieces[1]!
  let hmul := pieces[2]!
  let invariant := pieces[6]!
  forallTelescopeReducing (← inferType hone) fun xs eq => do
    unless xs.size == 1 && eq.isAppOfArity ``Eq 3 do throwError "Expected actual identity action law"
    let X ← inferType xs[0]!
    let A := eq.getAppArgs[1]!.appFn!.appFn!
    forallTelescopeReducing (← inferType invariant) fun ys iff => do
      unless ys.size == 2 && iff.isAppOfArity ``Iff 2 do throwError "Expected actual kernel invariance"
      let body ← whnf iff.getAppArgs[1]!
      unless body.isAppOfArity ``And 2 do throwError "Expected equation and nonzero conditions"
      let G ← mkLambdaFVars #[ys[1]!] body.getAppArgs[0]!
      let N ← mkLambdaFVars #[ys[1]!] body.getAppArgs[1]!
      return #[X,G,N,A,hone,hmul,invariant,pieces[3]!,proof]
open Lean Meta Elab Term in
elab "storedActualLevelAction% " ht:term : term => do
  let d ← actualCircleData (← elabTerm ht none)
  let u ← getDecLevel d[0]!
  return mkAppN (mkConst ``levelAction [u]) (d.extract 0 7)
open Lean Meta Elab Term in
elab "storedActualQuotientTopology% " ht:term " countability " st:term " calculus " ct:term : term => do
  let d ← actualCircleData (← elabTerm ht none)
  let sc ← elabTerm st none
  let c ← elabTerm ct none
  let cd ← instantiateMVars (← inferType c)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected the original shifted smooth map"
  let u ← getDecLevel d[0]!
  return mkAppN (mkConst ``level_quotient_properties [u])
    (#[d[0]!,cd.getAppArgs[3]!] ++ d.extract 1 9 ++ #[sc])

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
/-- The genuine continuous constant-Circle action on the SAME original nonzero named-kernel level, in nonzero-first predicate order. -/
abbrev positive_level_action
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
  storedActualLevelAction% (UniversalCircle4.positive_shifted_circle Q ρ a b ha hb q hm hq η c d hc hd β u)

/-- The actual orbit quotient of the original nonzero named-kernel level by physical constant phase; no manifold or slice structure is asserted. -/
abbrev positive_orbit_quotient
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
  orbitQuotient (positive_level_action Q ρ a b ha hb q hm hq η c d hc hd β u)

/-- The SAME actual orbit quotient is Hausdorff and second countable, its quotient map is open, and equality is exactly the physical phase orbit relation. Freeness is retained. -/
abbrev positive_quotient_topology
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
  storedActualQuotientTopology% (UniversalCircle4.positive_shifted_circle Q ρ a b ha hb q hm hq η c d hc hd β u)
    countability (UniversalSecondCountable4.positive_nonzero_named_kernel_level Q ρ a b ha hb q hm hq η c d hc hd β u)
    calculus ((CoulombJointCalculus4.positive_coulomb_joint_calculus Q ρ a b ha hb q hm hq η c d hc hd β u).1)

end IndexTheory.Index.UniversalCircleQuotient4
