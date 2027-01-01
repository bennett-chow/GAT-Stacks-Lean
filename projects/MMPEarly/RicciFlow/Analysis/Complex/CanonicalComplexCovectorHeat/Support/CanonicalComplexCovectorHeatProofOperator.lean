/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofForms

/-! Whole-proof SOURCE, uncompiled. Weak graph and variational equations are recovered
from the actual real minimal Hodge form on the same domain and the produced normalization. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
universe uE uM
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance operatorRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance operatorRealPhysicalInner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] :
    InnerProductSpace ℝ (QL2 g) := InnerProductSpace.rclikeToReal ℂ _

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)

variable [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
  (F : PhysicalMap g) [gI : InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g)
  (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g)
  (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B)
  (hN : NormalizationLaws g hg F B H K P T V)



open Lean Elab Term Meta in
/-- Fully explicit ordinary application, resolving type universes before kernel checking.
No proof or class instance is supplied by this elaborator. -/
elab "heat_checked_app% " f:ident " [" xs:term,* "]" : term => do
  let fn ← elabTerm (← `(@$f)) none
  let args ← xs.getElems.mapM fun x => elabTerm x none
  let mut ft ← inferType fn
  for a in args do
    if !ft.isForall then ft ← whnf ft
    let .forallE _ domain body _ := ft | throwError "expected a function binder"
    if domain.isSort then
      unless ← isDefEq domain (← inferType a) do throwError "type universe mismatch"
    ft := body.instantiate1 a
  return mkAppN (← instantiateMVars fn) args

open Lean Elab Term Meta in
/-- Apply a previously checked declaration to the literally matching local context.
All resulting applications are ordinary terms and independently kernel checked. -/
elab "heat_context_app% " f:ident : term => do
  let fn ← elabTerm (← `(@$f)) none
  let mut ft ← inferType fn
  let mut args : Array Expr := #[]
  while ft.isForall do
    let .forallE n domain body _ := ft | throwError "expected binder"
    let mut value : Option Expr := none
    for decl in ← getLCtx do
      if decl.userName == n then value := some decl.toExpr
    let some a := value | return mkAppN (← instantiateMVars fn) args
    if domain.isSort then
      unless ← isDefEq domain (← inferType a) do throwError "type universe mismatch"
    args := args.push a
    ft := body.instantiate1 a
  return mkAppN (← instantiateMVars fn) args

/-- A surjective map identifies a relation after its two equivalent real descriptions. -/
theorem relation_transport_surjective {X Y : Type*} (T : X → Y)
    (hT : Function.Surjective T) (R W : X → X → Prop) (G V : Y → Y → Prop)
    (hG : ∀ x y, G (T x) (T y) ↔ R x y)
    (hR : ∀ x y, R x y ↔ W x y)
    (hV : ∀ x y, V (T x) (T y) ↔ W x y) : ∀ x y, G x y ↔ V x y := by
  intro x y
  obtain ⟨a, rfl⟩ := hT x
  obtain ⟨b, rfl⟩ := hT y
  exact (hG a b).trans ((hR a b).trans (hV a b).symm)

/-- Preserve every concrete core witness while changing only its graph representation. -/
theorem core_relation_transport {D X Y : Type*} (F : X → Y) (M : D → X)
    (R : D → D → Prop) (Extra : D → D → Prop) (G : X → X → Prop)
    (V : Y → Y → Prop) (hG : ∀ x y, V (F x) (F y) ↔ G x y)
    (h : ∀ x, ∃ y, R x y ∧ G (M x) (M y) ∧ Extra x y) :
    ∀ x, ∃ y, R x y ∧ V (F (M x)) (F (M y)) := by
  intro x
  obtain ⟨y, hy, hg, _⟩ := h x
  exact ⟨y, hy, (hG _ _).mpr hg⟩

open Lean Elab Term Meta in
/-- Assemble the literal conjunction using ordinary kernel-checked And constructors. -/
elab "heat_operator_and%[" xs:term,* "]" : term <= expectedType => do
  let proofs ← xs.getElems.mapM fun x => elabTerm x none
  unless proofs.size > 0 do throwError "expected nonempty actual proofs"
  let mut target := expectedType
  let mut frames : Array (Expr × Expr) := #[]
  for _ in [:proofs.size - 1] do
    target ← whnf target
    unless target.isAppOf ``And do throwError "expected the original conjunction"
    let args := target.getAppArgs
    frames := frames.push (args[0]!, args[1]!)
    target := args[1]!
  let mut proof := proofs[proofs.size - 1]!
  for i in (List.range frames.size).reverse do
    let (left, right) := frames[i]!
    proof := mkAppN (mkConst ``And.intro) #[left, right, proofs[i]!, proof]
  return proof

/-- The full transported operator graph is the actual complex weak physical graph. -/
theorem operator_weak_graph
    (hD : CanonicalMinimalHodgeJOriginal.DomainContract g hg B C H)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hA : Minimal.Realization.OperatorContract B W A)
    (hAJ : ∀ x y, (x, y) ∈ A.graph →
      (CanonicalMinimalHodgeJOriginal.J0 g hg x,
        CanonicalMinimalHodgeJOriginal.J0 g hg y) ∈ A.graph) :
    ∀ x h, (x, h) ∈ (transportedOperator T
        (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
        hN.2.2.1 A hAJ).graph ↔ ComplexWeakGraph g B P x h := by
  let J := (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
  let Ac := transportedOperator T J hN.2.2.1 A hAJ
  have hweak : ∀ x h, ComplexWeakGraph g B P (T x) (T h) ↔
      ∃ u : graphDomain B, realize B u = x ∧ ∀ v, energy B u v = ⟪h, realize B v⟫_ℝ := by
    intro x h
    exact heat_context_app% complexWeakGraph_iff
  exact heat_checked_app% relation_transport_surjective [
    (CovectorL2 g), (QL2 g), (fun f => T f), T.surjective,
    (fun f a => (f, a) ∈ A.graph),
    (fun f a => ∃ u : graphDomain B, realize B u = f ∧
      ∀ v, energy B u v = ⟪a, realize B v⟫_ℝ),
    (fun x h => (x, h) ∈ Ac.graph), (ComplexWeakGraph g B P),
    (transportedOperator_graph_iff T J hN.2.2.1 A hAJ),
    hA.2.2.2.2.2.2.1, hweak]

open Lean Elab Term Meta in
/-- Extract only the unchanged extra physical clauses of the supplied core identity.
This builds a predicate expression, never proof evidence. -/
elab "heat_compact_extra% " h:term : term => do
  let h ← elabTerm h none
  let ht ← whnf (← inferType h)
  let .forallE a da ex bi := ht | throwError "expected the actual core family"
  unless ex.isAppOf ``Exists do throwError "expected actual core witness"
  let .lam b db cb bj := ex.getAppArgs[1]! | throwError "expected witness predicate"
  unless cb.isAppOf ``And do throwError "expected physical identity"
  let rest := cb.getAppArgs[1]!
  unless rest.isAppOf ``And do throwError "expected graph and physical test clauses"
  return .lam a da (.lam b db rest.getAppArgs[1]! bj) bi

/-- Every actual compact core has the original Hodge-sign graph witness. -/
theorem operator_compact_graph
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hAJ : ∀ x y, (x, y) ∈ A.graph →
      (CanonicalMinimalHodgeJOriginal.J0 g hg x,
        CanonicalMinimalHodgeJOriginal.J0 g hg y) ∈ A.graph)
    (hcompact : Minimal.Realization.PhysicalCompactIdentification B A) :
    ∀ α : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M),
      ∃ γ : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M),
        (∀ x, asCovector γ.val x = -(hodgeHeat g α.val x)) ∧
        (F (oneL2 B α), F (oneL2 B γ)) ∈ (transportedOperator T
        (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
        hN.2.2.1 A hAJ).graph := by
  let J := (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
  let Ac := transportedOperator T J hN.2.2.1 A hAJ
  exact heat_checked_app% core_relation_transport [
    ↥(CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)), (CovectorL2 g), (QL2 g),
    (fun f => F f), (fun α => oneL2 B α),
    (fun α γ : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) =>
      ∀ x, asCovector γ.val x = -(hodgeHeat g α.val x)),
    (heat_compact_extra% hcompact), (fun f a => (f, a) ∈ A.graph),
    (fun x h => (x, h) ∈ Ac.graph),
    (transportedOperator_physical_graph_iff T F hN.1 J hN.2.2.1 A hAJ), hcompact]

variable [CompleteSpace (QL2 g)]

/-- The actual transported positive operator satisfies every original physical graph law. -/
theorem operator_laws_of_real
    (hD : CanonicalMinimalHodgeJOriginal.DomainContract g hg B C H)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hA : Minimal.Realization.OperatorContract B W A)
    (hAJ : ∀ x y, (x, y) ∈ A.graph →
      (CanonicalMinimalHodgeJOriginal.J0 g hg x,
        CanonicalMinimalHodgeJOriginal.J0 g hg y) ∈ A.graph)
    (hcompact : Minimal.Realization.PhysicalCompactIdentification B A) :
    OperatorLaws g F B P A (transportedOperator T
        (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
        hN.2.2.1 A hAJ) := by
  let J := (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
  let Ac := transportedOperator T J hN.2.2.1 A hAJ
  have hgraph := heat_context_app% operator_weak_graph
  have hu : ∀ A' : QL2 g →ₗ.[ℂ] QL2 g,
      (∀ x h, (x, h) ∈ A'.graph ↔ ComplexWeakGraph g B P x h) → A' = Ac := by
    intro A' hA'
    apply LinearPMap.eq_of_eq_graph
    ext p
    exact (hA' p.1 p.2).trans (hgraph p.1 p.2).symm
  exact heat_operator_and%[
    (transportedOperator_physical_graph_iff T F hN.1 J hN.2.2.1 A hAJ), hgraph,
    (transportedOperator_dense T J hN.2.2.1 A hAJ hA.2.2.1),
    (transportedOperator_closed T J hN.2.2.1 A hAJ hA.2.2.2.2.1),
    (transportedOperator_selfAdjoint T J hN.2.2.1 A hAJ hA.2.2.2.1),
    (transportedOperator_nonnegative T J hN.2.2.1 A hAJ hA.2.2.2.2.2.1),
    (operator_compact_graph g hg B H F K P T V hN A hAJ hcompact), hu]
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
