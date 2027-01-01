/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofNormalizationAssembly
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofOperator
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofResolvent
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofHeat

/-! Whole physical heat construction from the original normalized real realization.
Normalize the actual physical maps on their existing real structures. In particular,
we do not replace the inherited real graph module by an unproved scalar restriction. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
universe uE uM

open Lean Elab Term Meta in
/-- Build an ordinary fully explicit application with its actual type universes. -/
def heatLiteralApply (name : Name) (args : Array Expr) : TermElabM Expr := do
  let fn ← mkConstWithFreshMVarLevels name
  let mut ft ← inferType fn
  for a in args do
    if !ft.isForall then ft ← whnf ft
    let .forallE _ domain body _ := ft | throwError "expected function binder"
    if domain.isSort then
      unless ← isDefEq domain (← inferType a) do throwError "universe mismatch"
    ft := body.instantiate1 a
  return mkAppN (← instantiateMVars fn) args

open Lean Elab Term Meta in
/-- Read the exact named local dictionary or datum; no instance is synthesized. -/
def heatLiteralLocals (names : Array Name) : TermElabM (Array Expr) :=
  names.mapM fun n => do
    let mut value : Option Expr := none
    for d in ← getLCtx do
      if d.userName == n then value := some d.toExpr
    match value with
    | some v => return v
    | none => throwError "missing literal local {n}"

open Lean in
/-- Build the literal constant-true continuation on an already checked function domain,
preserving its dependent binder types without new instance synthesis. -/
def heatTrueLambda : Expr → Expr
  | .forallE n d b bi => .lam n d (heatTrueLambda b) bi
  | _ => mkConst ``True

open Lean Elab Term Meta in
/-- The unchanged original heat predicate with literal dictionaries and a true continuation. -/
elab "heat_true_target%" : term => do
  let args ← heatLiteralLocals #[`E, `eN, `eC, `eF, `M, `mT, `mC, `mI, `mH,
    `mS, `g, `hg, `qN, `qI, `F, `B, `H, `gI, `K, `P]
  let fn ← heatLiteralApply ``withHeatWitnesses args
  let .forallE _ domain _ _ ← inferType fn | throwError "expected heat continuation"
  let tail := heatTrueLambda domain
  return mkApp fn tail

open Lean Elab Term Meta in
/-- The literal original graph-witness predicate, with its full original heat continuation. -/
elab "heat_graph_target%" : term => do
  let base ← heatLiteralLocals #[`E, `eN, `eC, `eF, `M, `mT, `mC, `mI, `mH, `mS]
  let data ← heatLiteralLocals #[`g, `hg, `qN, `qI, `Ar, `Rr, `Q, `F]
  let graphFn ← heatLiteralApply ``withGraphWitnesses
    (base ++ #[data[0]!, data[2]!, data[3]!])
  let .forallE _ domain _ _ ← inferType graphFn | throwError "expected graph continuation"
  let tail ← forallTelescopeReducing domain fun xs _ => do
    unless xs.size == 6 do throwError "expected all six original graph witnesses"
    let heatFn ← heatLiteralApply ``withHeatWitnesses
      (base ++ data.extract 0 4 ++ #[data[7]!, xs[0]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!])
    let .forallE _ hd _ _ ← inferType heatFn | throwError "expected heat continuation"
    let ht := heatTrueLambda hd
    let laws ← heatLiteralApply ``withGraphLaws (base ++ data ++ xs ++ #[mkApp heatFn ht])
    mkLambdaFVars xs laws
  return mkApp graphFn tail

open Lean Elab Term Meta in
/-- Assemble the original nested existential/conjunction with ordinary constructors.
Every supplied witness and proof is retained and the full term is kernel checked. -/
elab "heat_witness_intro%[" xs:term,* "]" : term <= expectedType => do
  let values ← xs.getElems.mapM fun x => elabTerm x none
  unless values.size > 0 do throwError "expected actual witnesses"
  let mut target := expectedType
  let mut frames : Array (Bool × List Level × Array Expr) := #[]
  for i in [:values.size - 1] do
    target ← whnf target
    let .const name levels := target.getAppFn | throwError "expected original constructor"
    let args := target.getAppArgs
    if name == ``Exists then
      frames := frames.push (true, levels, #[args[0]!, args[1]!, values[i]!])
      target := args[1]!.beta #[values[i]!]
    else if name == ``And then
      frames := frames.push (false, levels, #[args[0]!, args[1]!, values[i]!])
      target := args[1]!
    else throwError "expected original Exists or And, found {name}"
  let mut proof := values[values.size - 1]!
  for i in (List.range frames.size).reverse do
    let (isExists, levels, args) := frames[i]!
    proof := mkAppN (mkConst (if isExists then ``Exists.intro else ``And.intro) levels)
      (args.push proof)
  return proof

open Lean Elab Term Meta in
/-- Introduce an already checked explicit telescope without reconstructing its dependent
binder types. The resulting lambda is an ordinary kernel-checked proof term. -/
partial def heatLiteralIntro (type : Expr) (names : List Name) (body : Syntax) :
    TermElabM Expr := do
  match type, names with
  | .letE _ _ value rest _, _ => heatLiteralIntro (rest.instantiate1 value) names body
  | .forallE _ domain rest bi, n :: ns =>
    withLocalDecl n bi domain fun x => do
      let value ← heatLiteralIntro (rest.instantiate1 x) ns body
      mkLambdaFVars #[x] value
  | _, [] => elabTerm body (some type)
  | _, _ => throwError "expected the complete literal telescope"

open Lean Elab Term Meta in
/-- Use the exact body of the checked normalized statement, preserving every binder. -/
elab "heat_literal_intro%[" ns:ident,* "] " body:term : term <= expectedType => do
  let type ← unfoldDefinition expectedType
  heatLiteralIntro type (ns.getElems.toList.map Syntax.getId) body

open Lean Elab Term Meta in
/-- Reuse the literal checked local binder types in the internal input telescope. This
constructs an ordinary forall expression and introduces no new proposition or evidence. -/
elab "heat_normalized_statement% " target:term : term => do
  let xs ← heatLiteralLocals #[`qComplete, `T, `V, `hN, `W, `A, `S, `U,
    `hA, `hR, `hHeat, `hAction]
  let target ← elabTerm target none
  let type ← mkForallFVars xs target
  let rec explicit (n : Nat) (e : Expr) : Expr :=
    match n, e with
    | n + 1, .forallE name domain body _ =>
      .forallE name domain (explicit n body) .default
    | _, _ => e
  return explicit xs.size type

open Lean Elab Term Meta in
/-- Read an existing checked declaration's named binder type with literal context
arguments; all type universes and final proof applications remain kernel checked. -/
elab "heat_bound_type% " f:ident " [" field:ident "]" : term => do
  let fn ← elabTerm (← `(@$f)) none
  let mut ft ← inferType fn
  while ft.isForall do
    let .forallE n domain body _ := ft | throwError "expected binder"
    if n == field.getId then return ← instantiateMVars domain
    let xs ← heatLiteralLocals #[n]
    let a := xs[0]!
    if domain.isSort then
      unless ← isDefEq domain (← inferType a) do throwError "type universe mismatch"
    ft := body.instantiate1 a
  throwError "checked binder not found"

section RealCommutation
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance realCommutationManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
variable (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
variable (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
  CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
variable (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
variable (W : Minimal.Realization.FormResolvents B)
variable (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
variable (S : BoundedC0Semigroup (CovectorL2 g))
variable (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
variable (hA : Minimal.Realization.OperatorContract B W A)
variable (hR : Minimal.Realization.ResolventContract B W A)
variable (hHeat : Minimal.Realization.HeatContract B W A S U)
variable (hAction : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)

include hR hAction in
/-- The actual variational lift commutes with the given geometric J action. -/
theorem real_W_commutation : ∀ (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g),
    W r (CanonicalMinimalHodgeJOriginal.J0 g hg f) = H (W r f) := by
  have hs := hAction.2.2.2.1.1
  have hc := heat_checked_app% hs [W, hR.1]
  exact fun r f => (hc r f).1.symm

include hR hAction in
/-- The actual real mass resolvent commutes with geometric J. -/
theorem real_R_commutation : ∀ (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g),
    Minimal.Realization.resolvent B W r (CanonicalMinimalHodgeJOriginal.J0 g hg f) =
      CanonicalMinimalHodgeJOriginal.J0 g hg (Minimal.Realization.resolvent B W r f) := by
  have hs := hAction.2.2.2.1.1
  have hc := heat_checked_app% hs [W, hR.1]
  exact fun r f => (hc r f).2.symm

include hA hAction in
/-- The actual closed real generator graph is J invariant. -/
theorem real_A_commutation : ∀ (x h : CovectorL2 g), (x, h) ∈ A.graph →
    (CanonicalMinimalHodgeJOriginal.J0 g hg x,
      CanonicalMinimalHodgeJOriginal.J0 g hg h) ∈ A.graph := by
  have hs := hAction.2.2.2.1.2
  have hc := heat_checked_app% hs [W, A, hA]
  exact fun x h hh => (hc.1 x h).mp hh

include hR hHeat hAction in
/-- The actual nonnegative-time real heat commutes with geometric J. -/
theorem real_S_commutation : ∀ (t : ℝ) (f : CovectorL2 g), 0 ≤ t →
    S t (CanonicalMinimalHodgeJOriginal.J0 g hg f) =
      CanonicalMinimalHodgeJOriginal.J0 g hg (S t f) := by
  have hs := hAction.2.2.2.2
  have hc := heat_checked_app% hs [W, A, S, U, hR, hHeat]
  exact fun t f ht => (hc.1 t f ht).symm

include hR hHeat hAction in
/-- The actual positive-time joint-domain heat lift commutes with geometric J. -/
theorem real_U_commutation : ∀ (t : ℝ) (f : CovectorL2 g), 0 < t →
    U t (CanonicalMinimalHodgeJOriginal.J0 g hg f) = H (U t f) := by
  have hs := hAction.2.2.2.2
  have hc := heat_checked_app% hs [W, A, S, U, hR, hHeat]
  exact fun t f ht => (hc.2 t f ht).symm


variable [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance inputRealPhysicalSpace : NormedSpace ℝ (QL2 g) :=
  NormedSpace.restrictScalars ℝ ℂ _
variable (F : PhysicalMap g)
variable (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B)
variable (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
variable [gI : InnerProductSpace ℂ (complexGraphDomain B)]
variable (P : complexGraphDomain B →L[ℂ] QL2 g)
variable (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g)
variable (hN : heat_checked_app% NormalizationLaws [E, eN, eC, eF, M,
  mT, mC, mI, mH, mS, g, hg, qN, qI, F, B, H, gI, K, P, T, V])
variable [qComplete : CompleteSpace (QL2 g)]

omit qComplete in
/-- The exact normalized inputs and original conclusion, using the native real data types
before introducing independent complex quotient instances. -/
def normalizedConstructionStatement : Prop :=
  heat_normalized_statement% heat_true_target%

end RealCommutation

section Geometry
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance constructionRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance constructionRealPhysicalSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] : NormedSpace ℝ (QL2 g) :=
  NormedSpace.restrictScalars ℝ ℂ _

/-- The real normed-space structure inherited by the actual closed joint graph, selected
before introducing its independently produced complex inner product. -/
abbrev constructionGraphRealSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g) :
    NormedSpace ℝ (complexGraphDomain B) := inferInstance

/-- The inherited physical structure selected before the complex dictionary is introduced. -/
abbrev constructionXNorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    NormedAddCommGroup (CovectorL2 g) := inferInstance

/-- The inherited physical structure selected before the complex dictionary is introduced. -/
abbrev constructionXReal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    NormedSpace ℝ (CovectorL2 g) := inferInstance

/-- The inherited physical structure selected before the complex dictionary is introduced. -/
abbrev constructionZNorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g) :
    NormedAddCommGroup (graphDomain B) := inferInstance

/-- The inherited physical structure selected before the complex dictionary is introduced. -/
abbrev constructionZReal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g) :
    NormedSpace ℝ (graphDomain B) := inferInstance

/-- The inherited physical structure selected before the complex dictionary is introduced. -/
abbrev constructionVNorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g) :
    NormedAddCommGroup (complexGraphDomain B) := inferInstance


variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g)
  [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
  (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ QL2 g) (F : PhysicalMap g)
  (hF : L2Laws g hg Q F)

variable (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  [gI : InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g) (hG : GraphLaws g F B C H K P)



include C hG in
/-- Produce the entire original heat witness from its actual normalized real inputs. -/
theorem normalized_implementation : heat_context_app% normalizedConstructionStatement :=
  heat_literal_intro%[qComplete, T, V, hN, W, A, S, U, hA, hR, hHeat, hAction] by
  let := qComplete
  let J := (CanonicalMinimalHodgeJOriginal.J0 g hg).toContinuousLinearEquiv.toContinuousLinearMap
  let Hm := H.toContinuousLinearEquiv.toContinuousLinearMap
  have hY : ∀ (r : ℝ) (y : QL2 g), (r : ℂ) • y = r • y := Complex.coe_smul
  have hVreal := hG.2.2.2.1
  have hWJ := heat_context_app% real_W_commutation
  have hRJ := heat_context_app% real_R_commutation
  have hAJ := heat_context_app% real_A_commutation
  have hSJ := heat_context_app% real_S_commutation
  have hUJ := heat_context_app% real_U_commutation
  let xn := constructionXNorm g
  let xr := constructionXReal g
  let yr : NormedSpace ℝ (QL2 g) := inferInstance
  let yc := qI.toNormedSpace
  let zn := constructionZNorm g B
  let zr := constructionZReal g B
  let vn := constructionVNorm g B
  let vr := constructionGraphRealSpace g B
  let vc := gI.toNormedSpace
  let Rc := fun (r : Minimal.Realization.PositiveShift) =>
    heat_checked_app% complexTransportBetween [(CovectorL2 g), (QL2 g), (CovectorL2 g), (QL2 g),
        xn, xr, xn, xr, qN, yr, yc, qN, yr, yc,
      T, T, J, J, hY, hY, hN.2.2.1, hN.2.2.1,
      (Minimal.Realization.resolvent B W r), (hRJ r)]
  let Wc := fun (r : Minimal.Realization.PositiveShift) =>
    heat_checked_app% complexTransportBetween [(CovectorL2 g), (QL2 g), ↥(graphDomain B),
        ↥(complexGraphDomain B), xn, xr, zn, zr, qN, yr, yc, vn, vr, vc,
      T, V, J, Hm, hY, hVreal, hN.2.2.1, hN.2.2.2.1, (W r), (hWJ r)]
  let Ac := heat_checked_app% transportedOperator [(CovectorL2 g), (QL2 g), xn, xr, qN, yc, T,
      J, hN.2.2.1, A, hAJ]
  let Sc := heat_checked_app% complexHeat [(CovectorL2 g), (QL2 g), xn, xr, qN, yr, yc, T, J,
      hY, hN.2.2.1, S, hSJ]
  let Uc := heat_checked_app% complexHeatLift [(CovectorL2 g), (QL2 g), ↥(graphDomain B),
      ↥(complexGraphDomain B), xn, xr, zn, zr, qN, yr, yc, vn, vr, vc,
    T, V, J, Hm, hY, hVreal, hN.2.2.1, hN.2.2.2.1, U, hUJ]
  let S0 := heat_checked_app% nonnegativeSemigroup [(CovectorL2 g), xn, xr, S]
  let SB := heat_checked_app% isometricSemigroup [(CovectorL2 g), (QL2 g), xn, xr, qN, yr, T, S0]
  have hRc := fun (r : Minimal.Realization.PositiveShift) =>
    heat_checked_app% complexTransportBetween_apply [(CovectorL2 g), (QL2 g), (CovectorL2 g),
        (QL2 g), xn, xr, xn, xr, qN, yr, yc, qN, yr, yc,
      T, T, J, J, hY, hY, hN.2.2.1, hN.2.2.1,
      (Minimal.Realization.resolvent B W r), (hRJ r)]
  have hWc := fun (r : Minimal.Realization.PositiveShift) =>
    heat_checked_app% complexTransportBetween_apply [(CovectorL2 g), (QL2 g), ↥(graphDomain B),
        ↥(complexGraphDomain B), xn, xr, zn, zr, qN, yr, yc, vn, vr, vc,
      T, V, J, Hm, hY, hVreal, hN.2.2.1, hN.2.2.2.1, (W r), (hWJ r)]
  have hgA := heat_checked_app% transportedOperator_graph_iff [(CovectorL2 g), (QL2 g), xn, xr,
      qN, yc,
    T, J, hN.2.2.1, A, hAJ]
  have hSc := fun (t : ℝ) (f : CovectorL2 g) (ht : 0 ≤ t) =>
    heat_checked_app% complexHeat_apply [(CovectorL2 g), (QL2 g), xn, xr, qN, yr, yc,
      T, J, hY, hN.2.2.1, S, hSJ, t, ht, f]
  have hUc := fun (t : ℝ) (f : CovectorL2 g) (ht : 0 < t) =>
    heat_checked_app% complexHeatLift_apply [(CovectorL2 g), (QL2 g), ↥(graphDomain B),
        ↥(complexGraphDomain B), xn, xr, zn, zr, qN, yr, yc, vn, vr, vc,
      T, V, J, Hm, hY, hVreal, hN.2.2.1, hN.2.2.2.1, U, hUJ, t, ht, f]
  have hSB := heat_checked_app% complexHeat_real_semigroup [(CovectorL2 g), (QL2 g), xn, xr, qN,
      yr, yc,
    T, J, hY, hN.2.2.1, S, hSJ]
  have hD := hAction.2.1
  have hcompact := hHeat.2.2.2.2.2.2.2.2.2.2.1
  have hop0 := heat_context_app% operator_laws_of_real
  have hOp := heat_checked_app% hop0 [qComplete, hD, W, A, hA, hAJ, hcompact]
  have hV := hVreal
  have hcommR := fun (r : Minimal.Realization.PositiveShift) (f : CovectorL2 g) =>
    (hRJ r f).symm
  have hRes := heat_context_app% resolvent_laws_of_normalized
  have hHL := heat_context_app% heat_laws_of_normalized
  have hTrans := And.intro hN (And.intro hOp (And.intro hRes hHL))
  exact heat_witness_intro%[qComplete, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB,
    hA, hR, hHeat, hTrans, True.intro]


include Q C hF hG in
/-- Construct the whole actual heat family from the same physical form, its proved canonical
J action, and Air's literal realization theorem. Every normalized map is constructed here. -/
theorem heat_witnesses_of_real
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (hA : Minimal.Realization.OperatorContract B W A)
    (hR : Minimal.Realization.ResolventContract B W A)
    (hHeat : Minimal.Realization.HeatContract B W A S U)
    (hAction : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H) :
    heat_true_target% := by
  let qComplete : CompleteSpace (QL2 g) := hF.1
  obtain ⟨T, V, hN⟩ := heat_context_app% normalization_exists
  have hImpl := heat_context_app% normalized_implementation
  exact heat_checked_app% hImpl [qComplete, T, V, hN, W, A, S, U, hA, hR, hHeat, hAction]

include Q C hF hG in
/-- The actual Air theorem supplies the real witnesses before their complex transport. -/
theorem heat_witnesses_from_actual_data
    (hAir : Minimal.Realization.NativeFromGraph g)
    (hData : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hAction : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H) :
    heat_true_target% := by
  have hr := heat_checked_app% hAir [B, hData.1, hData.2.2.1, hData.2.2.2]
  obtain ⟨W, A, S, U, hA, hR, hHeat⟩ := hr
  exact heat_context_app% heat_witnesses_of_real

end Geometry
section Family
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance familyRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)

/-- Universal transport for every supplied copy of the SAME actual quotient and minimal graph. -/
theorem universal_transport : UniversalTransport g hg := by
  intro hAir qN
  let := qN
  intro qI
  let := qI
  intro Ar Rr Q F hL B C H hData hAction gI
  let := gI
  intro K P hG
  have hF := hL.2.1
  exact heat_context_app% heat_witnesses_from_actual_data

/-- Build the heat witnesses on every fixed actual quotient realization. -/
theorem heat_graph_from_realization
    [qN : NormedAddCommGroup (QL2 g)] [qI : InnerProductSpace ℂ (QL2 g)]
    (Ar : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (Rr : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ QL2 g) (F : PhysicalMap g)
    (hFiber : FiberContract g) (hL : RealizationLaws g hg Ar Rr Q F)
    (hAir : Minimal.Realization.NativeFromGraph g) :
    heat_graph_target% := by
  obtain ⟨B, C, H, hData, hAction⟩ := hL.2.2.2
  have hmake := hL.2.2.1
  obtain ⟨gI, K, P, hG⟩ := heat_checked_app% hmake [B, C, H, hData, hAction]
  let := gI
  have hF := hL.2.1
  have hHeat := heat_context_app% heat_witnesses_from_actual_data
  exact heat_witness_intro%[B, C, H, gI, K, P, hFiber, hL, hData, hAction, hG, hHeat]

/-- The entire native existence family uses the exact upstream quotient witnesses and
produces all heat objects on their original carriers. -/
theorem native_contract : CanonicalComplexCovectorHeatOriginal.NativeContract g hg := by
  intro hNative hAir
  obtain ⟨qN, qI, Ar, Rr, Q, F, hL⟩ := hNative.2
  let := qN
  let := qI
  have hFiber := hNative.1
  have hGraph := heat_context_app% heat_graph_from_realization
  exact heat_witness_intro%[hg, qN, qI, Ar, Rr, Q, F, hGraph]
end Family

/-- The full original geometric family, including zero dimension and Empty. -/
theorem geometric_family : CanonicalComplexCovectorHeatOriginal.GeometricFamily.{uE, uM} := by
  intro E eN eC eF M mT mC mI mH mS g hg
  exact ⟨universal_transport g hg, native_contract g hg⟩
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
