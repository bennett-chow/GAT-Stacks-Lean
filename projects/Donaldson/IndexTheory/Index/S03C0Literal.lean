import IndexTheory.Index.S03C0Full
import IndexTheory.Index.LiteralSWInputsSplitZero
import IndexTheory.Geometry.EulerDensity4
import Mathlib.Tactic.Linter

/-!
# S03 C⁰: the bound on the literal S03 fibres

`LiteralSWInputsSplitZero.literalS03Zero (geometry)` is
`∀ η, ∃ R, 0 ≤ R ∧ ∀ x, G x = 0 → f1 x = η → ‖coefficient‖ ≤ R` with the literal maps `G`
(Codex's named Dirac map on the Coulomb slice `K4 × H4⁺`) and `f1` (the curvature parameter map
`q(ψ) - F⁺_A`), at background `β = 0` and base spinor `u = 0`. This file generates, for every
literal geometry (the 34 parameters of `literalS03Zero`):

* `literalS03C0 (geometry) : Prop` — the C⁰ bound on the same fibres:
  `∀ η, ∃ B, 0 ≤ B ∧ ∀ x, G x = 0 → f1 x = η → S03Sup.supH4 I g ρ a b ha hb x.2 ≤ B`,
  where `η`, `x`, `G x = 0` and `f1 x = η` are literally the binders and hypotheses of
  `literalS03Zero` (read off its value), and `x.2 : H4⁺` is the spinor;
* `literalS03C0_of_maxPoint (geometry) : MaxPointInput C g q → literalS03C0 (geometry)`,
  proved by restricting `S03C0.full_sup_bound` to the Coulomb slice (`literal_restrict`); the kernel
  checks that the literal `G`, `f1` are the restrictions of `namedDirac`, `namedResidual`.

`AllS03C0` quantifies `literalS03C0` over every closed simply connected smooth 4-manifold and every
literal geometry, in the shape of `FiveInputsHeadline.S03ZeroInput`;
`allS03C0_of_allMaxPointInput : AllMaxPointInput → AllS03C0`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.S03C0

/-- Restriction of a full-field bound to an affine slice `(0 + j κ, 0 + ψ)`. -/
theorem literal_restrict {A E P F R : Type*} [Add A] [Zero A] [Add E] [Zero E] [Zero F]
    (d : A × E → F) (f : A × E → R) (j : P → A) (supP : E → ℝ)
    {fa : A → A → E → R}
    (h : ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ a ψ, d (a, ψ) = 0 → f (a, ψ) = η → supP ψ ≤ B)
    (hf : ∀ b a s, f (b + a, s) = fa b a s) (hz : ∀ s : E, 0 + s = s) :
    ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : P × E,
      d (0 + j x.1, 0 + x.2) = 0 → fa 0 (j x.1) (0 + x.2) = η → supP x.2 ≤ B := by
  intro η
  obtain ⟨B, hB, hb⟩ := h η
  refine ⟨B, hB, fun x hD hF => ?_⟩
  have := hb _ _ hD ((hf _ _ _).trans hF)
  rwa [hz] at this

open Lean Meta Elab Command

/-- Apply constant `c` to arguments chosen by binder name (`m`), synthesized instances, and then
`extra` in order, stopping at the first binder that is neither named nor covered by `extra`.
Universe levels are fixed by unifying the sorts of type binders. -/
private def applyByNames (c : Name) (m : Name → Option Expr) (extra : Array Expr) :
    MetaM Expr := do
  let info ← getConstInfo c
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut e := mkConst c lvls
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  let mut k := 0
  while ty.isForall do
    let .forallE nm d b bi := ty | throwError "unreachable"
    let v? ← if bi.isInstImplicit then pure (some (← synthInstance (← instantiateMVars d))) else
      match m nm with
      | some v => do
          if d.isSort then
            unless ← isDefEq d (← inferType v) do throwError "Universe mismatch at {nm}"
          pure (some v)
      | none =>
          if k < extra.size then do
            k := k + 1
            pure (some extra[k-1]!)
          else pure none
    let some v := v? | break
    e := mkApp e v
    ty := b.instantiate1 v
  unless k == extra.size do throwError "Unused arguments for {c}"
  instantiateMVars e

/-- Generate `literalS03C0` and `literalS03C0_of_maxPoint`. -/
elab "define_c0_literal" : command => liftTermElabM do
  let lit ← getConstInfo ``LiteralSWInputsSplitZero.literalS03Zero
  let levels := lit.levelParams.map Level.param
  let ns ← getCurrNamespace
  let (stmtVal, thmType, thmVal) ← forallTelescope lit.type fun params _ => do
    let body := (lit.value!.instantiateLevelParams lit.levelParams levels).beta params
    let mut names : Std.HashMap Name Expr := {}
    for x in params do
      names := names.insert (← x.fvarId!.getUserName) x
    let same : Name → Option Expr := fun nm => names[nm]?
    let hmaxTy ← applyByNames ``MaxPointInput same #[]
    withLocalDeclD `hmax hmaxTy fun hmax => do
    let h ← applyByNames ``full_sup_bound same #[hmax]
    let d ← applyByNames ``namedDirac same #[]
    let f ← applyByNames ``namedResidual same #[]
    let hf ← applyByNames ``CompletedSWSpinorBound4.curvatureResidualH3_add same #[]
    -- the sup functional, read off the conclusion of `full_sup_bound`
    let supP ← forallBoundedTelescope (← inferType h) (some 1) fun _ ex => do
      lambdaTelescope (ex.getArg! 1) fun _ conj => do
        forallTelescope (conj.getArg! 1) fun _ concl => do
          unless concl.isAppOfArity ``LE.le 4 do throwError "Expected `supH4 ψ ≤ B`"
          return (concl.getArg! 2).appFn!
    -- the literal S03 conjunct: ∀ η, ∃ R, ∃ (_ : 0 ≤ R), ∀ x, G x = 0 → f1 x = η → ‖·‖ ≤ R
    let r : Expr × Expr ← forallBoundedTelescope body (some 1) fun etas ex => do
      let η := etas[0]!
      unless ex.isAppOfArity ``Exists 2 do throwError "S03: expected ∃ R"
      lambdaTelescope (ex.getArg! 1) fun _ ex2 => do
        unless ex2.isAppOfArity ``Exists 2 do throwError "S03: expected ∃ (_ : 0 ≤ R)"
        lambdaTelescope (ex2.getArg! 1) fun _ inn => do
          forallBoundedTelescope inn (some 3) fun zs _ => do
            unless zs.size == 3 do throwError "S03: expected x, G x = 0, f1 x = η"
            let x := zs[0]!
            let hGty ← inferType zs[1]!
            let hFty ← inferType zs[2]!
            let X ← whnfR (← inferType x)
            unless X.isAppOfArity ``Prod 2 do throwError "S03: expected a product carrier"
            let E := X.getArg! 1
            -- the affine Coulomb inclusion `r` of the literal Dirac map `A (β + r x.1) (u + x.2)`
            let gx := (hGty.getArg! 1).headBeta
            let some addB := gx.find? fun e =>
                e.isAppOfArity ``HAdd.hAdd 6 && !(e.getArg! 0 == E)
              | throwError "S03: expected the coefficient sum `β + r x.1`"
            let j := (addB.getArg! 5).appFn!
            -- `0 + s = s` on the spinor carrier
            let azc ← synthInstance (← mkAppM ``AddZeroClass #[E])
            let hz ← withLocalDeclD `s E fun s => do
              mkLambdaFVars #[s] (← mkAppOptM ``zero_add #[E, azc, s])
            let pf ← kernelAppExprs ``literal_restrict #[d, f, j, supP, h, hf, hz]
            let xsnd ← mkAppM ``Prod.snd #[x]
            let mkStmt (B : Expr) : MetaM Expr := do
              let le ← mkAppM ``LE.le #[mkApp supP xsnd, B]
              mkForallFVars #[x] (← mkArrow hGty (← mkArrow hFty le))
            let stmt ← withLocalDeclD `B (mkConst ``Real) fun B => do
              let nonneg ← mkAppM ``LE.le #[(← mkAppOptM ``OfNat.ofNat
                #[mkConst ``Real, mkRawNatLit 0, none]), B]
              let conj ← mkAppM ``And #[nonneg, ← mkStmt B]
              mkLambdaFVars #[B] conj
            let ex ← mkAppM ``Exists #[stmt]
            return (← mkForallFVars #[η] ex, pf)
    let (stmt, pf) := r
    let stmtVal ← mkLambdaFVars params stmt
    let named := mkAppN (mkConst (ns ++ `literalS03C0) levels) params
    let thmType ← mkForallFVars params (← mkArrow hmaxTy named)
    let thmVal ← mkLambdaFVars (params.push hmax) pf
    return (stmtVal, thmType, thmVal)
  for e in [stmtVal, thmType, thmVal] do
    if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
  let nStmt : Name := ns ++ `literalS03C0
  let nThm : Name := ns ++ `literalS03C0_of_maxPoint
  let litType := lit.type
  let lp := lit.levelParams
  let dStmt : DefinitionVal :=
    { name := nStmt, levelParams := lp, type := litType, value := stmtVal,
      hints := .regular 0, safety := .safe }
  addDecl (.defnDecl dStmt)
  let dThm : TheoremVal := { name := nThm, levelParams := lp, type := thmType, value := thmVal }
  addDecl (.thmDecl dThm)

/- `literalS03C0` and `literalS03C0_of_maxPoint`. -/
define_c0_literal

section Headline
open DifferentialGeometry Spin4
open scoped Manifold ContDiff

local notation "I₄" => 𝓘(ℝ, Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance

/-- **The S03 C⁰ bound** on the unperturbed literal SW fibres (β = 0, u = 0), for every datum, in
the quantifier shape of `FiveInputsHeadline.S03ZeroInput`. -/
def S03C0Bound : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (hm : MatchesMetricCoframes (C := C) g q)
      (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (J : Type) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
      (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
      (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
      (hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
    literalS03C0 C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- `S03C0Bound` on every closed simply connected smooth 4-manifold (the shape of
`FiveInputsHeadline.AllS03ZeroInput`). -/
def AllS03C0Bound : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S03C0Bound (M := X)

/-- **C⁰ bound from the maximum-point input.** -/
theorem allS03C0Bound_of_allMaxPointInput (h : AllMaxPointInput) : AllS03C0Bound :=
  fun X _ _ _ _ _ _ g ι C q hm hq _ _ ρ a b ha hb _ Qc _ _ σ a₀ b₀ ha₀ hb₀ =>
    literalS03C0_of_maxPoint C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀ (h X g ι C q)

end Headline

end IndexTheory.Index.S03C0
#lint- only unusedArguments simpNF checkType synTaut
