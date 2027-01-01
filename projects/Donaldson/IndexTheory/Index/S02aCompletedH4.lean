import IndexTheory.Index.S02aDenseTransfer
import IndexTheory.Index.S02aSmoothInput
import IndexTheory.Index.LiteralS02aIntake
import Mathlib.Tactic.Linter

/-!
# P8c: the smooth H4 estimate passes to Codex's completed real H4

`bound_of_smooth_input` is the abstract form: `e : A → X` with an approximating sequence for every
point (through an auxiliary family `f : S → A`), continuous maps `r, d, t, δ` out of `X` whose values
on `e a` are `r₀ a, d₀ a, t₀ a, δ₀ a`, and a smooth estimate with an error `Δ` in the shape of
`S02aSmoothInput.SmoothH4GardingInput` give `‖r x‖ ≤ K (‖d x‖ + ‖t x‖)` whenever `δ x = 0`.

The generator `define_completed_h4_garding` instantiates it at every literal geometry (the 34
parameters of `S02bLiteralFromGradient.literalS02a`), producing

  `completedH4Garding (geometry) (h : SmoothH4GardingInput …) :
    ∃ K, ∀ x : realH4Subspace, delta1 (realToH1 x) = 0 →
      ‖x.1‖ ≤ K * (‖(D x).1‖ + ‖(realToH3 x).1‖)`

with
- `X = MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀`, `e = realSmoothH4`, approximating
  sequences from `exists_original_projected_H4_sequence` (`f = Q.realPartForm`);
- `r = Subtype.val` into the complex H4 graph, `r₀ α = smoothEmbeddingH4 (Q.fromRealForm α)`
  (by definition of `realSmoothH4`);
- `d x = (D x).1` with `D` the selected completed d⁺ read off the literal `L`, `d₀ α` the smooth
  `smoothEmbeddingH3 (dPlus α)` (Codex's smooth law of `D`, `choose_spec.2.choose_spec.1.1`);
- `t x = (realToH3 x).1`, `t₀ α = smoothEmbeddingH3 (Q.fromRealForm α)` (definitional);
- `δ x = delta1 (realToH1 x)`, `δ₀ = smoothDeltaL2 Q` (`delta1_smooth`).

The smooth values `r₀, d₀, t₀, δ₀` and their normed instances are read off the value of
`SmoothH4GardingInput`, `D` off the value of `literalS02a`, and `e, f, k` and the topologies off the
type of `exists_original_projected_H4_sequence`. Codex's constants are applied to the literal
parameters by binder name; the only normed structure synthesized is that of scalar L² (the target
of `delta1`), besides the coercions of bundled maps to functions. Every term is built with
`mkAppN`; the kernel checks the identifications (the smooth laws, the agreement of the normed and
topological instances) when the declaration is added. The statement of `completedH4Garding` is too
large for the `checkType` linter, which is therefore not run on this module.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.S02aCompletedH4
open Filter Topology

/-- **P8c, abstract form.** A smooth estimate with an error vanishing on approximating sequences
passes to the zero set of `δ`, the approximating sequences coming through `f`. -/
theorem bound_of_smooth_input {S A X T R Y W Λ : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup R] [NormedAddCommGroup Y] [NormedAddCommGroup W] [NormedAddCommGroup Λ]
    (e : A → X) (f : S → A) (k : S → T) (v : X → T)
    (hseq : ∀ x, ∃ s : ℕ → S, Tendsto (fun n => k (s n)) atTop (𝓝 (v x)) ∧
      Tendsto (fun n => e (f (s n))) atTop (𝓝 x))
    (r : X → R) (d : X → Y) (t : X → W) (δ : X → Λ)
    (hr : Continuous r) (hd : Continuous d) (ht : Continuous t) (hδ : Continuous δ)
    (r₀ : A → R) (d₀ : A → Y) (t₀ : A → W) (δ₀ : A → Λ)
    (her : ∀ a, r (e a) = r₀ a) (hed : ∀ a, d (e a) = d₀ a) (het : ∀ a, t (e a) = t₀ a)
    (heδ : ∀ a, δ (e a) = δ₀ a)
    (h : ∃ (Δ : A → ℝ) (K : ℝ), (∀ a, ‖r₀ a‖ ≤ K * (‖d₀ a‖ + Δ a + ‖t₀ a‖)) ∧
      ∀ γ : ℕ → A, CauchySeq (fun n => r₀ (γ n)) →
        Tendsto (fun n => δ₀ (γ n)) atTop (𝓝 0) → Tendsto (fun n => Δ (γ n)) atTop (𝓝 0)) :
    ∃ K : ℝ, ∀ x, δ x = 0 → ‖r x‖ ≤ K * (‖d x‖ + ‖t x‖) := by
  obtain ⟨Δ, K, hK, hΔ⟩ := h
  refine S02aDenseTransfer.bound_of_vanishing_error e (fun x => ?_) r d t δ hr hd ht hδ r₀ d₀ t₀
    δ₀ her hed het heδ Δ hΔ ⟨K, hK⟩
  obtain ⟨s, -, hs⟩ := hseq x
  exact ⟨fun n => f (s n), hs⟩

open Lean Meta Elab Command

/-- Apply constant `c` to arguments chosen by binder name (`m`), synthesized instances, and then
`extra` in order, stopping at the first binder that is neither named nor covered by `extra`.
Universe levels are fixed by unifying the sorts of type binders. -/
def applyByNames (c : Name) (m : Name → Option Expr) (extra : Array Expr) :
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

/-- Apply constant `c` to `xs` positionally (all binders, implicit and instance ones included).
Universe levels are fixed by unifying the sorts of type binders; nothing else is checked here (the
kernel checks the application when the declaration is added). -/
def appPos (c : Name) (xs : Array Expr) : MetaM Expr := do
  let info ← getConstInfo c
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  for a in xs do
    let .forallE nm d b _ := ty | throwError "appPos: too many arguments for {c}"
    let d := if d.isAppOfArity ``outParam 1 then d.appArg! else d
    if d.isSort then
      unless ← isDefEq d (← inferType a) do throwError "appPos: universe mismatch at {nm} of {c}"
    ty := b.instantiate1 a
  let r ← instantiateMVars (mkAppN (mkConst c lvls) xs)
  if r.hasLevelMVar then throwError "appPos: undetermined universe levels for {c}"
  return r

/-- The domain of binder number `i` of constant `c`, instantiated with `xs` (positionally, as in
`appPos`) for the binders before it; binders beyond `xs` must be non-dependent. -/
def binderDomain (c : Name) (xs : Array Expr) (i : Nat) : MetaM Expr := do
  let info ← getConstInfo c
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  for j in [0:i] do
    let .forallE nm d b _ := ty | throwError "binderDomain: too many arguments for {c}"
    let d := if d.isAppOfArity ``outParam 1 then d.appArg! else d
    if h : j < xs.size then
      if d.isSort then
        unless ← isDefEq d (← inferType xs[j]) do
          throwError "binderDomain: universe mismatch at {nm} of {c}"
      ty := b.instantiate1 xs[j]
    else
      if b.hasLooseBVar 0 then throwError "binderDomain: binder {nm} of {c} is needed"
      ty := b.lowerLooseBVars 1 1
  let .forallE _ d _ _ := ty | throwError "binderDomain: no binder {i} for {c}"
  instantiateMVars d

/-- `ContinuousLinearMap.continuous f`, with the implicit and instance arguments read off the type
of `f`. -/
def clmContinuous (f : Expr) : MetaM Expr := do
  let fTy ← inferType f
  unless fTy.isAppOfArity ``ContinuousLinearMap 13 do
    throwError "clmContinuous: expected a continuous linear map"
  appPos ``ContinuousLinearMap.continuous (fTy.getAppArgs.push f)

/-- Whether `x` mentions one of the local variables `vs` (with a cached traversal). -/
def mentionsAny (x : Expr) (vs : Array Expr) : Bool :=
  let st := collectFVars {} x
  vs.any fun v => st.fvarSet.contains v.fvarId!

/-- The coercion of a bundled map to a function. -/
def coeFn (f : Expr) : MetaM Expr :=
  mkAppOptM ``DFunLike.coe #[none, none, none, none, f]

/-- `fun x : X => Subtype.val (F x)` for `F : X → Subtype p`, where `sub = Subtype p`. -/
def valComp (X sub F : Expr) : MetaM Expr := do
  unless sub.isAppOfArity ``Subtype 2 do throwError "valComp: expected a subtype"
  withLocalDeclD `x X fun x => do
    let v ← appPos ``Subtype.val #[sub.getArg! 0, sub.getArg! 1, mkApp F x]
    mkLambdaFVars #[x] v

/-- For the parameters `params` of `literalS02a`: the map from binder names to parameters, and the
same map renamed for Codex's constants stated with `ι` for the cover index and `J, ρ, a, b, ha, hb`
for the H4 partition. -/
def literalNames (params : Array Expr) :
    MetaM ((Name → Option Expr) × (Name → Option Expr)) := do
  let mut names : Std.HashMap Name Expr := {}
  for x in params do
    names := names.insert (← x.fvarId!.getUserName) x
  let same : Name → Option Expr := fun nm => names[nm]?
  let low : Name → Option Expr := fun nm => match nm with
    | `ι => names[`κ]? | `J => names[`J₀]? | `ρ => names[`σ]? | `a => names[`a₀]?
    | `b => names[`b₀]? | `ha => names[`ha₀]? | `hb => names[`hb₀]? | nm => names[nm]?
  return (same, low)

/-- Generate `completedH4Garding`. -/
elab "define_completed_h4_garding" : command => liftTermElabM do
  let lit ← getConstInfo ``S02bLiteralFromGradient.literalS02a
  let levels := lit.levelParams.map Level.param
  let ns ← getCurrNamespace
  let (ty, val) ← forallTelescope lit.type fun params _ => do
    let (same, low) ← literalNames params
    -- the literal `Garding L J` and the selected completed d⁺ `D` in `L = D ∘L (…)`
    let gard := (lit.value!.instantiateLevelParams lit.levelParams levels).beta params
    unless gard.isAppOfArity ``CoulombGardingBound.Garding 11 do
      throwError "Expected `Garding L J`"
    let L := gard.getArg! 9
    unless L.isAppOfArity ``ContinuousLinearMap.comp 24 do throwError "Expected `L = D ∘L _`"
    let D := L.getArg! 22
    unless D.isAppOfArity ``Exists.choose 3 do throwError "Expected the selected `D`"
    let Zt := L.getArg! 15
    -- the smooth input and its unfolded statement
    let sm ← applyByNames ``S02aSmoothInput.SmoothH4GardingInput same #[]
    let some body ← unfoldDefinition? sm | throwError "Could not unfold `SmoothH4GardingInput`"
    let body := body.headBeta
    unless body.isAppOfArity ``Exists 2 do throwError "Expected `∃ Δ K, _`"
    let A := (body.getArg! 0).bindingDomain!
    let smData ← lambdaTelescope (body.getArg! 1) fun _ b1 => do
      unless b1.isAppOfArity ``Exists 2 do throwError "Expected `∃ K, _`"
      lambdaTelescope (b1.getArg! 1) fun _ b2 => do
        unless b2.isAppOfArity ``And 2 do throwError "Expected a conjunction"
        let est ← forallTelescope (b2.getArg! 0) fun as le => do
          unless le.isAppOfArity ``LE.le 4 do throwError "Expected the smooth estimate"
          let lhs := le.getArg! 2
          let rhs := le.getArg! 3
          unless rhs.isAppOfArity ``HMul.hMul 6 do throwError "Expected `K * _`"
          let sum := rhs.getArg! 5
          unless sum.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected a sum"
          let sum1 := sum.getArg! 4
          unless sum1.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected a sum"
          let dn := sum1.getArg! 4
          let tn := sum.getArg! 5
          let part (n : Expr) : MetaM (Expr × Expr × Expr) := do
            unless n.isAppOfArity ``Norm.norm 3 do throwError "Expected a norm"
            let inst := n.getArg! 1
            unless inst.isAppOfArity ``NormedAddCommGroup.toNorm 2 do
              throwError "Expected the norm of a normed group"
            return (n.getArg! 0, inst.getArg! 1, ← mkLambdaFVars as (n.getArg! 2))
          return (← part lhs, ← part dn, ← part tn)
        let δ₀ ← forallTelescope (b2.getArg! 1) fun hs _ => do
          unless hs.size == 3 do throwError "Expected `∀ γ, _ → _ → _`"
          let h0 ← inferType hs[2]!
          unless h0.isAppOfArity ``Filter.Tendsto 5 do throwError "Expected `δ₀ γₙ → 0`"
          lambdaTelescope (h0.getArg! 2) fun _ app => do
            let f := app.appFn!
            if f.hasLooseBVars || mentionsAny f hs then
              throwError "Expected `fun n => δ₀ (γ n)`"
            return (h0.getArg! 1, f)
        return (est, δ₀)
    let (((R, nR, r₀), (Y, nY, d₀), (W, nW, t₀)), (Λ, δ₀)) := smData
    let nΛ ← synthInstance (← mkAppM ``NormedAddCommGroup #[Λ])
    -- approximating sequences
    let hseq ← applyByNames ``MetricCotangentH4Real.exists_original_projected_H4_sequence low #[]
    let seqData ← forallTelescope (← inferType hseq) fun _ ex => do
      unless ex.isAppOfArity ``Exists 2 do throwError "Expected `∃ s, _`"
      lambdaTelescope (ex.getArg! 1) fun ss conj => do
        unless conj.isAppOfArity ``And 2 do throwError "Expected a conjunction"
        let t1 := conj.getArg! 0
        let t2 := conj.getArg! 1
        unless t1.isAppOfArity ``Filter.Tendsto 5 && t2.isAppOfArity ``Filter.Tendsto 5 do
          throwError "Expected two limits"
        let n1 := t1.getArg! 4
        let n2 := t2.getArg! 4
        unless n1.isAppOfArity ``nhds 3 && n2.isAppOfArity ``nhds 3 do throwError "Expected `𝓝`"
        let k ← lambdaTelescope (t1.getArg! 2) fun _ app => pure app.appFn!
        let (e, f) ← lambdaTelescope (t2.getArg! 2) fun _ app =>
          pure (app.appFn!, app.appArg!.appFn!)
        let v := (n1.getArg! 2).appFn!
        let S := (← inferType ss[0]!).bindingBody!
        for x in [k, e, f, v, S] do
          if x.hasLooseBVars || mentionsAny x ss then
            throwError "Unexpected dependence in the approximating sequences"
        return (S, t2.getArg! 1, t1.getArg! 1, n2.getArg! 1, n1.getArg! 1, e, f, k, v)
    let (S, X, T, topX, topT, e, f, k, v) := seqData
    -- the maps `r, d, t, δ`
    -- `r = Subtype.val`, `d x = (D x).1`, `t x = (realToH3 x).1`, `δ x = delta1 (realToH1 x)`
    let r := v
    let cD ← coeFn D
    let d ← valComp X Zt cD
    let toH3 ← applyByNames ``MetricCotangentH4Real.realToH3 low #[]
    let cToH3 ← coeFn toH3
    let toH3Ty ← inferType toH3
    unless toH3Ty.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected `realToH3` bundled"
    let W' := toH3Ty.getArg! 8
    let t ← valComp X W' cToH3
    let toH1 ← applyByNames ``MetricCotangentH4Real.realToH1 low #[]
    let cToH1 ← coeFn toH1
    let delta1 ← applyByNames ``MetricCotangentCodifferentialH1.delta1 low #[]
    let cDelta1 ← coeFn delta1
    let δ ← withLocalDeclD `x X fun x => do mkLambdaFVars #[x] (mkApp cDelta1 (mkApp cToH1 x))
    let c := ``bound_of_smooth_input
    let pre := #[S, A, X, T, R, Y, W, Λ, topX, topT, nR, nY, nW, nΛ, e, f, k, v, hseq, r, d, t, δ]
    -- continuity; the topologies are those of the binders of `bound_of_smooth_input`
    let topOf (cont : Expr) : MetaM (Expr × Expr) := do
      unless cont.isAppOfArity ``Continuous 5 do throwError "Expected a continuity statement"
      return (cont.getArg! 2, cont.getArg! 3)
    let (_, topR) ← topOf (← binderDomain c pre 23)
    let (_, topY) ← topOf (← binderDomain c pre 24)
    let (_, topW) ← topOf (← binderDomain c pre 25)
    let (_, topΛ) ← topOf (← binderDomain c pre 26)
    let hr ← appPos ``continuous_subtype_val #[X.getArg! 0, topR, X.getArg! 1]
    let hd ← appPos ``Continuous.subtype_val
      #[Zt.getArg! 0, X, topY, topX, Zt.getArg! 1, cD, ← clmContinuous D]
    let ht ← appPos ``Continuous.subtype_val
      #[W'.getArg! 0, X, topW, topX, W'.getArg! 1, cToH3, ← clmContinuous toH3]
    let toH1Ty ← inferType toH1
    unless toH1Ty.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected `realToH1` bundled"
    let hδ ← appPos ``Continuous.comp
      #[X, toH1Ty.getArg! 8, Λ, topX, toH1Ty.getArg! 9, topΛ, cToH1, cDelta1,
        ← clmContinuous delta1, ← clmContinuous toH1]
    -- the smooth laws: `r, t` by definition of `realSmoothH4`, `realToH3`; `d` by the defining
    -- property of the selected `D` (`choose_spec.2.choose_spec.1.1`); `δ` by `delta1_smooth`
    let reflAt (Ty f₀ : Expr) : MetaM Expr := withLocalDeclD `a A fun a => do
      mkLambdaFVars #[a] (← appPos ``Eq.refl #[Ty, (mkApp f₀ a).headBeta])
    let her ← reflAt R r₀
    let spec ← appPos ``Exists.choose_spec #[D.getArg! 0, D.getArg! 1, D.getArg! 2]
    let hed := Expr.proj ``And 0 (Expr.proj ``And 0 spec)
    let het ← reflAt W t₀
    let heδ ← applyByNames ``MetricCotangentCodifferentialH1.delta1_smooth low #[]
    withLocalDeclD `h sm fun h => do
      let proof ← appPos c (pre ++ #[hr, hd, ht, hδ, r₀, d₀, t₀, δ₀, her, hed, het, heδ, h])
      let concl ← Core.betaReduce (← instantiateMVars (← inferType proof))
      return (← mkForallFVars (params.push h) concl, ← mkLambdaFVars (params.push h) proof)
  if ty.hasMVar || val.hasMVar || ty.hasFVar || val.hasFVar then
    throwError "Generated declaration is not closed"
  let nm := ns ++ `completedH4Garding
  addDecl (.thmDecl {name := nm, levelParams := lit.levelParams, type := ty, value := val})

/- `completedH4Garding`. -/
define_completed_h4_garding

end IndexTheory.Index.S02aCompletedH4
#lint- only unusedArguments simpNF synTaut
