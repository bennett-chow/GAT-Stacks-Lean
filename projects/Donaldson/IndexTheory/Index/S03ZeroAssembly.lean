import IndexTheory.Index.S03ZeroAbstract
import IndexTheory.Index.S03C0Literal
import IndexTheory.Index.S03EhrlingK4
import IndexTheory.Index.S03ProductsPolarized
import IndexTheory.Index.S03PeetreBounds
import IndexTheory.Index.H1CoulombBound
import IndexTheory.Index.LiteralS02aIntake
import IndexTheory.Index.SixInputsHeadline
import IndexTheory.Index.ActualSWFullH1FromGradient4
import IndexTheory.Index.SWUniformSpinorBound4
import Mathlib.Tactic.Linter

/-!
# S03Zero: the assembly

`LiteralSWInputsSplitZero.literalS03Zero (geometry)` (34 parameters) is the uniform coefficient-H4
bound on the fibres of the unperturbed literal SW maps (background `β = 0`, base spinor `u = 0`):
`∀ η, ∃ R, ∃ _ : 0 ≤ R, ∀ x : K4 × H4⁺, G x = 0 → f1 x = η → ‖0 + j x.1‖ ≤ R`.

This file generates

* `literalS03Zero_of_inputs : ∀ (34 parameters), S03C0.MaxPointInput C g q →
  LiteralS02aIntake.namedS02a (geometry) → S02bFromGradient.H1GradientClosure (geometry) →
  LiteralSWInputsSplitZero.literalS03Zero (geometry)`,

and proves the source anchor

* `allS03ZeroInput_of_inputs : S03C0.AllMaxPointInput → SixInputsHeadline.AllS02aInput →
  FiveInputsHeadline.AllS03ZeroInput`.

The proof of `literalS03Zero_of_inputs`, on the fibre over `η`:
1. **Curvature equation:** `f1 x = η` reads `B ψ ψ - (c + L x.1) = η` with `L` Codex's completed
   d⁺ on `K4`, so `‖L x.1‖ ≤ ‖B ψ ψ‖ + (‖c‖ + ‖η‖)` (`S03ZeroAbstract.dPlus_norm_le`).
2. **Quadratic term:** `‖B ψ ψ‖` is bounded linearly in the real H3 norm of the coefficient
   (`S03ZeroAbstract.spinor_chain`) from
   - the completed tame Π3 `S03Products.exists_completed_quadratic_tame_bound`,
   - the Peetre bounds `S03Products.exists_spinor_H2_bound_of_holds` and
     `S03Products.exists_spinor_H3_bound_of_holds` at solutions of the Dirac equation,
   - the C⁰ bound `S03C0.literalS03C0_of_maxPoint` (from `MaxPointInput`),
   - Codex's L² spinor bound `SWUniformSpinorBound4.positive_uniform_physical_spinor_bound` (K0),
   - Codex's H1 fibre bound
     `ActualSWFullH1FromGradient4.actual_uniform_original_full_H1_bound_of_gradient_closure` (K1).
3. **Gårding and Ehrling:** `S03Ehrling.k4_bound_of_namedS02a` and `S03Ehrling.k4_ehrling` close
   the bound (`S03ZeroAbstract.fibre_bound_final`); the norm of the literal coefficient is the K4
   norm (`S03ZeroAbstract.norm_zero_add_restrict`).

The generator reads every literal map off the value of `literalS03Zero` and applies the lemmas by
kernel-checked application (`S03C0.kernelAppExprs`); no norm on a completed carrier is synthesized.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.S03ZeroAssembly
open S03ZeroAbstract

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

/-- The coercion to a function of a bundled map. -/
private def coeFn (f : Expr) : MetaM Expr := mkAppOptM ``DFunLike.coe #[none, none, none, none, f]

/-- `0 : ℝ`. -/
private def mkReal0 : MetaM Expr := mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]

/-- `∃ (vs : ℝ), 0 ≤ vs[0] ∧ body` -/
private def mkExistsNonneg (names : List Name) (k : Array Expr → MetaM Expr) : MetaM Expr := do
  let rec go (ns : List Name) (acc : Array Expr) : MetaM Expr := do
    match ns with
    | [] =>
        let body ← k acc
        mkAppM ``And #[← mkAppM ``LE.le #[← mkReal0, acc[0]!], body]
    | n :: rest =>
        withLocalDeclD n (mkConst ``Real) fun v => do
          let innerE ← go rest (acc.push v)
          mkAppM ``Exists #[← mkLambdaFVars #[v] innerE]
  go names #[]

/-- `0 ≤ ‖v‖`, with the `SeminormedAddGroup` read off the norm instance (no synthesis). -/
private def normNonneg (n : Expr) : MetaM Expr := do
  let T := n.getArg! 0
  let i := n.getArg! 1
  let v := n.getArg! 2
  let lvl := n.getAppFn.constLevels!
  let sag ← if i.isAppOfArity ``NormedAddCommGroup.toNorm 2 then
      pure (mkAppN (mkConst ``SeminormedAddCommGroup.toSeminormedAddGroup lvl)
        #[T, mkAppN (mkConst ``NormedAddCommGroup.toSeminormedAddCommGroup lvl) #[T, i.getArg! 1]])
    else if i.isAppOfArity ``SeminormedAddCommGroup.toNorm 2 then
      pure (mkAppN (mkConst ``SeminormedAddCommGroup.toSeminormedAddGroup lvl) #[T, i.getArg! 1])
    else if i.isAppOfArity ``SeminormedAddGroup.toNorm 2 then pure (i.getArg! 1)
    else throwError "normNonneg: unexpected norm instance {i.getAppFn}"
  return mkAppN (mkConst ``norm_nonneg lvl) #[T, sag, v]

/-- Check `pr : ty` with the kernel (`Kernel.isDefEq` of the inferred type against `ty`), so that a
failing identification is reported at the input it concerns. -/
private def kernelCheckAgainst (tag : String) (pr ty : Expr) : MetaM Unit := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pr) ty with
  | .ok true => pure ()
  | .ok false => throwError "{tag}: the kernel rejects the identification"
  | .error _ => throwError "{tag}: kernel exception"

/-- Generate `literalS03Zero_of_inputs`. -/
elab "define_s03zero" : command => liftTermElabM do
  let lit ← getConstInfo ``LiteralSWInputsSplitZero.literalS03Zero
  unless lit.levelParams.isEmpty do throwError "Unexpected universe parameters"
  let k4b ← getConstInfo ``S03Ehrling.k4_bound_of_namedS02a
  let c0d ← getConstInfo ``S03C0.literalS03C0
  let nThm := (← getCurrNamespace) ++ `literalS03Zero_of_inputs
  let (thmType, thmValue) ← forallTelescope lit.type fun params _ => do
    let body := lit.value!.beta params
    let c0body := (c0d.value!.instantiateLevelParams c0d.levelParams []).beta params
    let mut names : Std.HashMap Name Expr := {}
    for x in params do
      names := names.insert (← x.fvarId!.getUserName) x
    let same : Name → Option Expr := fun nm => names[nm]?
    -- Codex's coefficient maps are stated over a cover `(ι, J, ρ, a, b, ha, hb)`: here the
    -- cotangent cover `(κ, J₀, σ, a₀, b₀, ha₀, hb₀)`.
    let low : Name → Option Expr := fun nm => match nm with
      | `ι => names[`κ]? | `J => names[`J₀]? | `ρ => names[`σ]? | `a => names[`a₀]?
      | `b => names[`b₀]? | `ha => names[`ha₀]? | `hb => names[`hb₀]? | nm => names[nm]?
    let named ← applyByNames ``LiteralS02aIntake.namedS02a same #[]
    let hgTy ← applyByNames ``S02bFromGradient.H1GradientClosure same #[]
    let hmaxTy ← applyByNames ``S03C0.MaxPointInput same #[]
    let ehr ← applyByNames ``S03Ehrling.k4_ehrling same #[]
    let ehrTy ← inferType ehr
    let normJ ← forallBoundedTelescope ehrTy (some 2) fun _ ex => do
      lambdaTelescope (ex.getArg! 1) fun _ conj => do
        forallBoundedTelescope (conj.getArg! 1) (some 1) fun vs ineq => do
          mkLambdaFVars vs (ineq.getArg! 2)
    -- Codex maps for the identification of the real H3 norm of the coefficient
    let e4 ← applyByNames ``MetricCotangentImaginaryH4.realToImaginaryH4 low #[]
    let e3 ← applyByNames ``MetricCotangentImaginaryH3.realToImaginaryH3 low #[]
    let toH3i ← applyByNames ``MetricCotangentImaginaryH4.imaginaryToH3 low #[]
    let toH3r ← applyByNames ``MetricCotangentH4Real.realToH3 low #[]
    let hcomm ← applyByNames ``MetricCotangentImaginaryH4.imaginaryToH3_mulI low #[]
    let incl ← applyByNames ``ProCoulomb4.K4Inclusion low #[]
    -- the three spinor inputs, proved for every geometry
    let prPi ← applyByNames ``S03Products.exists_completed_quadratic_tame_bound same #[]
    let prP2 ← applyByNames ``S03Products.exists_spinor_H2_bound_of_holds same #[]
    let prP3 ← applyByNames ``S03Products.exists_spinor_H3_bound_of_holds same #[]
    withLocalDeclD `hmax hmaxTy fun hmax => do
    withLocalDeclD `h2a named fun h2a => do
    let hk4 := mkAppN (mkConst k4b.name) (params.push h2a)
    let c0 := mkAppN (mkConst ``S03C0.literalS03C0_of_maxPoint) (params.push hmax)
    withLocalDeclD `hgrad hgTy fun hgrad => do
    let r : Expr × Expr ← forallBoundedTelescope body (some 1) fun etas ex => do
      let η := etas[0]!
      lambdaTelescope (ex.getArg! 1) fun _ ex2 => do
        lambdaTelescope (ex2.getArg! 1) fun _ inn => do
          forallBoundedTelescope inn (some 3) fun zs concl => do
            let x := zs[0]!
            let hG := zs[1]!
            let hF := zs[2]!
            let hGty ← inferType hG
            let hFty ← inferType hF
            let fx := (hFty.getArg! 1).headBeta
            let fa := fx.getAppArgs
            let coeff := (concl.getArg! 2).getArg! 2
            let jx := coeff.getArg! 5
            let ir := jx.getArg! 4
            let x1 := jx.appArg!
            let xTy ← whnfR (← inferType x)
            let E := xTy.getArg! 1
            let x2 ← mkAppM ``Prod.snd #[x]
            -- the curvature equation: d⁺ term
            let dp := mkAppN (mkConst ``dPlus_norm_le fx.getAppFn.constLevels!)
              ((fa.extract 0 13) ++ #[x, η, hF])
            let dpTy ← inferType dp
            let rhs := dpTy.getArg! 3
            let qx := rhs.getArg! 4
            let q ← mkLambdaFVars #[x] qx
            let κ := rhs.getArg! 5
            let hL ← mkLambdaFVars #[x, hG, hF] dp
            let c ← mkLambdaFVars #[x] coeff
            let hc ← mkLambdaFVars #[x] (mkAppN (mkConst ``norm_zero_add_restrict
              ir.getAppFn.constLevels!) (ir.getAppArgs.push x1))
            let F₁ ← mkLambdaFVars #[x] hGty
            let F₂ ← mkLambdaFVars #[x] hFty
            let π ← mkLambdaFVars #[x] x1
            let β := ((fa[11]!).getArg! 5).appArg!
            let u := fa[12]!
            let h1 := mkAppN (← applyByNames
              ``ActualSWFullH1FromGradient4.actual_uniform_original_full_H1_bound_of_gradient_closure
              same #[]) #[hgrad, β, u, η]
            -- the spinor `u + x.2` and `0 + s = s`
            let us := (qx.getArg! 2).appArg!
            let ψ' ← mkLambdaFVars #[x] us
            let ψ ← mkLambdaFVars #[x] x2
            let azc ← synthInstance (← mkAppM ``AddZeroClass #[E])
            let hψ ← mkLambdaFVars #[x] (← mkAppOptM ``zero_add #[E, azc, x2])
            -- the C⁰ bound and the sup functional
            let supP ← forallBoundedTelescope c0body (some 1) fun _ ex => do
              lambdaTelescope (ex.getArg! 1) fun _ conj => do
                forallTelescope (conj.getArg! 1) fun _ cc => return (cc.getArg! 2).appFn!
            let hC0 := mkApp c0 η
            -- spinor norms on H4 spinors, read off `toH3_norm_le` and `toH2_norm_le`
            let (S, h2, h3, hh3, Qf) : Expr × Expr × Expr × Expr × Expr ←
                withLocalDeclD `s E fun s => do
              let Ss := mkApp supP s
              let some unf ← unfoldDefinition? Ss | throwError "cannot unfold supH4"
              let t3s := unf.headBeta.appArg!
              let toH3app := t3s.getArg! 4
              let targs := toH3app.getAppArgs
              let lv := toH3app.getAppFn.constLevels!
              let n3le := mkAppN (mkConst ``HermitianSectionH4.toH3_norm_le lv) (targs.push s)
              let n3 := (← inferType n3le).getArg! 2
              let t3s' := n3.getArg! 2
              let n2le := mkAppN (mkConst ``HermitianSectionH3.toH2_norm_le lv) (targs.push t3s')
              let n2 := (← inferType n2le).getArg! 2
              let nn3 ← normNonneg n3
              let Qs := (qx.getArg! 2).replace fun e => if e == us then some s else none
              return (← mkLambdaFVars #[s] Ss, ← mkLambdaFVars #[s] n2, ← mkLambdaFVars #[s] n3,
                ← mkLambdaFVars #[s] nn3, ← mkLambdaFVars #[s] Qs)
            -- the real H3 norm of the literal coefficient, and its identification with ‖J x.1‖
            let nJ ← mkLambdaFVars #[x] (normJ.beta #[x1]).headBeta
            let hnaBody ← S03C0.kernelAppExprs ``norm_comm_zero_add
              #[e4, e3, toH3i, ← coeFn toH3r, hcomm, mkApp (← coeFn incl) x1]
            let hnaTy ← inferType hnaBody
            let hna ← mkLambdaFVars #[x] hnaBody
            -- the Dirac equation, the H1 and H3 coefficient norms, and the L² spinor norm
            let A4 ← inferType coeff
            let nd ← applyByNames ``S03C0.namedDirac same #[]
            let Fz := hGty.getArg! 0
            let zeroF := hGty.getArg! 2
            let eqLvl := (hGty.getAppFn.constLevels!)
            let D ← withLocalDeclD `p A4 fun p => withLocalDeclD `s E fun s => do
              let pr ← mkAppM ``Prod.mk #[p, s]
              mkLambdaFVars #[p, s] (mkAppN (mkConst ``Eq eqLvl) #[Fz, mkApp nd pr, zeroF])
            let hD ← mkLambdaFVars #[x, hG] hG
            let lhsN := hnaTy.getArg! 1
            let T'c := (lhsN.getArg! 2).appFn!
            let n3 ← withLocalDeclD `p A4 fun p => mkLambdaFVars #[p]
              (mkAppN (mkConst ``Norm.norm lhsN.getAppFn.constLevels!)
                #[lhsN.getArg! 0, lhsN.getArg! 1, mkApp T'c p])
            let hn3 ← withLocalDeclD `p A4 fun p => do
              mkLambdaFVars #[p] (← normNonneg (n3.beta #[p]))
            let normP ← forallBoundedTelescope ehrTy (some 2) fun _ ex => do
              lambdaTelescope (ex.getArg! 1) fun _ conj => do
                forallBoundedTelescope (conj.getArg! 1) (some 1) fun vs ineq => do
                  mkLambdaFVars vs (((ineq.getArg! 3).getArg! 5).getArg! 5)
            let nPx := (normP.beta #[x1]).headBeta
            let nP ← mkLambdaFVars #[x] nPx
            let toH1c ← coeFn (← applyByNames ``MetricCotangentH4Real.realToH1 low #[])
            let n1 ← withLocalDeclD `p A4 fun p => mkLambdaFVars #[p]
              (mkAppN (mkConst ``Norm.norm nPx.getAppFn.constLevels!)
                #[nPx.getArg! 0, nPx.getArg! 1, mkApp toH1c p])
            let hn1 ← withLocalDeclD `p A4 fun p => do
              mkLambdaFVars #[p] (← normNonneg (n1.beta #[p]))
            let azcA ← synthInstance (← mkAppM ``AddZeroClass #[A4])
            let za ← mkAppOptM ``zero_add #[A4, azcA, jx]
            let hn1P ← mkLambdaFVars #[x]
              (← mkAppOptM ``congrArg #[A4, mkConst ``Real, none, none, n1, za])
            let k0 := mkAppN (← applyByNames
              ``SWUniformSpinorBound4.positive_uniform_physical_spinor_bound same #[]) #[β, u, η]
            let k0Ty ← whnfR (← inferType k0)
            let l2n ← lambdaTelescope (k0Ty.getArg! 1) fun _ conj => do
              forallTelescope (conj.getArg! 1) fun _ cc => pure (cc.getArg! 2)
            let l2 ← withLocalDeclD `s E fun s => mkLambdaFVars #[s]
              (mkAppN (mkConst ``Norm.norm l2n.getAppFn.constLevels!)
                #[l2n.getArg! 0, l2n.getArg! 1, mkApp (l2n.getArg! 2).appFn! s])
            let hS0 ← withLocalDeclD `s E fun s => do
              let Ss := (mkApp S s).headBeta
              mkLambdaFVars #[s] (mkAppN (mkConst ``S03Sup.supH4_nonneg Ss.getAppFn.constLevels!)
                Ss.getAppArgs)
            -- the statements of the three spinor inputs, in the literal data
            let hPiTy ← withLocalDeclD `s E fun s => do
              mkExistsNonneg [`c] fun cs => do
                let sum ← mkAppM ``HAdd.hAdd #[(mkApp S s).headBeta, (mkApp h2 s).headBeta]
                let t1 ← mkAppM ``HMul.hMul #[sum, (mkApp h3 s).headBeta]
                let t2 ← mkAppM ``HMul.hMul #[(mkApp h3 s).headBeta, sum]
                let r ← mkAppM ``HMul.hMul #[cs[0]!, ← mkAppM ``HAdd.hAdd #[t1, t2]]
                let nQ := mkAppN (mkConst ``Norm.norm qx.getAppFn.constLevels!)
                  #[qx.getArg! 0, qx.getArg! 1, (mkApp Qf s).headBeta]
                mkForallFVars #[s] (← mkAppM ``LE.le #[nQ, r])
            let two := mkNatLit 2
            let hP2Ty ← mkExistsNonneg [`A] fun as => do
              withLocalDeclD `p A4 fun p => withLocalDeclD `s E fun s => do
                let Aa := as[0]!
                let n1p := (n1.beta #[p])
                let Ss := (mkApp S s).headBeta
                let lin ← mkAppM ``HMul.hMul #[Aa, ← mkAppM ``HAdd.hAdd
                  #[← mkAppM ``HMul.hMul #[n1p, Ss], (l2.beta #[s])]]
                let quad ← mkAppM ``HMul.hMul #[← mkAppM ``HMul.hMul
                  #[← mkAppM ``HPow.hPow #[Aa, two], ← mkAppM ``HPow.hPow #[n1p, two]], Ss]
                let le ← mkAppM ``LE.le #[(mkApp h2 s).headBeta, ← mkAppM ``HAdd.hAdd #[lin, quad]]
                mkForallFVars #[p, s] (← mkArrow (D.beta #[p, s]) le)
            let hP3Ty ← mkExistsNonneg [`K] fun ks => do
              withLocalDeclD `p A4 fun p => withLocalDeclD `s E fun s => do
                let r ← mkAppM ``HMul.hMul #[ks[0]!, ← mkAppM ``HAdd.hAdd
                  #[← mkAppM ``HMul.hMul #[n3.beta #[p], (mkApp h2 s).headBeta], l2.beta #[s]]]
                let le ← mkAppM ``LE.le #[(mkApp h3 s).headBeta, r]
                mkForallFVars #[p, s] (← mkArrow (D.beta #[p, s]) le)
            -- the three inputs are proved: their statements are the literal ones up to the kernel
            -- identifications `‖B s s‖_R = ‖quadraticPolarization s s‖` (the closed range carries
            -- the norm of `H3`) and `namedDirac (p, s) = diracFamily p s`
            kernelCheckAgainst "tame Π3" prPi hPiTy
            kernelCheckAgainst "Peetre H2" prP2 hP2Ty
            kernelCheckAgainst "Peetre H3" prP3 hP3Ty
            withLocalDeclD `hPi hPiTy fun hPi => do
            withLocalDeclD `hP2 hP2Ty fun hP2 => do
            withLocalDeclD `hP3 hP3Ty fun hP3 => do
              let hq ← S03C0.kernelAppExprs ``spinor_chain
                #[F₁, F₂, D, c, ψ', ψ, hD, hψ, Qf, S, h2, h3, l2, n1, n3, nJ, nP,
                  hS0, hh3, hn1, hn3, hn1P, hna, hPi, hP2, hP3, hC0, k0, h1]
              let pf ← S03C0.kernelAppExprs ``fibre_bound_final
                #[ehr, hk4, π, F₁, F₂, h1, q, κ, hL, hq, c, hc]
              let core ← mkLambdaFVars #[hPi, hP2, hP3] (← mkLambdaFVars #[η] pf)
              let hyps := #[hmax, h2a, hgrad]
              let val ← mkLambdaFVars (params ++ hyps) (mkAppN core #[prPi, prP2, prP3])
              let ty ← mkForallFVars (params ++ hyps) (mkAppN (mkConst lit.name) params)
              return (ty, val)
    return r
  for e in [thmType, thmValue] do
    if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
  addDecl (.thmDecl {name := nThm, levelParams := [], type := thmType, value := thmValue})

/- `literalS03Zero_of_inputs`. -/
define_s03zero

/-- **S03Zero from the maximum-point input and S02a.** On every closed simply connected smooth
4-manifold and for every literal datum, the uniform coefficient-H4 bound for the unperturbed
literal SW equations follows from `MaxPointInput` (the C⁰ bound) and S02a (Gårding on `K4`); the
H1 gradient closure is `H1CoulombBound.h1GradientClosure` (simple connectivity). -/
theorem allS03ZeroInput_of_inputs (hmax : S03C0.AllMaxPointInput)
    (h2a : SixInputsHeadline.AllS02aInput) : FiveInputsHeadline.AllS03ZeroInput :=
  fun X _ _ _ _ _ _ g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀ =>
    literalS03Zero_of_inputs C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀ (hmax X g ι C q)
      ((LiteralS02aIntake.literalS02a_iff_named C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀).mp
        (h2a X g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀))
      (H1CoulombBound.h1GradientClosure C g q hm hq Qc σ a₀ b₀ ha₀ hb₀)

end IndexTheory.Index.S03ZeroAssembly
#lint- only unusedArguments simpNF checkType synTaut
