import IndexTheory.Index.S02aCompletedH4
import Mathlib.Tactic.Linter

/-!
# P8d: the literal S02a from the smooth H4 Gårding estimate

For every literal geometry (the 34 parameters of `S02bLiteralFromGradient.literalS02a`), this file
generates

  `literalS02a_of_smooth (geometry) :
    S02aSmoothInput.SmoothH4GardingInput C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ →
      S02bLiteralFromGradient.literalS02a (geometry)`.

`literalS02a (geometry)` is `CoulombGardingBound.Garding L J` on Codex's Coulomb slice
`P = ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀`, with `L = D ∘L (e⁻¹ ∘L (K4 ↪ ·))` and
`J = compCLM (imaginaryToH3 …) (K4 ↪ ·)`, where `e = MetricCotangentImaginaryH4.realToImaginaryH4`
is multiplication by `i` from the real to the imaginary H4 coefficients and `D` is the selected
completed d⁺. The proof is `S02aDenseTransfer.garding_of_coordinates` along `c p = e⁻¹ p.1`, with
- the completed bound `S02aCompletedH4.completedH4Garding` on the zero set of `δ = delta1 ∘ realToH1`;
- `δ (c p) = 0`: `ProCoulomb4.mem_K4_iff_real` (the K4 condition is `realCoordinateDelta4 p.1 = 0`,
  and `realCoordinateDelta4 = delta1 ∘ realToH1 ∘ e⁻¹` by definition);
- `‖(c p).1‖ = ‖p‖`: `e⁻¹` is an isometry and the norms of `K4`, of the imaginary and of the real
  H4 coefficients are those of the ambient H4 graph;
- `‖(D (c p)).1‖ = ‖L p‖`: definitional;
- `‖(realToH3 (c p)).1‖ = ‖J p‖`: `norm_eq_of_comm` with Codex's `imaginaryToH3_mulI`
  (`imaginaryToH3 ∘ e = realToImaginaryH3 ∘ realToH3`) and the isometry `realToImaginaryH3`.

`L`, `J`, `e` and the carriers' normed instances are read off the value of `literalS02a`; `r, d, t, δ`
and their normed instances are read off the statement of `completedH4Garding`. All terms are built
with `mkAppN`; the kernel checks the identifications when the declaration is added.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.LiteralS02aOfSmooth

/-- Transport of an intertwined norm through two isometries: if `T ∘ e = e₃ ∘ T'`, then
`‖T' (e⁻¹ y)‖ = ‖T y‖`. -/
theorem norm_eq_of_comm {Xr Xi Wr Wi : Type*} [SeminormedAddCommGroup Xr]
    [SeminormedAddCommGroup Xi] [Module ℝ Xr] [Module ℝ Xi] [SeminormedAddCommGroup Wr]
    [SeminormedAddCommGroup Wi] [Module ℝ Wr] [Module ℝ Wi] (e : Xr ≃ₗᵢ[ℝ] Xi)
    (e₃ : Wr ≃ₗᵢ[ℝ] Wi) (T : Xi → Wi) (T' : Xr → Wr) (hcomm : ∀ u, T (e u) = e₃ (T' u))
    (y : Xi) : ‖T' (e.symm y)‖ = ‖T y‖ := by
  have h := hcomm (e.symm y)
  rw [e.apply_symm_apply] at h
  rw [h, e₃.norm_map]

open Lean Meta Elab Command S02aCompletedH4

/-- Generate `literalS02a_of_smooth`. -/
elab "define_literal_s02a_of_smooth" : command => liftTermElabM do
  let lit ← getConstInfo ``S02bLiteralFromGradient.literalS02a
  let levels := lit.levelParams.map Level.param
  let ns ← getCurrNamespace
  let (ty, val) ← forallTelescope lit.type fun params _ => do
    let (same, low) ← literalNames params
    -- the literal `Garding L J`
    let gard := (lit.value!.instantiateLevelParams lit.levelParams levels).beta params
    unless gard.isAppOfArity ``CoulombGardingBound.Garding 11 do
      throwError "Expected `Garding L J`"
    let P := gard.getArg! 0
    unless P.isAppOfArity ``Subtype 2 do throwError "Expected the K4 carrier"
    let L := gard.getArg! 9
    let J := gard.getArg! 10
    unless L.isAppOfArity ``ContinuousLinearMap.comp 24 do throwError "Expected `L = D ∘L _`"
    unless J.isAppOfArity ``CoulombGardingBound.compCLM 12 do
      throwError "Expected `J = compCLM toH3 incl`"
    -- `e⁻¹` in `L = D ∘L (e⁻¹ ∘L (K4 ↪ ·))`
    let eComp := L.getArg! 23
    unless eComp.isAppOfArity ``ContinuousLinearMap.comp 24 do throwError "Expected `e⁻¹ ∘L _`"
    let eClm := eComp.getArg! 22
    unless eClm.isApp && eClm.getAppFn.isConstOf ``LinearIsometry.toContinuousLinearMap do
      throwError "Expected `e⁻¹` as a continuous linear map"
    let eLi := eClm.appArg!
    unless eLi.isApp && eLi.getAppFn.isConstOf ``LinearIsometryEquiv.toLinearIsometry do
      throwError "Expected `e⁻¹` as a linear isometry"
    let eSymm := eLi.appArg!
    unless eSymm.isAppOfArity ``LinearIsometryEquiv.symm 15 do throwError "Expected `e⁻¹`"
    let e := eSymm.appArg!
    let eTy ← inferType eSymm
    unless eTy.isAppOfArity ``LinearIsometryEquiv 14 do throwError "Expected an isometry"
    let ea := eTy.getAppArgs
    let cESymm ← coeFn eSymm
    let toH3i := J.getArg! 10
    let sm ← applyByNames ``S02aSmoothInput.SmoothH4GardingInput same #[]
    withLocalDeclD `h sm fun h => do
      -- the completed bound and its maps
      let cb := mkAppN (mkConst ``S02aCompletedH4.completedH4Garding levels) (params.push h)
      let cbTy ← inferType cb
      unless cbTy.isAppOfArity ``Exists 2 do throwError "Expected `∃ K, _`"
      let mapData ← lambdaTelescope (cbTy.getArg! 1) fun _ body => do
        forallTelescope body fun xs le => do
          unless xs.size == 2 && le.isAppOfArity ``LE.le 4 do throwError "Expected `δ x = 0 → _`"
          let x := xs[0]!
          let Pr ← mkLambdaFVars #[x] (← inferType xs[1]!)
          let rhs := le.getArg! 3
          unless rhs.isAppOfArity ``HMul.hMul 6 do throwError "Expected `K * _`"
          let sum := rhs.getArg! 5
          unless sum.isAppOfArity ``HAdd.hAdd 6 do throwError "Expected a sum"
          let part (n : Expr) : MetaM (Expr × Expr × Expr) := do
            unless n.isAppOfArity ``Norm.norm 3 do throwError "Expected a norm"
            return (n.getArg! 0, n.getArg! 1, ← mkLambdaFVars #[x] (n.getArg! 2))
          return (← inferType x, Pr, ← part (le.getArg! 2), ← part (sum.getArg! 4),
            ← part (sum.getArg! 5))
      let (S, Pr, (R, nR, r), (Y, nY, d), (W, nW, t)) := mapData
      -- `c p = e⁻¹ p.1`
      let val1 (p : Expr) : MetaM Expr := appPos ``Subtype.val #[P.getArg! 0, P.getArg! 1, p]
      let c ← withLocalDeclD `p P fun p => do mkLambdaFVars #[p] (mkApp cESymm (← val1 p))
      -- `δ (c p) = 0`
      let hPr ← withLocalDeclD `p P fun p => do
        let mem ← applyByNames ``ProCoulomb4.mem_K4_iff_real low #[← val1 p]
        let memTy ← inferType mem
        unless memTy.isAppOfArity ``Iff 2 do throwError "Expected the K4 membership criterion"
        let p2 ← appPos ``Subtype.property #[P.getArg! 0, P.getArg! 1, p]
        mkLambdaFVars #[p] (← appPos ``Iff.mp #[memTy.getArg! 0, memTy.getArg! 1, mem, p2])
      -- `‖(c p).1‖ = ‖p‖`
      let hr ← withLocalDeclD `p P fun p => do
        mkLambdaFVars #[p] (← appPos ``LinearIsometryEquiv.norm_map
          #[ea[0]!, ea[1]!, ea[8]!, ea[9]!, ea[2]!, ea[3]!, ea[4]!, ea[5]!, ea[6]!, ea[7]!,
            ea[10]!, ea[11]!, ea[12]!, ea[13]!, eSymm, ← val1 p])
      -- `‖(D (c p)).1‖ = ‖L p‖`, definitionally
      let gc := ``S02aDenseTransfer.garding_of_coordinates
      let pre := #[P, gard.getArg! 1, gard.getArg! 2, S, R, Y, W, gard.getArg! 3, gard.getArg! 4,
        gard.getArg! 5, gard.getArg! 6, gard.getArg! 7, gard.getArg! 8, nR, nY, nW, L, J, c, r, d,
        t, Pr, hPr, hr]
      let hdTy ← binderDomain gc pre 25
      let hd ← forallTelescope hdTy fun ps eq => do
        unless eq.isAppOfArity ``Eq 3 do throwError "Expected an equality of norms"
        mkLambdaFVars ps (← appPos ``Eq.refl #[eq.getArg! 0, eq.getArg! 2])
      -- `‖(realToH3 (c p)).1‖ = ‖J p‖`
      let e₃ ← applyByNames ``MetricCotangentImaginaryH3.realToImaginaryH3 low #[]
      let e₃Ty ← inferType e₃
      unless e₃Ty.isAppOfArity ``LinearIsometryEquiv 14 do throwError "Expected an isometry"
      let fa := e₃Ty.getAppArgs
      let toH3r ← applyByNames ``MetricCotangentH4Real.realToH3 low #[]
      let hcomm ← applyByNames ``MetricCotangentImaginaryH4.imaginaryToH3_mulI low #[]
      let cT ← coeFn toH3i
      let cT' ← coeFn toH3r
      let ht ← withLocalDeclD `p P fun p => do
        mkLambdaFVars #[p] (← appPos ``norm_eq_of_comm
          #[ea[9]!, ea[8]!, fa[8]!, fa[9]!, ea[11]!, ea[10]!, ea[13]!, ea[12]!, fa[10]!, fa[11]!,
            fa[12]!, fa[13]!, e, e₃, cT, cT', hcomm, ← val1 p])
      let proof ← appPos gc (pre ++ #[hd, ht, cb])
      let concl := mkAppN (mkConst lit.name levels) params
      return (← mkForallFVars (params.push h) concl, ← mkLambdaFVars (params.push h) proof)
  if ty.hasMVar || val.hasMVar || ty.hasFVar || val.hasFVar then
    throwError "Generated declaration is not closed"
  let nm := ns ++ `literalS02a_of_smooth
  addDecl (.thmDecl {name := nm, levelParams := lit.levelParams, type := ty, value := val})

/- `literalS02a_of_smooth`. -/
define_literal_s02a_of_smooth

end IndexTheory.Index.LiteralS02aOfSmooth
#lint- only unusedArguments simpNF checkType synTaut
