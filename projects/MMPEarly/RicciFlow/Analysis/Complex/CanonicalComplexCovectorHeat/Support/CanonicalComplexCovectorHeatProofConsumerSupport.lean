/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofConstruction
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofNonstationary

/-! Genuine consumer continuations retain the exact original physical witnesses. -/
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

open Lean Elab Term Meta in
/-- Eliminate the checked original existential telescope using ordinary `Exists.elim`
terms and conjunction projections, retaining the literal dependent binder types. -/
partial def heatLiteralCases (names : List Name) (h target : Expr) (body : Syntax) :
    TermElabM Expr := do
  match names with
  | [] => throwError "expected the complete witness telescope"
  | [n] =>
    withLetDecl n (← inferType h) h fun x => do
      let result ← elabTerm body (some target)
      mkLetFVars #[x] result
  | n :: ns =>
    let ht ← whnf (← inferType h)
    let .const kind levels := ht.getAppFn | throwError "expected checked witness predicate"
    let args := ht.getAppArgs
    if kind == ``Exists then
      withLocalDecl n .default args[0]! fun x => do
        withLocalDecl `remainingWitnesses .default (args[1]!.beta #[x]) fun rest => do
          let result ← heatLiteralCases ns rest target body
          let continuation ← mkLambdaFVars #[x, rest] result
          return mkAppN (mkConst ``Exists.elim levels)
            #[args[0]!, args[1]!, target, h, continuation]
    else if kind == ``And then
      withLetDecl n args[0]! (mkProj ``And 0 h) fun x => do
        let result ← heatLiteralCases ns (mkProj ``And 1 h) target body
        mkLetFVars #[x] result
    else throwError "expected original Exists or And, found {kind}"

open Lean Elab Term Meta in
/-- Preserve all original witnesses while elaborating the consumer continuation. -/
elab "heat_cases%[" ns:ident,* "] " h:term " => " body:term : term <= expectedType => do
  let proof ← elabTerm h none
  heatLiteralCases (ns.getElems.toList.map Syntax.getId) proof expectedType body

open Lean Elab Term Meta in
/-- Apply a frozen physical tail to the exact current geometric dictionaries. -/
elab "heat_tail_target% " f:ident " [" qs:term,* "]" : term => do
  let fn ← elabTerm (← `(@$f)) none
  let args ← heatLiteralLocals #[`E, `eN, `eC, `eF, `M, `mT, `mC, `mI, `mH,
    `mS, `g, `hg, `qN, `qI, `F, `B, `H, `gI, `K, `P]
  let extra ← qs.getElems.mapM fun q => elabTerm q none
  heatLiteralApply fn.constName! (args ++ extra)


section Geometry
universe uE uM
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance consumerSupportRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance consumerSupportRealPhysicalSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] : NormedSpace ℝ (QL2 g) :=
  NormedSpace.restrictScalars ℝ ℂ _

/-- The real physical inner product is selected before adding the complex quotient dictionaries. -/
abbrev consumerXInner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    InnerProductSpace ℝ (CovectorL2 g) := inferInstance

/-- The actual real compact-core graph supplies a nonzero datum and generator image. -/
theorem positive_core_real_image (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : CoreMaps g) (hData : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hA : Minimal.Realization.OperatorContract B W A)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (hHeat : Minimal.Realization.HeatContract B W A S U)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (hpos : 0 < coreEnergy g α.val α.val) :
    ∃ γ : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M),
      (oneL2 B α, oneL2 B γ) ∈ A.graph ∧ oneL2 B α ≠ 0 ∧ oneL2 B γ ≠ 0 := by
  have hClosed := hData.2.2.1
  have hm := (hClosed.2.2.2.2.2.1 α).1
  have he := hClosed.2.2.2.2.2.2.2.2.2.2.1 α α
  obtain ⟨γ, _, hαγ, _⟩ := hHeat.2.2.2.2.2.2.2.2.2.2.1 α
  have hpositive : 0 < energy B (coreInclusion B α) (coreInclusion B α) := he.symm ▸ hpos
  have hgraph : (realize B (coreInclusion B α), oneL2 B γ) ∈ A.graph := by
    rw [hm]
    exact hαγ
  let xn := constructionXNorm g
  let xi := consumerXInner g
  let zn := constructionZNorm g B
  let zr := constructionZReal g B
  have hr := heat_checked_app% positive_energy_operator_nonzero
    [(CovectorL2 g), ↥(graphDomain B), xn, xi, zn, zr,
      (realize B), (energy B), hClosed.2.2.1, A, hA.2.2.2.2.2.2.1,
      (coreInclusion B α), (oneL2 B γ), hgraph, hpositive]
  exact ⟨γ, hαγ, (fun h => hr.1 (hm.trans h)), hr.2⟩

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

include Q hF hG in
/-- A compact physical core with positive Hodge energy has a genuinely changing heat orbit
and a nonzero actual generator image, in the same quotient and joint-domain realization. -/
theorem nonstationary_tail_from_core
    (hAir : Minimal.Realization.NativeFromGraph g)
    (hData : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hAction : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) (q : RawL2 g)
    (hq : F (oneL2 B α) = rawClass g q) (hpos : 0 < coreEnergy g α.val α.val) :
    heat_tail_target% nonstationaryHeatTail [q] := by
  exact heat_cases%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB, hA, hR, hHeat, hT, htail]
      (heat_context_app% heat_witnesses_from_actual_data) => by
    let := qC
    have hposreal := heat_context_app% positive_core_real_image
    obtain ⟨γ, hαγ, hxreal, hyreal⟩ := hposreal
    let xn := constructionXNorm g
    let xr := constructionXReal g
    let yr : NormedSpace ℝ (QL2 g) := inferInstance
    let yc := qI.toNormedSpace
    have hi := heat_checked_app% unnormalized_injective
      [(CovectorL2 g), (QL2 g), xn, xr, qN, yr, T, F, hT.1.1]
    have hx : rawClass g q ≠ 0 := by
      rw [← hq]
      intro hz
      apply hxreal
      apply hi
      exact hz.trans F.map_zero.symm
    have hh : F (oneL2 B γ) ≠ 0 := by
      intro hz
      apply hyreal
      apply hi
      exact hz.trans F.map_zero.symm
    have hGc : (rawClass g q, F (oneL2 B γ)) ∈ Ac.graph := by
      rw [← hq]
      exact (hT.2.1.1 _ _).mpr hαγ
    have horbit := heat_checked_app% graph_nonstationary
      [(QL2 g), qN, yr, yc, Ac, (fun t x => Sc t x), hT.2.2.2.2.2.2.2.2.1,
        (rawClass g q), (F (oneL2 B γ)), hx, hh, hGc]
    exact heat_witness_intro%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB,
      hA, hR, hHeat, hT, horbit, (F (oneL2 B γ)), hGc, hh]

include Q hF hG in
/-- Every nonzero raw L2 datum has the actual positive-time graph smoothing and trace. -/
theorem smoothing_tail_from_nonzero
    (hAir : Minimal.Realization.NativeFromGraph g)
    (hData : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hAction : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (q : RawL2 g) (hq : rawClass g q ≠ 0) : smoothingHeatTail g hg F B H K P q := by
  exact heat_cases%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB, hA, hR, hHeat, hT, htail]
      (heat_context_app% heat_witnesses_from_actual_data) => by
    let := qC
    have hc := hT.2.2.2
    have hnear := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (rawClass g q) hq
    have hmass := fun t ht => hc.2.2.2.2.2.2.2.2.1 t (rawClass g q) ht
    have hcont := hc.2.2.2.2.2.2.2.2.2.1 (rawClass g q)
    exact heat_witness_intro%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB,
      hA, hR, hHeat, hT, hnear, hmass, hcont]

include hG in
/-- The dC sign and one-quarter energy hold for the SAME one-form heat, without any
unsupported scalar-to-one-form domain intertwining on incomplete manifolds. -/
theorem dc_tail_from_same_orbit (q q' : RawL2 g)
    (hscale : rawClass g q' = (-(Complex.I / 2)) • rawClass g q)
    (horbit : heat_tail_target% nonstationaryHeatTail [q]) :
    heat_tail_target% dcHeatTail [q, q'] := by
  exact heat_cases%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB, hA, hR, hHeat, hT, htail]
      horbit => by
    let := qC
    have hstation := htail.1
    have hSc : ∀ t, 0 ≤ t → Sc t (rawClass g q') =
        (-(Complex.I / 2)) • Sc t (rawClass g q) := by
      intro t _
      rw [hscale, map_smul]
    have hUc : ∀ t, 0 < t → Uc t (rawClass g q') =
        (-(Complex.I / 2)) • Uc t (rawClass g q) := by
      intro t _
      rw [hscale, map_smul]
    have hE : ∀ t, 0 < t →
        complexGraphEnergy B (Uc t (rawClass g q')) (Uc t (rawClass g q')) =
          (1 / 4 : ℂ) * complexGraphEnergy B
            (Uc t (rawClass g q)) (Uc t (rawClass g q)) := by
      intro t _
      rw [hscale, map_smul, hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact dc_energy_coefficient _
    exact heat_witness_intro%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB,
      hA, hR, hHeat, hT, hstation, hSc, hUc, hE]

include Q hF hG in
/-- The real zero-dimensional and Empty upstream realizations retain all zero heat laws. -/
theorem zero_heat_tail
    (hAir : Minimal.Realization.NativeFromGraph g)
    (hData : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hAction : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (hq : ∀ x : QL2 g, x = 0) (hz : ∀ u : complexGraphDomain B, u = 0) :
    zeroHeatTail g hg F B H K P := by
  exact heat_cases%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB, hA, hR, hHeat, hT, htail]
      (heat_context_app% heat_witnesses_from_actual_data) => by
    let := qC
    have hzero : ∀ x h, (x, h) ∈ Ac.graph ↔ x = 0 ∧ h = 0 := by
      intro x h
      constructor
      · intro _
        exact ⟨hq x, hq h⟩
      · rintro ⟨rfl, rfl⟩
        exact Ac.graph.zero_mem
    have hSc := fun (t : ℝ) (x : QL2 g) => hq (Sc t x)
    have hUc := fun (t : ℝ) (x : QL2 g) => hz (Uc t x)
    exact heat_witness_intro%[qC, W, A, S, U, T, V, Rc, Wc, Ac, Sc, Uc, SB,
      hA, hR, hHeat, hT, hq, hz, hzero, hSc, hUc]

end Geometry

section ZeroModel
universe uE uM
variable {E : Type uE} [eN : NormedAddCommGroup E] [eC : NormedSpace ℂ E]
  [eF : FiniteDimensional ℂ E] {M : Type uM} [mT : TopologicalSpace M]
  [mC : ChartedSpace E M] [mI : IsManifold 𝓘(ℂ, E) ∞ M]
  [mH : T2Space M] [mS : SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance zeroModelRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)

/-- A completely zero physical model is passed through the actual produced realization. -/
theorem zero_model_from_native
    (hNative : PhysicalComplexCovectorOriginal.NativeContract g hg)
    (hAir : Minimal.Realization.NativeFromGraph g)
    (hq : Subsingleton (QL2 g))
    (hz : ∀ (B : CoreMaps g), CanonicalMinimalHodgeJOriginal.PhysicalData B →
      ∀ u : complexGraphDomain B, u = 0) :
    withRealizationWitnesses g fun hg' qN =>
      letI := qN
      fun qI =>
      letI := qI
      fun Ar Rr Q F => withGraphWitnesses g fun B C H gI =>
        letI := gI
        fun K P => withGraphLaws g hg' Ar Rr Q F B C H K P
          (zeroHeatTail g hg' F B H K P) := by
  obtain ⟨qN, qI, Ar, Rr, Q, F, hL⟩ := hNative.2
  let := qN
  let := qI
  obtain ⟨B, C, H, hData, hAction⟩ := hL.2.2.2
  have hmake := hL.2.2.1
  obtain ⟨gI, K, P, hG⟩ := heat_checked_app% hmake [B, C, H, hData, hAction]
  let := gI
  have hF := hL.2.1
  have hsub := hq
  have hq : ∀ x : QL2 g, x = 0 := fun x => @Subsingleton.elim _ hsub x 0
  have hz := hz B hData
  have ht := heat_context_app% zero_heat_tail
  exact heat_witness_intro%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
    hNative.1, hL, hData, hAction, hG, ht]

end ZeroModel
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
