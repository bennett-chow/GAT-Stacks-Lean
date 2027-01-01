/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentification
import RicciFlow.Bamler.MetricFlow.ParabolicStageDensity
import RicciFlow.Bamler.MetricFlow.ParabolicStagePredicate

/-!
# Examples for Claim 9.24.1 (a), (b) on a parabolic stage (lane B4ab, checkpoint B4ab-3)

Consumers of `ParabolicLimitIdentification` (Bamler, *Compactness theory of the space of super
Ricci flows*, Inventiones 2023, §9.4, Theorem 9.24, Claim 9.24.1, TeX `synthflow31-arxiv-2.tex`
l.6244–6256).

- **Contract check.** The two frozen statements (probe the project notes at
  `28e373418`, l.199–251 and l.265–309; the related development review notes) are restated verbatim, with the probe's
  `open` lines, `borelOf` instance and variable block, in a namespace of their own, each proved by
  the library theorem. A silent `run_cmd` compares the elaborated types as `Expr`s (`==`, which
  ignores binder names, hence hygienic macro scopes), the universe parameters, and the outer binder
  names (macro scopes erased) and annotations; it also compares the types with `Expr.equal`, which
  compares every binder name and annotation, inner ones included (R-AIR24 A1); it throws on any
  difference. Controls: the core and the paper form have different types (negative); a type
  re-inferred from the constant equals the stored one (positive).
- **Q2** (project review): (a)'s hypothesis is field `.1` of the `C^∞_loc` convergence of B1.4's
  `exists_parabolicStage_density_limit`, and of B1P's `exists_density_limit_of_isOfLocalFlowLimit`
  along every further subsequence (`CInfLocConvergesOn.comp_strictMono`).
- **Q4** (project review): `exists_mem_le_and_exists_mem_ge_of_Ioo_subset` derives `hbot`/`htop` from
  the stage construction's `ha`/`hb` for any window inside `(a, b)`.
- **Re-centring** (probe Part 6): (b) at a point `p₁` of `S` is literally the `hbase` of the core
  re-applied at `p₁` along `ns ∘ κ`, with `z := X p₁`. A second example chains this from the
  headline itself (R-AIR24 A2, after its consumer U3), in its proof term only (R-AIR30 A6).

Labels: `exists_mem_le_and_exists_mem_ge_of_Ioo_subset` is **P**; the rest are examples. No D,
no K.
-/

open Set Filter

open scoped NNReal

universe u v

/-! ## Contract check: the frozen texts -/

namespace Bamler.MetricFlow.SmoothConvergence.LimitIdentificationContract

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal
open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The frozen core** (probe l.199–251, verbatim), proved by the library's
`ParabolicStage.exists_limitIdentification`; the `run_cmd` below compares the two types. -/
private
theorem ParabolicStage.exists_limitIdentification {H : ℝ≥0} (hS : Setting P C J H)
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    {D Tm Tp a b r : ℝ} (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (y₀ : St.domain) {σ₀ τInf : ℝ}
    (z : (P none).flow.regularPart)
    (hz : (((z : (P none).flow.SpaceTime).time : ℝ)) = τInf + σ₀)
    (hbase : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₀ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y₀, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (z : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (z : (P none).flow.SpaceTime) ys o).point) J)
    {ρ Tm' Tp' : ℝ} (hρ : 0 < ρ) (hm' : 0 < Tm') (hp' : 0 < Tp')
    (hwin : Ioo (σ₀ - Tm') (σ₀ + Tp') ⊆ Ioo a b)
    (hbot : ∃ s ∈ I none, s ≤ τInf + σ₀ - Tm') (htop : ∃ s ∈ I none, τInf + σ₀ + Tp' ≤ s)
    (hball : ∀ ρ' < ρ, IsCompact (closure (riemannianBallOf (St.limit σ₀) y₀ ρ')))
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed z ρ Tm' Tp')
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp' ⊆
      smoothSet C J hI hIn hcompat) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ X : ℝ × St.domain → (P none).flow.SpaceTime,
      X (σ₀, y₀) = z ∧
      InjOn X (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) ∧
      X '' (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) =
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp' ∧
      -- `X` is chartwise a time-preserving, `∂_t`-preserving isometry
      (∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
        ∃ φ : (P none).flow.RegularChart, ∃ W : Set St.domain, IsOpen W ∧ p.2 ∈ W ∧
          W ⊆ riemannianBallOf (St.limit σ₀) y₀ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
          Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo (σ₀ - Tm') (σ₀ + Tp') ∧
          ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
            ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : τInf + σ ∈ φ.times, ∀ y ∈ W,
              X (σ, y) = φ.toSpaceTime (χ y, ⟨_, hσ⟩) ∧
              ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
                (φ.metric (τInf + σ)).inner (χ y) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₁)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂) ∧
      -- Claim 9.24.1(b), along `ns ∘ κ`
      (∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
        ∀ ys : ∀ k, (P (some (St.sub (ns (κ k))))).flow.SpaceTime,
        (∀ k (h : ((xs (St.sub (ns (κ k)))).time : ℝ) + p.1 ∈ (St.chart (ns (κ k))).times),
          ys k = (St.chart (ns (κ k))).toSpaceTime (St.toCarrier (ns (κ k)) p.2, ⟨_, h⟩)) →
        (C.reindex (Option.map (St.sub ∘ ns ∘ κ))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).time)
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).point) J) ∧
      -- Claim 9.24.1(a): `v′ = v^∞ ∘ X` for every locally uniform limit `v′` along `ns` (R-B3 A3)
      (∀ v' : ℝ × St.domain → ℝ,
        TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (ns k)) (St.toCarrier (ns k))
            (nonterminalDensity (hI (some (St.sub (ns k)))) (P (some (St.sub (ns k)))).conjugate)
            (((xs (St.sub (ns k))).time : ℝ) + z.1, z.2)) v' atTop (Ioo a b ×ˢ univ) →
        ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
          v' p = nonterminalDensity (hI none) (P none).conjugate (X p)) :=
  _root_.Bamler.MetricFlow.SmoothConvergence.ParabolicStage.exists_limitIdentification hS St hns y₀
    z hz hbase hρ hm' hp' hwin hbot htop hball hU hR

/-- **The frozen paper form** (probe l.265–309, verbatim), proved by the library's
`ParabolicStage.claim9241_ab`; the `run_cmd` below compares the two types. -/
private
theorem ParabolicStage.claim9241_ab {H : ℝ≥0} (hS : Setting P C J H)
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}
    {xs : ∀ n, (P (some n)).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp a b r : ℝ} (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (hx : xInf ∈ (P none).flow.regularPart)
    {D₁ T₁m T₁p : ℝ} (hD₁ : 0 < D₁) (hT₁m : 0 < T₁m) (hT₁p : 0 < T₁p)
    (hD₁r : D₁ ≤ r) (haT : a ≤ -T₁m) (hbT : T₁p ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) - T₁m)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + T₁p ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ T₁m T₁p)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
      D₁ T₁m T₁p ⊆ smoothSet C J hI hIn hcompat) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ X : ℝ × St.domain → (P none).flow.SpaceTime,
      X (0, ⟨St.center, St.center_mem⟩) = xInf ∧
      InjOn X (Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁) ∧
      X '' (Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁) =
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
          D₁ T₁m T₁p ∧
      (∀ p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁,
        ∃ φ : (P none).flow.RegularChart, ∃ W : Set St.domain, IsOpen W ∧ p.2 ∈ W ∧
          W ⊆ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁ ∧ ∃ δ : ℝ, 0 < δ ∧
          Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo (-T₁m) T₁p ∧
          ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
            ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : (xInf.time : ℝ) + σ ∈ φ.times, ∀ y ∈ W,
              X (σ, y) = φ.toSpaceTime (χ y, ⟨_, hσ⟩) ∧
              ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
                (φ.metric ((xInf.time : ℝ) + σ)).inner (χ y)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₁)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂) ∧
      (∀ p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁,
        ∀ ys : ∀ k, (P (some (St.sub (ns (κ k))))).flow.SpaceTime,
        (∀ k (h : ((xs (St.sub (ns (κ k)))).time : ℝ) + p.1 ∈ (St.chart (ns (κ k))).times),
          ys k = (St.chart (ns (κ k))).toSpaceTime (St.toCarrier (ns (κ k)) p.2, ⟨_, h⟩)) →
        (C.reindex (Option.map (St.sub ∘ ns ∘ κ))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).time)
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).point) J) ∧
      (∀ v' : ℝ × St.domain → ℝ,
        TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (ns k)) (St.toCarrier (ns k))
            (nonterminalDensity (hI (some (St.sub (ns k)))) (P (some (St.sub (ns k)))).conjugate)
            (((xs (St.sub (ns k))).time : ℝ) + z.1, z.2)) v' atTop (Ioo a b ×ˢ univ) →
        ∀ p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁,
          v' p = nonterminalDensity (hI none) (P none).conjugate (X p)) :=
  _root_.Bamler.MetricFlow.SmoothConvergence.ParabolicStage.claim9241_ab hS hconv St hns hx hD₁
    hT₁m hT₁p hD₁r haT hbT hbot htop hU hR

end Bamler.MetricFlow.SmoothConvergence.LimitIdentificationContract

open Lean in
run_cmd do
  let env ← getEnv
  let get (n : Name) : Elab.Command.CommandElabM ConstantInfo := do
    let some c := env.find? n | throwError "contract check: {n} is missing"
    return c
  let libCore ← get ``Bamler.MetricFlow.SmoothConvergence.ParabolicStage.exists_limitIdentification
  let libPaper ← get ``Bamler.MetricFlow.SmoothConvergence.ParabolicStage.claim9241_ab
  let ns := `Bamler.MetricFlow.SmoothConvergence.LimitIdentificationContract.ParabolicStage
  let frCore ← get (mkPrivateName env (ns ++ `exists_limitIdentification))
  let frPaper ← get (mkPrivateName env (ns ++ `claim9241_ab))
  let outer (e : Expr) : Array (Name × BinderInfo) := Id.run do
    let mut e := e
    let mut acc : Array (Name × BinderInfo) := #[]
    for _ in [0:64] do
      match e with
      | .forallE n _ b bi =>
        acc := acc.push (n.eraseMacroScopes, bi)
        e := b
      | _ => break
    return acc
  for (lib, fr) in [(libCore, frCore), (libPaper, frPaper)] do
    unless lib.type == fr.type do
      throwError "contract check: the type of {lib.name} differs from the frozen text"
    unless lib.type.equal fr.type do
      throwError "contract check: a binder name or annotation of {lib.name} differs (Expr.equal)"
    unless lib.levelParams == fr.levelParams do
      throwError "contract check: the universe parameters of {lib.name} differ"
    unless outer lib.type == outer fr.type do
      throwError "contract check: the outer binders of {lib.name} differ"
  unless libCore.type != libPaper.type do
    throwError "contract check: negative control failed (the core has the paper form's type)"
  let reinf ← Elab.Command.liftTermElabM <| Meta.inferType
    (.const libCore.name (libCore.levelParams.map Level.param))
  unless reinf == libCore.type do
    throwError "contract check: positive control failed"

/-! ## Q2, Q4 and re-centring -/

namespace Bamler.MetricFlow.SmoothConvergence

open MeasureTheory Topology RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff

/-- **Q4: `hbot` and `htop` from the stage construction** (Theorem 9.24, TeX l.6240–6256;
project review Q4): `exists_parabolicStage`'s `ha : ∃ s ∈ I^∞, s < t(x∞) + a` and
`hb : ∃ s ∈ I^∞, t(x∞) + b < s` give the core's `hbot`/`htop` with `τ∞ = t(x∞)` for every window
`(σ₀ - T⁻′, σ₀ + T⁺′) ⊆ (a, b)`, `T^±′ > 0`. Label **P**. -/
theorem exists_mem_le_and_exists_mem_ge_of_Ioo_subset {T : Set ℝ} {s₀ a b σ₀ Tm' Tp' : ℝ}
    (hm' : 0 < Tm') (hp' : 0 < Tp') (hwin : Ioo (σ₀ - Tm') (σ₀ + Tp') ⊆ Ioo a b)
    (ha : ∃ s ∈ T, s < s₀ + a) (hb : ∃ s ∈ T, s₀ + b < s) :
    (∃ s ∈ T, s ≤ s₀ + σ₀ - Tm') ∧ ∃ s ∈ T, s₀ + σ₀ + Tp' ≤ s := by
  obtain ⟨h1, h2⟩ := (Ioo_subset_Ioo_iff (by linarith)).1 hwin
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨s', hs', hsb⟩ := hb
  exact ⟨⟨s, hs, by linarith⟩, s', hs', by linarith⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **Q2, B1.4**: (a)'s hypothesis along `ns := φ` is field `.1` of the `C^∞_loc` convergence in
the output of `exists_parabolicStage_density_limit`. -/
example (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {φ : ℕ → ℕ}
    {v : ℝ × St.domain → ℝ} (h : CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
      (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k))
        (nonterminalDensity (hI (some (St.sub (φ k)))) (P (some (St.sub (φ k)))).conjugate)
        (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) v) :
    TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k))
        (nonterminalDensity (hI (some (St.sub (φ k)))) (P (some (St.sub (φ k)))).conjugate)
        (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ) :=
  h.1

/-- **Q2, B1P**: for a stage with the predicate, (a)'s hypothesis holds along `ns := φ ∘ κ` for
every further subsequence `κ` (`exists_density_limit_of_isOfLocalFlowLimit`,
`CInfLocConvergesOn.comp_strictMono`). -/
example (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × St.domain → ℝ, ∀ κ : ℕ → ℕ, StrictMono κ →
      TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
        (nonterminalDensity (hI (some (St.sub (φ (κ k))))) (P (some (St.sub (φ (κ k))))).conjugate)
        (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ) := by
  obtain ⟨φ, hφ, v, -, -, -, h⟩ := St.exists_density_limit_of_isOfLocalFlowLimit hSt
  exact ⟨φ, hφ, v, fun κ hκ => (h.comp_strictMono hκ).1⟩

/-- **Re-centring** (probe Part 6; R-B3 A2 for the headline): (b) of the core at a point `p₁` of
`S`, along `ns ∘ κ`, is literally the `hbase` of the core re-applied at `p₁` along `ns ∘ κ`, with
`z := X p₁` (regular by `ParabolicStage.limitIdentification_properties` (5), at time `τ∞ + p₁.1`
by (2)); no transport is needed. -/
example {H : ℝ≥0} (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {ns κ : ℕ → ℕ} (hns : StrictMono ns) (hκ : StrictMono κ) {τInf : ℝ}
    {X : ℝ × St.domain → (P none).flow.SpaceTime} (p₁ : ℝ × St.domain)
    (hreg : X p₁ ∈ (P none).flow.regularPart) (ht : ((X p₁).time : ℝ) = τInf + p₁.1)
    (hb : ∀ ys : ∀ k, (P (some (St.sub (ns (κ k))))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns (κ k)))).time : ℝ) + p₁.1 ∈ (St.chart (ns (κ k))).times),
        ys k = (St.chart (ns (κ k))).toSpaceTime (St.toCarrier (ns (κ k)) p₁.2, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns ∘ κ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p₁) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p₁) ys o).point) J) :
    True := by
  have _chain := ParabolicStage.exists_limitIdentification (ρ := 1) (Tm' := 1) (Tp' := 1) hS St
    (hns.comp hκ) p₁.2 (σ₀ := p₁.1) (τInf := τInf) ⟨X p₁, hreg⟩ ht hb
  trivial

open DifferentialGeometry in
/-- **Re-centring, chained from the headline** (probe Part 6; R-AIR24 A2, after its consumer
U3): the core gives `X` along `ns ∘ κ`; at `p₁ ∈ S`, `X p₁` is regular at time `τ∞ + p₁.1`
(`ParabolicStage.limitIdentification_properties` (5), (2)), and (b) at `p₁` is the `hbase` of the
core re-applied at `p₁` along `ns ∘ κ`, centred at `X p₁`, whose map sends `p₁` to `X p₁`. The
re-applied core's unscathed and `R*` hypotheses mention `X`, so they are premises inside the
conclusion. The stated conclusion is weak: it also holds with `X` constant at `z`, `κ = κ' = id`
and `X' = X`. The chain is checked by the proof term only (review R-AIR30 A6). -/
example {H : ℝ≥0} (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (y₀ : St.domain) {σ₀ τInf : ℝ}
    (z : (P none).flow.regularPart) (hz : ((z : (P none).flow.SpaceTime).time : ℝ) = τInf + σ₀)
    (hbase : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₀ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y₀, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (z : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (z : (P none).flow.SpaceTime) ys o).point) J)
    {ρ Tm' Tp' : ℝ} (hρ : 0 < ρ) (hm' : 0 < Tm') (hp' : 0 < Tp')
    (hwin : Ioo (σ₀ - Tm') (σ₀ + Tp') ⊆ Ioo a b)
    (hbot : ∃ s ∈ I none, s ≤ τInf + σ₀ - Tm') (htop : ∃ s ∈ I none, τInf + σ₀ + Tp' ≤ s)
    (hball : ∀ ρ' < ρ, IsCompact (closure (riemannianBallOf (St.limit σ₀) y₀ ρ')))
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed z ρ Tm' Tp')
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp' ⊆
      smoothSet C J hI hIn hcompat)
    {p₁ : ℝ × St.domain}
    (hp₁ : p₁ ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ)
    {ρ₁ T₁m T₁p : ℝ} (hρ₁ : 0 < ρ₁) (hT₁m : 0 < T₁m) (hT₁p : 0 < T₁p)
    (hwin₁ : Ioo (p₁.1 - T₁m) (p₁.1 + T₁p) ⊆ Ioo a b)
    (hbot₁ : ∃ s ∈ I none, s ≤ τInf + p₁.1 - T₁m) (htop₁ : ∃ s ∈ I none, τInf + p₁.1 + T₁p ≤ s)
    (hball₁ : ∀ ρ' < ρ₁, IsCompact (closure (riemannianBallOf (St.limit p₁.1) p₁.2 ρ'))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ X : ℝ × St.domain → (P none).flow.SpaceTime,
      ∃ hX : X p₁ ∈ (P none).flow.regularPart,
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨X p₁, hX⟩ ρ₁ T₁m T₁p →
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨X p₁, hX⟩
          ρ₁ T₁m T₁p ⊆ smoothSet C J hI hIn hcompat →
        ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ X' : ℝ × St.domain → (P none).flow.SpaceTime,
          X' p₁ = X p₁ := by
  obtain ⟨κ, hκ, X, -, -, himage, hiso, hb, -⟩ := ParabolicStage.exists_limitIdentification hS St
    hns y₀ z hz hbase hρ hm' hp' hwin hbot htop hball hU hR
  obtain ⟨-, ht, -, -, hm⟩ := St.limitIdentification_properties himage hiso hR
  refine ⟨κ, hκ, X, (hm p₁ hp₁).1, fun hU₁ hR₁ => ?_⟩
  -- (b) at `p₁` is the `hbase` of the core re-applied at `p₁` along `ns ∘ κ`, centred at `X p₁`
  obtain ⟨κ', hκ', X', h0, -⟩ := ParabolicStage.exists_limitIdentification hS St (hns.comp hκ)
    p₁.2 (σ₀ := p₁.1) ⟨X p₁, (hm p₁ hp₁).1⟩ (ht p₁ hp₁) (hb p₁ hp₁) hρ₁ hT₁m hT₁p hwin₁ hbot₁
    htop₁ hball₁ hU₁ hR₁
  exact ⟨κ', hκ', X', h0⟩

end Bamler.MetricFlow.SmoothConvergence
