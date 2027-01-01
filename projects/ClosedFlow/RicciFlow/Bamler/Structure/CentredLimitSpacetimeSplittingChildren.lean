/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLimitLinesChildren

/-! # The spacetime splitting `ℛ_{<-1/2} ≅ ℛ' × ℝ²` of the centred limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(equation `eq_RR_RR_star_R_n_2`): "By Theorem `Thm_limit_from_strong_splitting` and Proposition
`Prop_eps_reg_codim_2` the map `y∞` restricted to `ℛ_{(-∞,-1)}` induces a splitting of the form
`ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}` for some Ricci flow spacetime `ℛ'` with 2-dimensional time-slices."
Sources of the clauses:

* Theorem 15.50 `Thm_limit_from_strong_splitting` (TeX line 5331): `y∞` is the local smooth limit
  of the splitting maps with `∇y_j·∇y_l = δ_jl`, `∇²y = 0`, `∂_𝔱 y = 0`
  (`eq_y_infty_identities`, lines 5336–5338); the **spacetime clause**, line 5343: "If `Δ ≥ 2`,
  then the vector fields `∇y∞_l` are complete, i.e. `ℛ` isometrically splits off an
  `ℝ^k`-factor as a Ricci flow spacetime" (proof, lines 5390–5434).
* Proposition 16.1 `Prop_eps_reg_codim_2` (TeX line 5862) and its corollary (line 5873):
  Assumption `Aspt_working_ass` holds for `Δ = 2`, which is what makes the spacetime clause
  applicable. It enters as the binder `EpsRegCodimTwoDomainStatement` (proved:
  `epsRegCodimTwoDomain`).

Units: shifted time is paper time divided by two (as in
`CentredLimitFlatTranslationSliceChildren.lean`), so paper `ℛ_{(-∞,-1)}` is `ℛ_{<-1/2}` here and
the paper window `(-3/2, -1)` is `(-3/4, -1/2)`.

## Encoding

The splitting is recorded as data: a spacetime `y∞` on `R` and, per time slice, an action
`Ψ_t : ℝ² × 𝒳_t → 𝒳_t` (`IsPastSpacetimeSplitting`). On regular points at times `< -1/2`:
`ℛ` is invariant; `Ψ` is an action, jointly continuous on `ℝ² × ℛ_{<-1/2}`, and `1`-Lipschitz in
`v` for `d_t`; it maps every regular chart `c`, over its open times `< -1/2`, onto a regular chart
`c'` through a map `f` of the carriers that is an isometry of every chart slice (so `Ψ` commutes
with `∂_𝔱` and is a slice isometry); `y∞ ∘ Ψ_v = y∞ + v`; `y∞` is constant along chart
worldlines, continuous, and satisfies the identities `eq_y_infty_identities` on chart slices.
`y∞` is tied to the rows along `κ₁ ∘ ξ` at every regular point at time `< -1/2`.

Nothing is asserted about survival of worldlines: `Ψ` maps the regular part of a chart over its
times to a chart over the same times, and no worldline is extended in time. In particular the
statement does not contain the forward completeness of `∂_𝔱`-trajectories of
`Thm_limit_from_almost_cone`, lines 5826–5835 (see the gap check below).

## The relation to α2b's slice translations `Φ`

The (α3a′) setting binds `Φ` with only continuity, the action law and the shift
`ȳ(Φ(x, v)) = ȳ(x) + v`. Those do not determine `Φ` (on flat `ℝ²_u × ℝ²_ȳ`, a non-isometric
`Φ((u, ȳ), v) = (e^{v₀} u, ȳ + v)` satisfies them;
`Checks/ClaudeC/SpacetimeSplittingToyRefute001.lean`), so "`Ψ` extends the binder `Φ`" is false
and is **not** asserted. What holds, and is what the consumers use, is that at time `-5/8`
`Ψ` translates by the tied `y∞`, which equals `ȳ` on `S` by the reach of (α1′) and the tie
(`CentredLimitPointTieAt`); `Ψ` is then the translation of `ParallelGradientTranslationProof`
on `S` (the integral flow of the parallel gradients, `ParallelGradientTranslationStatement`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-! ## Vocabulary -/

section Vocabulary

variable {I : Set ℝ}

/-- The regular points at times `< -1/2`. -/
def pastRegularPart (F : MetricFlow.{u} I) : Set F.SpaceTime :=
  {x | x ∈ F.regularPart ∧ (x.time : ℝ) < -1 / 2}

/-- The point `(𝔱(x), Ψ_{𝔱(x)}(v, x))` of the slice action. -/
def pastSliceActionPoint {F : MetricFlow.{u} I}
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin 2) → F.Slice t → F.Slice t)
    (v : EuclideanSpace ℝ (Fin 2)) (x : F.SpaceTime) : F.SpaceTime :=
  ⟨x.time, Ψ x.time v x.point⟩

/-- **The identities `eq_y_infty_identities` at times `< -1/2`** (Theorem 15.50): orthonormal
gradients and vanishing Hessians on every chart slice at a time `< -1/2`, and `∂_𝔱 y∞ = 0` at
interior chart times `< -1/2`. As `WindowChartIdentities` with the window replaced by
`(-∞, -1/2)`. -/
def PastChartIdentities (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) : Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s < -1 / 2 →
    (∀ (j l : Fin 2) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin 2) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s < -1 / 2 →
    ∀ (p : c.Carrier) (l : Fin 2), deriv (fun σ => c.chartValue (yinf l) σ p) s = 0)

/-- **Complete calibrated slice lines at times `< -1/2`** (Theorem 15.50, the completeness of
`∇y∞_l` for `Δ ≥ 2`): as the last clause of `WindowLineData`, at every time `< -1/2`. -/
def PastSliceLines (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) : Prop :=
  ∀ t : I, (t : ℝ) < -1 / 2 → ∀ x : F.Slice t,
    (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart → ∀ l : Fin 2,
      ∃ γ : ℝ → F.Slice t, γ 0 = x ∧ (∀ σ, (⟨t, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) ∧
        LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, x⟩ + σ

/-- **The spacetime splitting of `ℛ_{<-1/2}` by `y∞`** (Bamler III line 7131; Theorem 15.50,
line 5343): the slice action `Ψ` and the coordinate `y∞` on the regular part at times `< -1/2`.
See the module docstring for the reading of each field. -/
structure IsPastSpacetimeSplitting (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin 2) → F.Slice t → F.Slice t) : Prop where
  /-- `ℛ_{<-1/2}` is invariant under the action. -/
  regular : ∀ x ∈ pastRegularPart F, ∀ v, pastSliceActionPoint Ψ v x ∈ F.regularPart
  /-- The action law at `0`. -/
  zero : ∀ x ∈ pastRegularPart F, Ψ x.time 0 x.point = x.point
  /-- The action law. -/
  add : ∀ x ∈ pastRegularPart F, ∀ v w,
    Ψ x.time (v + w) x.point = Ψ x.time v (Ψ x.time w x.point)
  /-- Joint continuity on `ℝ² × ℛ_{<-1/2}` (natural topology). -/
  continuousOn : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
    pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F)
  /-- Unit speed: `d_t(Ψ_v x, Ψ_w x) ≤ |v - w|`. -/
  lipschitz : ∀ x ∈ pastRegularPart F, LipschitzWith 1 fun v => Ψ x.time v x.point
  /-- `Ψ_v` maps a regular chart, over its open times `< -1/2`, onto a regular chart through a
  map of the carriers that is an isometry of every chart slice (`Ψ_v` commutes with `∂_𝔱`). -/
  chart : ∀ (c : F.RegularChart) (v : EuclideanSpace ℝ (Fin 2)),
    ∃ (c' : F.RegularChart) (f : c.Carrier → c'.Carrier),
      c.openTimes ∩ Iio (-1 / 2) ⊆ c'.times ∧
      (∀ (b : c.Carrier) (τ : c.times), (τ : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 →
        ∃ h : (τ : ℝ) ∈ c'.times,
          c'.toSpaceTime (f b, ⟨τ, h⟩) = pastSliceActionPoint Ψ v (c.toSpaceTime (b, τ))) ∧
      ∀ τ ∈ c.openTimes, τ < -1 / 2 → ∀ a b : c.Carrier,
        riemannianEDistOf (c'.metric τ) (f a) (f b) = riemannianEDistOf (c.metric τ) a b
  /-- `y∞ ∘ Ψ_v = y∞ + v`. -/
  shift : ∀ x ∈ pastRegularPart F, ∀ v (a : Fin 2),
    yinf a (pastSliceActionPoint Ψ v x) = yinf a x + v a
  /-- `y∞` is constant along chart worldlines at open times `< -1/2`. -/
  timeConst : ∀ (c : F.RegularChart) (b : c.Carrier) (τ τ' : c.times),
    (τ : ℝ) ∈ c.openTimes → (τ' : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 → (τ' : ℝ) < -1 / 2 →
    ∀ a, yinf a (c.toSpaceTime (b, τ)) = yinf a (c.toSpaceTime (b, τ'))
  /-- `y∞` is continuous on `ℛ_{<-1/2}`. -/
  continuousOn_coord : ∀ a, ContinuousOn (yinf a) (pastRegularPart F)
  /-- The identities `eq_y_infty_identities` at times `< -1/2`. -/
  identities : PastChartIdentities F yinf

end Vocabulary

/-! ## The frozen statement -/

/-- **The spacetime splitting `ℛ_{<-1/2} ≅ ℛ' × ℝ²` of the centred limit** (Bamler III,
`Lem_improve_rrm_10`, line 7131, `eq_RR_RR_star_R_n_2`; Theorem 15.50
`Thm_limit_from_strong_splitting`, TeX line 5331, its spacetime clause line 5343 and the
completeness proof lines 5390–5434; Proposition 16.1 `Prop_eps_reg_codim_2`, TeX line 5862,
with the corollary `Δ = 2` at line 5873). In the setting of the centred past rows
(`CentredPastRows`, the binders of (α3a′) up to the slab limit), with the Proposition 16.1
binder: for every subsequence `κ₁` there are `ξ`, a spacetime `y∞` on `R` tied along `κ₁ ∘ ξ` at
every regular point at time `< -1/2` (`CentredLimitPointTieAt`), and a slice action `Ψ` with
`IsPastSpacetimeSplitting R.flow y∞ Ψ`.

*Consumers.* (γ1a) `CentredWindowLimitLinesStatement`: restrict to the window
(`centredWindowLimitLines_of_spacetimeSplitting`). (A-closed)
`CentredLimitWindowComponentClosedStatement`: the splitting together with `hfib` (the completeness
of the level set at `-1/2`), as recorded in `Checks/ClaudeC/WindowSurvivorClosedToyRefute001.lean`.

*Not stronger than the paper.* Every clause is a clause of line 7131 / Theorem 15.50 at
`Δ = 2`: the identities and the tie (local smooth convergence `y_i → y∞` on `ℛ`), `Ψ` the
commuting complete flows of the parallel fields `∇y∞_l` (`[∂_𝔱, ∇y∞_l] = 0` from `∂_𝔱 y∞ = 0`
and `Ric(∇y∞_l) = 0`, the latter from `∇²y∞ = 0`). No survival of worldlines in time is
claimed. -/
def CentredLimitSpacetimeSplittingStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ (yinf : Fin 2 → R.flow.SpaceTime → ℝ)
        (Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t),
        (∀ x ∈ pastRegularPart R.flow,
          CentredLimitPointTieAt C (κ₁ ∘ ξ) (x.time : ℝ) (fun a => yinf a x) x) ∧
        IsPastSpacetimeSplitting R.flow yinf Ψ

end RicciFlow.Bamler.Structure
