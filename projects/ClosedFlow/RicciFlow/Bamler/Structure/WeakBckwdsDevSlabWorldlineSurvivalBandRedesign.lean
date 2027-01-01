/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineSurvivalFlatRedesign
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWARegularLeaves
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineBackwardProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPoleKernelGaussianProof

/-! # hsv on a radial band: the band redesign of the survival binder (job J624)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`) and l.7262–7277 (the far point `z'∞` with
`d_{W₁}(ν_{x∞;t*}, δ_{z'∞}) ≥ A/2`, `|y∞(z'∞)|² ≤ C`, and the Euclidean ball `B(z'∞, A')`);
the Claim `eq_tdrrm_q_bound`, l.5801–5806; `eq_q_infty_idenitities`, l.5753.

J607 found that hsv is used only to make the worldlines through a flat slice ball
`e(B̄(0, ρ'))` survive, and that those balls (from (B3-b), l.7262–7277) sit at cone radius
`≥ A₀ - C - C(n)`, i.e. in a radial band `q∞ ≥ q₀ > 0`. This file records the band and
restricts survival to it.

* **hsv_band** `WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement`: every regular point at a
  time in `[-131, -1]` lying in a row radial band `(q₀, G)`, `q₀ > 0`
  (`WeakBckwdsDevRadialBand`, the band of (B-2), (B-3)), survives over `(-132, -1/2)`. It is
  weaker than hsv (`weakBckwdsDevSlabLimitBandWorldlineSurvival_of_survival`).
* **(BM)** `WeakBckwdsDevSlabFarLimitFlatBandStatement`: the band membership of the flat slice
  ball. The (b-1′) output carries no information on `q∞`, and a flat ball alone does not give a
  band (at `θ = 2π` flat balls may contain regular axis points), so band membership is a named
  Prop, stated for every flat slice ball through the far-point limit. It does not change (b-1′).
* **(B3) over the band**: `weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival` (proved), the
  flow-box glue of J607 with the survivors' open set `V` taken from (BM).
* **hDevWA**: `weakBckwdsFlatDevelopmentWA_of_bandSurvival` (proved) over hB2, hsv_band, hFS
  (b-1′), (BM), hB3c, hKPlo′, hKPup; hFCQ (J558) and hCy (J592) are discharged.
* **hsv_band over its leaves**: `weakBckwdsDevSlabLimitBandWorldlineSurvival_of_children`
  (proved) over (B-1), (B-2), (B-3), (F1-R-band), (F1-0a), (F1-0b), (G-a), (G-b). (B-4) and the
  axis case (R0) of (F1-R) drop out. (F1-D) is the proved `weakBckwdsDevSlabRadiusDeath`.
* **(F1-R-band)** `WeakBckwdsDevSlabWorldlineBandForwardReachStatement` is proved
  (`weakBckwdsDevSlabWorldlineBandForwardReach_of_children`) over (B-2-fwd) and (B-3-fwd).
  (B-2-fwd) `WeakBckwdsDevSlabForwardSliceFloorStatement` is (B-2) on the window
  `(-132, -1/2)`: the frozen (B-2) stops at `-1`, and a first exit `T ∈ (-1, -1/2)` needs a floor
  at times in `(-1, T)`. (B-2) follows from (B-2-fwd)
  (`weakBckwdsDevSlabBackwardSliceFloor_of_forward`).

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Lem_tdrrm` (g) constant (only the
proved hypothesis-free `thm1560SlabRadiusDeath` through `weakBckwdsDevSlabRadiusDeath` and
`thm1560_exists_slabWindowRadius`), SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a,
`LemWeakBckwdsPseudo` or `CurvBall` lemma, `Box216BridgeTransport`, hDevWA, spine box, structure at
`Δ ≥ 3`, `d_s|ℛ = d_g`, single-circle link or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The band leaves -/

variable (E) in
/-- **(hsv_band) Worldlines in a radial band survive over the slab** (Bamler III, l.5826–5829
at `k = n - 2`, read on `{q∞ > 0}`; l.7186–7199). In the setting of hsv, every regular `x` at a
time in `[-131, -1]` lying in a row radial band `(q₀, G)` with `q₀ > 0` survives until every
time of `(-132, -1/2)`.

*Why true.* hsv restricted to band points (`..._of_survival`). Route without hsv
(`..._of_children`): backward by (B-1)–(B-3); forward by first exit, an exit `T < -1/2` being
excluded by (F1-R-band) + (F1-D) + (F1-0) against (F2-a) = (G-a) + (G-b). No axis case. -/
def WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
  ∀ q₀ G : ℝ, 0 < q₀ →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
    Ioo (-132 : ℝ) (-1 / 2) ⊆ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

/-- **hsv_band is weaker than hsv.** -/
theorem weakBckwdsDevSlabLimitBandWorldlineSurvival_of_survival
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E) :
    WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx _ _ _ _
  exact hsv n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx

variable (E) in
/-- **(BM) The flat slice ball at a far-point limit lies in a radial band** (Bamler III,
l.7262–7277: `|y∞(z'∞)|² ≤ C`, `d_{W₁}(ν_{x∞;t*}, δ_{z'∞}) ≥ A/2`, and the splitting
l.7186–7199; `eq_qi_def` at `i = ∞`, l.5748). Hypotheses of (B3-b). For every `C` and `ρ > 0`
there is `A₁` such that, along every `𝔽`-limit and every further subsequence, if the far points
(`∫ d dν ≥ A₁`, `≤ D'`, `|y| ≤ C`) converge within `Cr` to `q` at `s∞ ∈ [-131, -1]`, then for
every flat slice region `e : B(0, ρ) → c.Carrier` at `s∞` (smooth, injective, Euclidean for
`g'_{s∞}`) with `c(e w∞, s∞) = q`, `‖w∞‖ < 1`, and every `0 < ρ' < ρ`, some open
`V ⊇ e(B̄(0, ρ'))` has all its points `c(x, s∞)` in row radial bands `(q₀, G)` with `q₀ > 0`.

*Why true.* On `ℛ_{s∞} = M'∞ × ℝⁿ⁻²` (l.7187, `Δ = 2`) the limit radial function is
`q∞ = r²` (`r` the cone radius, `SplitConeLimitGen.radialPotential_cone` on the model), so
`√q∞` is `1`-Lipschitz along curves in `ℛ_{s∞}`. As in (b-1′): `W₁` continuity within `Cr`,
`Var ≤ H_n |s∞|` and `|y∞(q)| ≤ C` give `√q∞(q) ≥ A₁ - C - C(n, L)`. The `e`-image of the
segment from `w∞` to `w` has `g'_{s∞}`-length `< ρ + 1`, so `√q∞ ≥ 2` on `e(B(0, ρ))` once
`A₁ ≥ C + C(n, L) + ρ + 3`. Take `V = {x | q∞(c(x, s∞)) > 1}`: open (continuity of `q∞` on
`ℛ`), and at each of its points row approximants converge within `Cr` with `qᵢ → q∞ > 1`,
`fᵢ → f∞` (Bamler II Theorem 9.31), giving the band `(1/2, f∞ + 1)`. At `θ = 2π` the axis is
regular, which is why the band is not implied by flatness alone. Size: 250–350 (split:
`√q∞(q)` lower bound; `1`-Lipschitz on `ℛ_{s∞}`; open set and row band).

*Refute note.* Flat tori of growing size: static `ℝⁿ`, `q∞(x) = |x'|²` for the `ℝ²` factor;
the far points have `|x'| → ∞`, so `V` is the complement of a tube around the axis. -/
def WeakBckwdsDevSlabFarLimitFlatBandStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C ρ : ℝ, 0 < ρ → ∃ A₁ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
  ∀ (c : Rl.flow.RegularChart) (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
    (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hslim : slim ∈ c.times),
    ‖wlim‖ < 1 → LimitChartFlatStaticRegion c e ρ slim slim →
    c.toSpaceTime (e wlim, ⟨slim, hslim⟩) = q →
  ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ →
    ∃ V : Set c.Carrier, IsOpen V ∧ e '' Metric.closedBall 0 ρ' ⊆ V ∧
      ∀ x ∈ V, ∃ q₀ G : ℝ, 0 < q₀ ∧
        WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
          (c.toSpaceTime (x, ⟨slim, hslim⟩)) q₀ G

variable (E) in
/-- **(B-2-fwd) `r̃ ≥ c √q∞` on a radial band, up to time `-1/2`** (Bamler III, Claim
`eq_tdrrm_q_bound`, l.5801–5806; `Lem_tdrrm` (a)). (B-2) with the window `(-132, -1]` replaced
by `(-132, -1/2)`: for every selected radius `r̃`, `q₀ > 0` and `G` there is `ρ > 0` with
`r̃(z) ≥ ρ` at every regular `z` with `𝔱(z) ∈ (-132, -1/2)` in the band `(q₀, G)`.

*Why true.* The argument of (B-2) verbatim: `τ = |𝔱(z)| ∈ (1/2, 132)` keeps the pole scale
comparable to `1`, `fᵢ ≤ G` puts the approximants in `P*(xᵢ, Tᵢ; A(G, Y))`,
`Prop_extending_splitting_maps_almost_radial` and `Aspt_working_ass` at `Δ = 2` give
`r_Rm ≥ εβλ`, `λ = min(√q₀/4, 1/2)`, and (a) passes it to `r̃`; the row windows
`[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` contain `(-132, -1/2)` eventually. It implies (B-2)
(`weakBckwdsDevSlabBackwardSliceFloor_of_forward`). Size: 250–350 (as (B-2); prove this one
instead of (B-2)). -/
def WeakBckwdsDevSlabForwardSliceFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (κ : ℕ → ℕ) (Rad : Rl.flow.SpaceTime → ℝ≥0∞),
    Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ Rad →
  ∀ q₀ G : ℝ, 0 < q₀ →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Rl.flow.SpaceTime, z ∈ Rl.flow.regularPart →
    (z.time : ℝ) ∈ Ioo (-132 : ℝ) (-1 / 2) →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) z q₀ G →
    ENNReal.ofReal ρ ≤ Rad z

variable (E) in
/-- **(B-3-fwd) The radial band passes forwards along `∂_𝔱`, up to time `-1/2`** (Bamler III,
`eq_q_infty_idenitities`, l.5753, `∂_𝔱 q∞ = 0`, and l.5828, `∂_𝔱 y∞ = 0`). The forward twin of
(B-3): for a regular `x` with `𝔱(x) ∈ [-131, -1]` in the band `(q₀, G)`, `q₀ > 0`, there is `G'`
such that every point `x(σ)` of its forward worldline, at a survival time
`σ ∈ [𝔱(x), -1/2)`, lies in the band `(q₀/2, G')`.

*Why true.* As (B-3): on `ℛ`, `q∞(x(σ)) = q∞(x)`, `|y∞(x(σ))| = |y∞(x)|`, and
`f∞(x(σ)) - W∞ = |𝔱(x)| (f∞(x) - W∞) / |σ| ≤ 262 (f∞(x) - W∞)` since `|σ| > 1/2` and
`|𝔱(x)| ≤ 131` (forward the potential grows, so the cap `-1/2` is needed); row values along
families converging to `x(σ)` (Bamler II Theorem 9.31) give the band `(q₀/2, W∞ + 262(G - W∞)
+ 1)`. Size: 200–300 (the same proof as (B-3) with the time cap). -/
def WeakBckwdsDevSlabForwardBandInvariantStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart),
  ∀ x : Rl.flow.regularPart, ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
  ∀ q₀ G : ℝ, 0 < q₀ →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
  ∃ G' : ℝ, ∀ σ ∈ Ico ((x : Rl.flow.SpaceTime).time : ℝ) (-1 / 2),
    σ ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
      ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val (q₀ / 2) G'

variable (E) in
/-- **(F1-R-band) Forward reach for band points** (Bamler III, l.5826–5829 with `Lem_tdrrm` (g),
l.4752–4760, and the Claim l.5801–5806). (F1-R) for a regular `x` in a band `(q₀, G)`,
`q₀ > 0`, and an exit time `T < -1/2`: if `x` survives on `[𝔱(x), T)` but not until `T`, then
for some selected radius `r̃` there are `σ ∈ [𝔱(x), T)` and `r > 0` with `r ≤ r̃(x(σ))` and
`T - σ < r²`.

*Why true.* Proved over (B-2-fwd) and (B-3-fwd)
(`weakBckwdsDevSlabWorldlineBandForwardReach_of_children`): the band passes forward, the floor
`ρ` holds along the worldline before `T`, and `σ = max 𝔱(x) (T - ρ²/2)`. -/
def WeakBckwdsDevSlabWorldlineBandForwardReachStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
  ∀ q₀ G : ℝ, 0 < q₀ →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
    ∀ T : ℝ, ((x : Rl.flow.SpaceTime).time : ℝ) < T → T < -1 / 2 →
      Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      T ∉ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      ∃ (κ : ℕ → ℕ) (Rad : Rl.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ Rad ∧
        ∃ σ r : ℝ, σ ∈ Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ∧ 0 < r ∧ T - σ < r ^ 2 ∧
          ENNReal.ofReal r ≤
            Rad ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

/-! ## Small reductions -/

/-- **(B-2) from (B-2-fwd)**: `(-132, -1] ⊆ (-132, -1/2)`. -/
theorem weakBckwdsDevSlabBackwardSliceFloor_of_forward
    (hF : WeakBckwdsDevSlabForwardSliceFloorStatement.{u} E) :
    WeakBckwdsDevSlabBackwardSliceFloorStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad q₀ G hq₀
  obtain ⟨ρ, hρ, hf⟩ :=
    hF n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad q₀ G hq₀
  exact ⟨ρ, hρ, fun z hz hzt hb => hf z hz ⟨hzt.1, by linarith [hzt.2]⟩ hb⟩

/-- **(F1-R-band) over (B-2-fwd) and (B-3-fwd).** (B-3-fwd) puts `x(σ)`, `σ ∈ [𝔱(x), T)`, in
the band `(q₀/2, G')`; (B-2-fwd) gives a floor `ρ` of a selected radius there; take
`σ = max 𝔱(x) (T - ρ²/2)` and `r = ρ`. -/
theorem weakBckwdsDevSlabWorldlineBandForwardReach_of_children
    (hFl : WeakBckwdsDevSlabForwardSliceFloorStatement.{u} E)
    (hB3f : WeakBckwdsDevSlabForwardBandInvariantStatement.{u} E) :
    WeakBckwdsDevSlabWorldlineBandForwardReachStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb T hxT hT hIco hTS
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  obtain ⟨G', hG'⟩ :=
    hB3f n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀ hb
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
  obtain ⟨ρ, hρ, hfloor⟩ :=
    hFl n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad (q₀ / 2) G'
      (half_pos hq₀)
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  set σ := max ((x : Rl.flow.SpaceTime).time : ℝ) (T - ρ ^ 2 / 2) with hσdef
  have hσI : σ ∈ Ico ((x : Rl.flow.SpaceTime).time : ℝ) T :=
    ⟨le_max_left _ _, max_lt hxT (by linarith)⟩
  have hσS : σ ∈ 𝓢.survivalTimes x := hIco hσI
  have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
    have h1 := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h1
  refine ⟨κ, Rad, hRad, σ, ρ, hσI, hρ, ?_, ?_⟩
  · have : T - ρ ^ 2 / 2 ≤ σ := le_max_right _ _
    linarith
  · refine hfloor _ (𝓢.survivalPoint x σ).2 ?_ (hG' σ ⟨hσI.1, hσI.2.trans hT⟩ hσS)
    rw [htime]
    exact ⟨by linarith [hx.1, hσI.1], hσI.2.trans hT⟩

/-- **The first exit time below a cap.** The variant of `weakBckwdsDev_mem_of_no_first_exit`
whose exit hypothesis is only needed at times `T ≤ s` (apply it to `S ∪ (s, ∞)`). -/
theorem weakBckwdsDev_mem_of_no_first_exit_le {S : Set ℝ} {t s : ℝ} (ht : t ∈ S)
    (hopen : ∀ σ ∈ S, σ < 0 → S ∈ 𝓝 σ) (hts : t ≤ s) (hs0 : s < 0)
    (hexit : ∀ T, t < T → T ≤ s → Ico t T ⊆ S → T ∉ S → False) : s ∈ S := by
  have hmem := weakBckwdsDev_mem_of_no_first_exit (S := S ∪ Ioi s) (Or.inl ht)
    (fun σ hσ hσ0 => hσ.elim (fun h => mem_of_superset (hopen σ h hσ0) subset_union_left)
      (fun h => mem_of_superset (isOpen_Ioi.mem_nhds h) subset_union_right)) hts hs0
    (fun T htT _ hIco hTS => by
      have hTs : T ≤ s := not_lt.1 fun h => hTS (Or.inr h)
      refine hexit T htT hTs (fun σ hσ => ?_) fun h => hTS (Or.inl h)
      exact (hIco hσ).resolve_right fun h => absurd (mem_Ioi.1 h) (not_lt.2 (hσ.2.le.trans hTs)))
  exact hmem.resolve_right (lt_irrefl s)

/-! ## hsv_band over its leaves -/

/-- **hsv_band over (B-1), (B-2), (B-3), (F1-R-band), (F1-0a), (F1-0b), (G-a), (G-b).**
Backward: the band branch of `weakBckwdsDevSlabWorldlineBackward_of_children`. Forward: first
exit `T < -1/2`; (F2-a) = (G-a) + (G-b) gives a later `x''` whose kernel does not vanish, while
(F1-R-band), the proved (F1-D) and (F1-0) = (F1-0a) + (F1-0b) make it vanish (the body of
`weakBckwdsDevSlabWorldlineDeathKernel_of_children`). -/
theorem weakBckwdsDevSlabLimitBandWorldlineSurvival_of_children
    (hB1 : WeakBckwdsDevSlabBackwardRadiusStepStatement.{u} E)
    (hFl : WeakBckwdsDevSlabBackwardSliceFloorStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabBackwardBandInvariantStatement.{u} E)
    (hR : WeakBckwdsDevSlabWorldlineBandForwardReachStatement.{u} E)
    (hrep : WeakBckwdsDevSlabKernelReproductionStatement.{u} E)
    (hub : WeakBckwdsDevSlabKernelUniformBoundStatement.{u} E)
    (hpos : WeakBckwdsDevSlabPoleKernelPosStatement.{u} E)
    (hst : WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E) :
    WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb s hs
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  have h0 : ((x : Rl.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h1 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h1
  rcases le_total s ((x : Rl.flow.SpaceTime).time : ℝ) with hle | hle
  · obtain ⟨G', hG'⟩ :=
      hB3 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀ hb
    have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop
        (𝓝 0) :=
      (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
    obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
    obtain ⟨ρ, hρ, hfloor⟩ :=
      hFl n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad (q₀ / 2) G'
        (half_pos hq₀)
    refine weakBckwdsDev_Ioc_subset_of_backward_step h0
      (pow_pos (lt_min hρ one_pos) 2) (fun σ hσS hσ => ?_) ⟨hs.1, hle⟩
    have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
      have h1 := 𝓢.time_survivalPoint hσS
      rwa [regularPartSpacetime_time] at h1
    refine hB1 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat κ Rad hRad
      x hx σ hσS hσ (min ρ 1) (lt_min hρ one_pos) (min_le_right _ _) ?_
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      (hfloor _ (𝓢.survivalPoint x σ).2 ?_ (hG' σ hσ hσS))
    rw [htime]
    exact ⟨hσ.1, hσ.2.trans hx.2⟩
  · refine weakBckwdsDev_mem_of_no_first_exit_le h0
      (fun σ hσ hσ0 => weakBckwdsDev_survivalTimes_mem_nhds hσ
        (by rw [hlim.2.1]; exact Iic_mem_nhds hσ0)) hle (by linarith [hs.2]) ?_
    intro T hxT hTs hIco hTS
    have hT : T < -1 / 2 := lt_of_le_of_lt hTs hs.2
    have hT0 : T < 0 := by linarith
    obtain ⟨x'', hx'', hnot⟩ :=
      weakBckwdsDevSlabWorldlineKernelPersists_of_gaussian
        (weakBckwdsDevSlabPoleKernelGaussian_of_children hpos hst) n hn h2 Y X D ε y U ψ h t ht
        L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx T hxT hT0 hIco
    apply hnot
    obtain ⟨κ, Rad, hRad, σ, r, hσI, hr, hTσ, hσR⟩ :=
      hR n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀ hb
        T hxT hT hIco hTS
    have hσS : σ ∈ 𝓢.survivalTimes x := hIco hσI
    set z := 𝓢.survivalPoint x σ
    have hzt : ((z : Rl.flow.SpaceTime).time : ℝ) = σ := by
      have hz := 𝓢.time_survivalPoint hσS
      rwa [regularPartSpacetime_time] at hz
    have hIcoz : Ico ((z : Rl.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes z := by
      intro s' hs'
      obtain ⟨w, hw⟩ := hIco ⟨by linarith [hs'.1, hσI.1], hs'.2⟩
      exact (survivesTo_survivalPoint_of_survivesTo hσS hw).mem_survivalTimes
    have hTSz : T ∉ 𝓢.survivalTimes z := fun hT' => hTS (thm1560_survivalTimes_subset hσS hT')
    refine weakBckwdsDevSlabKernelVanishLaterBase_of_children hrep hub n hn h2 Y X D ε y U ψ h t
      ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x T hT0 ?_ x'' hx''
    intro x''' hx1 hx2
    have hDz := weakBckwdsDevSlabRadiusDeath n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr
      hlim hI hIn hcompat κ Rad hRad z r T hr hσR (by rw [hzt]; exact hσI.2) hT0
      (by rw [hzt]; exact hTσ) hIcoz hTSz x''' hx1 hx2
    intro ε' hε'
    obtain ⟨δ', hδ', hh⟩ := hDz ε' hε'
    refine ⟨δ', hδ', fun s' hsT w hw v hv => ?_⟩
    rw [mem_singleton_iff] at hw
    subst hw
    exact hh s' hsT z (mem_singleton z) v (survivesTo_survivalPoint_of_survivesTo hσS hv)

/-- **hsv_band over its eight open leaves**: (B-1), (B-2-fwd), (B-3), (B-3-fwd), (F1-0a),
(F1-0b), (G-a), (G-b). -/
theorem weakBckwdsDevSlabLimitBandWorldlineSurvival_of_leaves
    (hB1 : WeakBckwdsDevSlabBackwardRadiusStepStatement.{u} E)
    (hFl : WeakBckwdsDevSlabForwardSliceFloorStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabBackwardBandInvariantStatement.{u} E)
    (hB3f : WeakBckwdsDevSlabForwardBandInvariantStatement.{u} E)
    (hrep : WeakBckwdsDevSlabKernelReproductionStatement.{u} E)
    (hub : WeakBckwdsDevSlabKernelUniformBoundStatement.{u} E)
    (hpos : WeakBckwdsDevSlabPoleKernelPosStatement.{u} E)
    (hst : WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E) :
    WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E :=
  weakBckwdsDevSlabLimitBandWorldlineSurvival_of_children hB1
    (weakBckwdsDevSlabBackwardSliceFloor_of_forward hFl) hB3
    (weakBckwdsDevSlabWorldlineBandForwardReach_of_children hFl hB3f) hrep hub hpos hst

/-! ## (B3) and hDevWA over hsv_band -/

/-- **(B3) over hsv_band, (b-1′), (BM) and (B3-c).** As
`weakBckwdsDevSlabFarLimitFlatRegion_of_children`, with (B3-b) from (b-1′)
(`weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'`) at `A₀`, (BM) at `ρ = 4R + 3` at `A₁`
(the far points satisfy both for `max A₀ A₁`), and (B3-a) replaced by J607's flow box
`weakBckwdsDev_worldlineChart_of_survivalOn` over the open band set `V` of (BM), whose points
survive by hsv_band. -/
theorem weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall' hFS n hdim h2n Y X D ε
    y U ψ hrows t ht L hL C R hR
  obtain ⟨A₁, hA₁⟩ := hBM n hdim h2n Y X D ε y U ψ hrows t ht L hL C (4 * R + 3) (by linarith)
  refine ⟨max A₀ A₁, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim => ?_⟩
  obtain ⟨κ, hκ, slim, q, hslI, hqt, hst, hconv⟩ :=
    hC n hdim h2n Y X D ε y U ψ hrows t ht L hL D' ξ hξ hD s₀ z hs₀ hup κ₀ Rl Cr hlim
  obtain ⟨c, e, wl, hsl, hwl, hflat, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ (fun k => (le_max_left _ _).trans (hlo k)) hup hy κ₀ Rl Cr hlim κ hκ
      slim q hslI hqt hst hconv
  obtain ⟨V, hVo, hKV, hVb⟩ :=
    hA₁ D' ξ hξ hD s₀ z hs₀ (fun k => (le_max_right _ _).trans (hlo k)) hup hy κ₀ Rl Cr hlim κ
      hκ slim q hslI hqt hst hconv c e wl hsl hwl hflat hq (4 * R + 2) (by linarith)
      (by linarith)
  have hT : Rl.times = Iic 0 := hlim.2.1
  have hI : Rl.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIn : Rl.times.Nontrivial := by
    rw [hT]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hVs : ∀ x ∈ V, ∀ p : Rl.flow.regularPart,
      (p : Rl.flow.SpaceTime) = c.toSpaceTime (x, ⟨slim, hsl⟩) →
      Ioo (-132 : ℝ) (-1 / 2) ⊆ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes p := by
    intro x hx p hp
    obtain ⟨q₀, G, hq₀, hb⟩ := hVb x hx
    refine hsb n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat p
      (by rw [hp]; exact hslI) q₀ G hq₀ ?_
    rw [hp]
    exact hb
  have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈
      Metric.closedBall 0 (4 * R + 2) :=
    Metric.mem_closedBall_self (by linarith)
  have hso : slim ∈ c.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c (e 0, ⟨slim, hsl⟩)
      (weakBckwdsDevSlabLimitChartRegular n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl
        Cr hlim c slim hsl hslI (e 0))
  obtain ⟨c', hsl', f, hint, hf, hfc, hfm⟩ :=
    weakBckwdsDev_worldlineChart_of_survivalOn hT hI hIn hcompat
      (fun c₁ s hs hs0 q' => weakBckwdsDevSlabLimitRegularRicciFlat hrows L hξ hD hlim c₁ s hs
        hs0 q') c slim hsl hslI hso V hVo (e 0) (hKV ⟨0, h0, rfl⟩) hVs
  obtain ⟨he, hinj, hmet⟩ := hflat
  have hbsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2) ⊆
      Metric.ball 0 (4 * R + 3) := Metric.ball_subset_ball (by linarith)
  have hball : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2),
      e w ∈ V := fun w hw => hKV ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  have hwl' : wl ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2) := by
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨κ, hκ, c', f ∘ e, wl, slim, hsl', hint, hslI, hwl,
    ⟨hf.comp (he.mono hbsub) hball, ?_, ?_⟩, hst, ?_⟩
  · intro w hw w' hw' hww
    refine hinj (hbsub hw) (hbsub hw') ?_
    have hc : c.toSpaceTime (e w, ⟨slim, hsl⟩) = c.toSpaceTime (e w', ⟨slim, hsl⟩) := by
      rw [← hfc _ (hball w hw), ← hfc _ (hball w' hw')]
      exact congrArg (fun z => c'.toSpaceTime (z, ⟨slim, hsl'⟩)) hww
    exact congrArg Prod.fst (c.injective_toSpaceTime hc)
  · intro s hs w hw u
    have hde : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓡 c.dim)
        e w :=
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hbsub hw))).mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) f (e w) :=
      (hf.contMDiffAt (hVo.mem_nhds (hball w hw))).mdifferentiableAt (by simp)
    rw [mfderiv_comp w hdf hde]
    exact (hfm s hs (e w) (hball w hw)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓡 c.dim) e w u)).trans
      (hmet slim ⟨le_rfl, le_rfl⟩ w (hbsub hw) u)
  · rw [Function.comp_apply, hfc _ (hball wl hwl'), hq]
    exact hconv

/-- **hDevWA over hsv_band: seven open binders** (hB2, hsv_band, hFS (b-1′), (BM), hB3c,
hKPlo′, hKPup). The body of `weakBckwdsFlatDevelopmentWA_of_flatSurvival` with (B3) from
`weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival`, hFCQ from J558
`weakBckwdsDevStaticConeFarPoleSecondMoment` and hCy from J592
`weakBckwdsDevFarCentreCoordBound`. -/
theorem weakBckwdsFlatDevelopmentWA_of_bandSurvival
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let hFCQ := weakBckwdsDevStaticConeFarPoleSecondMoment (E := E)
  let e12 := weakBckwdsDevFarCentreEarlyChart_of_coordBound weakBckwdsDevFarCentreCoordBound
    (weakBckwdsDevStaticConeFarPointLimit_of_slabLimit
      (weakBckwdsDevSlabLimit_of_flatRegion hB2
        (weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival hsb hFS hBM hB3c)))
  let hSC := weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart e12
  let hFarCoord := weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI
    (weakBckwdsDevFarWorldlineCurv_of_farEarlyChart
      (weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart e12))
    RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound
  let hJ := weakBckwdsDevRowLocalJetBoundC3'_of_readEq (limitRowLaplacianReadEqFormula (E := E))
  let hR := limitRowScalarJetOnCompact_of_chartBall (limitRowScalarJetChartBall (E := E))
  let fc := weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ
  let sc := weakBckwdsDevStaticConeFarFlat_of_flatRegion hB2
    (weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival hsb hFS hBM hB3c)
  let fx := weakBckwdsDevStaticConeFarKernel_of_children
    (weakBckwdsDevStaticConeFarKernelPersist_of_children' hKPlo' hKPup fc) fc
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hR.1 hR.2, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'
    (weakBckwdsDevWideSlabWorldlineChart_of_children
      (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx)
      (weakBckwdsDevWideSlabFarChart_of_staticCone sc))
    (weakBckwdsDevWideSlabCentreDrift_of_children
      (weakBckwdsDevWideSlabCentreCurv_of_staticCone sc fx) weakBckwdsDevWideSlabRowDrift)
    hSC
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
      (weakBckwdsDevFarKernelMassBall_of_children
        (weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx) weakBckwdsDevFarPStarContainment))
    hFarCoord lip.1 lip.2.1 lip.2.2 limitRowBackwardBallVolumeFloor
    weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
    weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'

/-- **hDevWA over the band leaves.** `weakBckwdsFlatDevelopmentWA_of_bandSurvival` with
hsv_band from `weakBckwdsDevSlabLimitBandWorldlineSurvival_of_leaves`. Open: hB2, hFS (b-1′),
(BM), hB3c, hKPlo′, hKPup and the eight hsv_band leaves. -/
theorem weakBckwdsFlatDevelopmentWA_of_bandLeaves
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hB1 : WeakBckwdsDevSlabBackwardRadiusStepStatement.{u} E)
    (hFl : WeakBckwdsDevSlabForwardSliceFloorStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabBackwardBandInvariantStatement.{u} E)
    (hB3f : WeakBckwdsDevSlabForwardBandInvariantStatement.{u} E)
    (hrep : WeakBckwdsDevSlabKernelReproductionStatement.{u} E)
    (hub : WeakBckwdsDevSlabKernelUniformBoundStatement.{u} E)
    (hpos : WeakBckwdsDevSlabPoleKernelPosStatement.{u} E)
    (hst : WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandSurvival hB2
    (weakBckwdsDevSlabLimitBandWorldlineSurvival_of_leaves hB1 hFl hB3 hB3f hrep hub hpos hst)
    hFS hBM hB3c hKPlo' hKPup

end RicciFlow.Bamler.Structure
