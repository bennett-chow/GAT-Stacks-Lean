/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabStaticProductTwo
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineKernelPersistsProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPoleKernelPosProof
import RicciFlow.Bamler.Structure.LimitRowTraceTimeMeasurability
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabBackwardSliceFloorProof

/-! # (SP2-fwd) forward survival of band points on `[𝔱(x), 0)` (job J771)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_limit_from_almost_cone` at
`k = n - 2`, l.5812–5833 (the Claim, `eq_q_infty_idenitities`, and "any such trajectory is
defined over `ℝ₋`"); `Lem_tdrrm` (g), l.4752–4760.

* **(SP2-fwd)** `WeakBckwdsDevSlabStaticProductTwoForwardStatement` (J764) is proved here over
  four named children: `weakBckwdsDevSlabStaticProductTwoForward_of_children`.
* The argument is the forward branch of `weakBckwdsDevSlabLimitBandWorldlineSurvival_of_children`
  (J624) with the window `x ∈ [-131, -1]`, `T < -1/2` replaced by `𝔱(x) < 0`, `T < 0`. A first
  exit `T < 0` is impossible: the pole kernel `K(o; ·)` stays bounded below along `[𝔱(x), T)`
  (the proved (F2-a) Gaussian form, window-free here as
  `weakBckwdsDevSlabWorldlineKernelPersistsWide`), while (F1-R-w), the proved (F1-D)
  `weakBckwdsDevSlabRadiusDeath` and (F1-0) make it tend to `0`.
* (F1-R-w) `WeakBckwdsDevSlabWideForwardReachStatement` is proved
  (`weakBckwdsDevSlabWideForwardReach_of_children`) over
  (FL-w) `WeakBckwdsDevSlabWideSliceFloorStatement` (the (B-2-fwd) floor on a compact window
  `[a, b] ⊂ (-∞, 0)`) and (BI-w) `WeakBckwdsDevSlabWideForwardBandInvariantStatement` (the
  (B-3-fwd) band invariance up to any `b < 0`).
* (FL-w) is proved (`weakBckwdsDevSlabWideSliceFloor_of_children`) over (FL-w-row)
  `WeakBckwdsDevSlabWideSliceRowFloorStatement` (the (F2-i) row floor on `[a, b]`) and the
  existing (F2-ii) `Thm1560SlabRadiusCompareAwayStatement`.
* Open leaves (`weakBckwdsDevSlabStaticProductTwoForward_of_leaves`): (FL-w-row), (F2-ii),
  (BI-w), and the existing (F1-0a) `WeakBckwdsDevSlabKernelReproductionStatement`, (F1-0b)
  `WeakBckwdsDevSlabKernelUniformBoundStatement`. (G-a) `weakBckwdsDevSlabPoleKernelPos` and
  (G-b) `weakBckwdsDevSlabPotentialSelfSimilar` are proved and used.

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Box216BridgeTransport`, hDevWA,
spine box, CSR(n, Δ ≥ 3), structure theory at `Δ ≥ 3`, SC, SC-a, FX, WC1, WC2, PW-*, K′, D,
D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` leaves, `Thm1569PoleNashConvergenceStatement`,
`Thm1569PoleTopSingularNullStatement`, `d_s|ℛ = d_g`, single-circle link or time-shift
invariance. The (F2-a) witness is obtained once, inside one proof. hKSL is not touched.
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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two new children -/

variable (E) in
/-- **(FL-w) `r̃ ≥ ρ` on a radial band over a compact window of `(-∞, 0)`** (Bamler III, Claim
`eq_tdrrm_q_bound`, l.5801–5806 and l.5812–5822 at `Δ = 2`; `Lem_tdrrm` (a)). (B-2-fwd)
`WeakBckwdsDevSlabForwardSliceFloorStatement` with the window `(-132, -1/2)` replaced by any
`[a, b]`, `b < 0`: for every selected radius `r̃`, `q₀ > 0`, `G` and `a ≤ b < 0` there is
`ρ > 0` with `r̃(z) ≥ ρ` at every regular `z` with `𝔱(z) ∈ [a, b]` in the band `(q₀, G)`.

*Why true.* The argument of (B-2-fwd): `τ = |𝔱(z)| ∈ [|b|, |a|]` keeps the pole scale
comparable to `1` (constants now depend on `a`, `b`), `fᵢ ≤ G` puts the approximants in
`P*(xᵢ, Tᵢ; A(G, Y, a, b))`, `Prop_extending_splitting_maps_almost_radial` and `Aspt_working_ass`
at `Δ = 2` (`workingAssumptionTwo`) give `r_Rm ≥ εβλ` with `λ` depending on `q₀`, `a`, `b`,
and (a) passes it to `r̃`; `𝔱(z) + ρ²/4 ≤ b/2 < 0` keeps the comparison away from time `0`
(`Thm1560SlabRadiusCompareAwayStatement`). The row windows `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` contain
`[a, b]` eventually. *Refute note.* Static cone `C(S¹_θ) × ℝⁿ⁻²`: band points sit at cone
radius `≥ √q₀`, where `r_Rm ≥ c √q₀`; no floor is claimed near time `0` or at `-∞`. Size:
250–350 (the proof of (B-2-fwd), `weakBckwdsDevSlabForwardSliceFloor_of_children`, with the
window as a parameter). -/
def WeakBckwdsDevSlabWideSliceFloorStatement : Prop :=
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
  ∀ q₀ G a b : ℝ, 0 < q₀ → b < 0 →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Rl.flow.SpaceTime, z ∈ Rl.flow.regularPart →
    (z.time : ℝ) ∈ Icc a b →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) z q₀ G →
    ENNReal.ofReal ρ ≤ Rad z

variable (E) in
/-- **(BI-w) The radial band passes forwards along `∂_𝔱` up to any `b < 0`** (Bamler III,
`eq_q_infty_idenitities`, l.5753, `∂_𝔱 q∞ = 0`, and l.5828, `∂_𝔱 y∞ = 0`). (B-3-fwd)
`WeakBckwdsDevSlabForwardBandInvariantStatement` with `𝔱(x) ∈ [-131, -1]`, cap `-1/2` replaced
by `𝔱(x) < 0`, cap `b < 0`: for a regular `x` in the band `(q₀, G)`, `q₀ > 0`, and `b < 0`
there is `G'` such that `x(σ)` lies in the band `(q₀/2, G')` at every survival time
`σ ∈ [𝔱(x), b]`.

*Why true.* As (B-3-fwd): on `ℛ`, `q∞(x(σ)) = q∞(x)`, `|y∞(x(σ))| = |y∞(x)|`, and
`f∞(x(σ)) - W∞ = |𝔱(x)| (f∞(x) - W∞) / |σ| ≤ (|𝔱(x)| / |b|) (G - W∞)`; row values along
families converging to `x(σ)` (Bamler II Theorem 9.31) give the band
`(q₀/2, W∞ + (|𝔱(x)|/|b|)(G - W∞) + 1)`. Static flat model: `G' ≈ G |𝔱(x)|/|b|`. Size:
200–300 (the proof of (B-3-fwd) with `b` as a parameter). -/
def WeakBckwdsDevSlabWideForwardBandInvariantStatement : Prop :=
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
  ∀ x : Rl.flow.regularPart, ((x : Rl.flow.SpaceTime).time : ℝ) < 0 →
  ∀ q₀ G : ℝ, 0 < q₀ →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
  ∀ b : ℝ, b < 0 →
  ∃ G' : ℝ, ∀ σ ∈ Icc ((x : Rl.flow.SpaceTime).time : ℝ) b,
    σ ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
      ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val (q₀ / 2) G'

/-! ## (FL-w) over a row floor and (F2-ii) -/

variable (E) in
/-- **(FL-w-row) The row floor of the slab radius over a compact window of `(-∞, 0)`** (Bamler
III, Claim `eq_tdrrm_q_bound`, l.5801–5835, at the row level;
`Prop_extending_splitting_maps_almost_radial`; `Aspt_working_ass` at `Δ = 2`). (F2-i)
`WeakBckwdsDevSlabSliceRowFloorStatement` with the window `(-132, -1/2)` replaced by `[a, b]`,
`b < 0`: for `q₀ > 0`, `G` and `b < 0` there is `c > 0` such that along every band family of
row points converging within `Cr` to a regular `z` with `𝔱(z) ∈ [a, b]` the slab radii are
eventually `≥ c`.

*Why true.* The argument of (F2-i) with constants depending on `(q₀, G, Y, a, b)`: `fᵢ ≤ G`
puts the family in `P*(xᵢ, Tᵢ; A)` at pole scale `√|𝔱(z)| ∈ [√|b|, √|a|]`; the time cap
`Tᵢ + sₘ ≤ Tᵢ + b/2` holds eventually; the rows are `εᵢ`-static on
`[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ] ⊇ [Tᵢ + a - 1, Tᵢ + b/2]` eventually; `workingAssumptionTwo` gives
`r_Rm ≥ ηβλ`, which the slab radius dominates. *Refute note.* Static flat cone rows:
`r_Rm ≈ c √q ≥ c √q₀` at every time. Size: 250–350 (as (F2-i), window as a parameter). -/
def WeakBckwdsDevSlabWideSliceRowFloorStatement : Prop :=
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
  ∀ q₀ G a b : ℝ, 0 < q₀ → b < 0 →
  ∃ c : ℝ, 0 < c ∧ ∀ z : Rl.flow.SpaceTime, z ∈ Rl.flow.regularPart →
    (z.time : ℝ) ∈ Icc a b →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin Cr κ s p z →
      (∀ᶠ m in atTop,
        q₀ ≤ (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).radial (y (L.subsequence (ξ (κ₀ (κ m)))))
          ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).T + s m) (p m) ∧
        kernelPotential (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).S.base.metric
          (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).K
          ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).T + s m)
          (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).T
          (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).p (p m) ≤ G) →
      ∀ᶠ m in atTop, ENNReal.ofReal c ≤
        selbrSlabRadius (weakBckwdsDevSlabRows h L hξ hD) Rl (κ₀ (κ m)) (p m) (s m)

/-- **(FL-w) over (FL-w-row) and (F2-ii) `Thm1560SlabRadiusCompareAwayStatement`.** The band
family of `z` has slab radii `≥ c ≥ r := min(c, min(1/2, -b))`; `𝔱(z) ≤ b` gives
`𝔱(z) + r²/4 < 0`, so the proved transfer `thm1560_ofReal_half_le_slabRadius_of_family_away`
gives `r̃(z) ≥ r/2`, as in `weakBckwdsDevSlabForwardSliceFloor_of_children`. -/
theorem weakBckwdsDevSlabWideSliceFloor_of_children
    (hrow : WeakBckwdsDevSlabWideSliceRowFloorStatement.{u} E)
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E) :
    WeakBckwdsDevSlabWideSliceFloorStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad q₀ G a b hq₀ hb
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim q₀ G a b hq₀ hb
  set r : ℝ := min c (min (1 / 2) (-b)) with hrdef
  have hr : 0 < r := lt_min hc (lt_min one_half_pos (by linarith))
  refine ⟨r / 2, half_pos hr, fun z hz hzt hband => ?_⟩
  obtain ⟨κb, s, p, hκb, hconv, hbev⟩ := hband
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hz0 : (z.time : ℝ) < 0 := lt_of_le_of_lt hzt.2 hb
  have hrt : (z.time : ℝ) + r ^ 2 / 4 < 0 := by
    have h1 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : r ≤ -b := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : r ^ 2 ≤ -b / 2 := by nlinarith
    linarith [hzt.2]
  refine thm1560_ofReal_half_le_slabRadius_of_family_away haway htol hlim hRad hκb hz hz0 hconv
    hr hrt ?_
  filter_upwards [hev z hz hzt κb s p hκb hconv hbev] with m hm
  exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hm

/-! ## (F1-R-w) forward reach, over (FL-w) and (BI-w) -/

variable (E) in
/-- **(F1-R-w) Forward reach for band points before time `0`** (Bamler III, l.5826–5829 with
`Lem_tdrrm` (g)). (F1-R-band) `WeakBckwdsDevSlabWorldlineBandForwardReachStatement` with
`𝔱(x) ∈ [-131, -1]`, `T < -1/2` replaced by `𝔱(x) < T < 0`. Proved over (FL-w) and (BI-w). -/
def WeakBckwdsDevSlabWideForwardReachStatement : Prop :=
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
    (x : Rl.flow.regularPart),
  ∀ q₀ G : ℝ, 0 < q₀ →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
    ∀ T : ℝ, ((x : Rl.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      ∃ (κ : ℕ → ℕ) (Rad : Rl.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ Rad ∧
        ∃ σ r : ℝ, σ ∈ Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ∧ 0 < r ∧ T - σ < r ^ 2 ∧
          ENNReal.ofReal r ≤
            Rad ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

/-- **(F1-R-w) over (FL-w) and (BI-w).** (BI-w) with `b = T` puts `x(σ)`, `σ ∈ [𝔱(x), T)`, in
the band `(q₀/2, G')`; (FL-w) on `[𝔱(x), T]` gives a floor `ρ`; take
`σ = max 𝔱(x) (T - ρ²/2)` and `r = ρ`. -/
theorem weakBckwdsDevSlabWideForwardReach_of_children
    (hFl : WeakBckwdsDevSlabWideSliceFloorStatement.{u} E)
    (hBI : WeakBckwdsDevSlabWideForwardBandInvariantStatement.{u} E) :
    WeakBckwdsDevSlabWideForwardReachStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x q₀ G hq₀
    hb T hxT hT hIco
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  have hx0 : ((x : Rl.flow.SpaceTime).time : ℝ) < 0 := hxT.trans hT
  obtain ⟨G', hG'⟩ :=
    hBI n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx0 q₀ G hq₀ hb
      T hT
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
  obtain ⟨ρ, hρ, hfloor⟩ :=
    hFl n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad (q₀ / 2) G'
      ((x : Rl.flow.SpaceTime).time : ℝ) T (half_pos hq₀) hT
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
  · refine hfloor _ (𝓢.survivalPoint x σ).2 ?_ (hG' σ ⟨hσI.1, hσI.2.le⟩ hσS)
    rw [htime]
    exact ⟨hσI.1, hσI.2.le⟩

/-! ## (F-2) without the window: the pole kernel persists before any `T < 0` -/

variable (E) in
/-- **(F-2-w) The pole kernel persists along a regular worldline before any `T < 0`.**
`WeakBckwdsDevSlabWorldlineKernelPersistsStatement` without the window `𝔱(x) ∈ [-131, -1]`:
if a regular `x` survives on `[𝔱(x), T)`, `T < 0`, then some `x''` with `𝔱(x'') > T` has
`K(x''; x(s))` not tending to `0` as `s ↗ T`. Proved from the proved (F2-a). -/
def WeakBckwdsDevSlabWorldlineKernelPersistsWideStatement : Prop :=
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
    (x : Rl.flow.regularPart),
    ∀ T : ℝ, ((x : Rl.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      ∃ x'' : Rl.flow.SpaceTime, T < (x''.time : ℝ) ∧
        ¬ (Rl.flow.regularPartSpacetime hI hIn hcompat).SupTendstoZero {x} T
          (fun z => Rl.flow.regularPartHeatKernel x'' z)

/-- **(F-2-w), proved.** The proof of `weakBckwdsDevSlabWorldlineKernelPersists_of_gaussian`
(which never uses the window) over the proved (F2-a)
`weakBckwdsDevSlabPoleKernelGaussian_of_children` with (G-a) `weakBckwdsDevSlabPoleKernelPos`
and (G-b) `weakBckwdsDevSlabPotentialSelfSimilar`: `x'' = o` at time `0`, the numerator
`q∞ + |y∞|²` is constant along `[𝔱(x), T)` and `τ ∈ (|T|, |𝔱(x)|]`. -/
theorem weakBckwdsDevSlabWorldlineKernelPersistsWide :
    WeakBckwdsDevSlabWorldlineKernelPersistsWideStatement.{u} E := by
  have hG : WeakBckwdsDevSlabPoleKernelGaussianStatement.{u} E :=
    weakBckwdsDevSlabPoleKernelGaussian_of_children weakBckwdsDevSlabPoleKernelPos
      (weakBckwdsDevSlabPotentialSelfSimilar E)
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x T hxT hT0
    hIco
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (Rl.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (Rl.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : Rl.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  have ho : (o.time : ℝ) = 0 := rfl
  obtain ⟨W, q, yv, hform, hderiv⟩ :=
    hG n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho
  set a : ℝ := ((x : Rl.flow.SpaceTime).time : ℝ) with ha
  set Q : ℝ := q x + ∑ j, yv j x ^ 2 with hQ
  have hconst : ∀ s ∈ Ico a T,
      q (𝓢.survivalPoint x s) + ∑ j, yv j (𝓢.survivalPoint x s) ^ 2 = Q := by
    intro s hs
    have hd : ∀ σ ∈ Icc a s, σ ∈ 𝓢.survivalTimes x ∧ σ < 0 := fun σ hσ =>
      ⟨hIco ⟨hσ.1, lt_of_le_of_lt hσ.2 hs.2⟩, by linarith [hσ.2, hs.2]⟩
    have hx0 : 𝓢.survivalPoint x a = x := 𝓢.survivalPoint_time x
    have hq : q (𝓢.survivalPoint x s) = q x := by
      have := weakBckwdsDev_const_of_hasDerivAt_zero (f := fun σ => q (𝓢.survivalPoint x σ))
        hs.1 fun σ hσ => (hderiv x σ (hd σ hσ).1 (hd σ hσ).2).1
      simpa [hx0] using this
    have hy : ∀ j, yv j (𝓢.survivalPoint x s) = yv j x := by
      intro j
      have := weakBckwdsDev_const_of_hasDerivAt_zero
        (f := fun σ => yv j (𝓢.survivalPoint x σ))
        hs.1 fun σ hσ => (hderiv x σ (hd σ hσ).1 (hd σ hσ).2).2 j
      simpa [hx0] using this
    simp only [hq, hy, hQ]
  have ha0 : 0 < -a := by linarith
  have hT : 0 < -T := by linarith
  set c : ℝ := (4 * Real.pi * -a) ^ (-(n : ℝ) / 2) * Real.exp (-(W + |Q| / (4 * -T)))
    with hc
  have hcpos : 0 < c := by positivity
  have hlow : ∀ s ∈ Ico a T, c ≤ Rl.flow.regularPartHeatKernel o (𝓢.survivalPoint x s) := by
    intro s hs
    have hsx : s ∈ 𝓢.survivalTimes x := hIco hs
    have htime : (((𝓢.survivalPoint x s : Rl.flow.regularPart) : Rl.flow.SpaceTime).time : ℝ)
        = s := 𝓢.time_survivalPoint hsx
    have hs0 : s < 0 := by linarith [hs.2]
    rw [hform _ (by rw [htime]; exact hs0), htime, hconst s hs]
    have hτ : 0 < -s := by linarith
    have hτT : -T < -s := by linarith [hs.2]
    have hτa : -s ≤ -a := by linarith [hs.1]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · apply Real.exp_le_exp.2
      have h1 : Q / (4 * -s) ≤ |Q| / (4 * -T) := by
        calc Q / (4 * -s) ≤ |Q| / (4 * -s) :=
              div_le_div_of_nonneg_right (le_abs_self Q) (by positivity)
          _ ≤ |Q| / (4 * -T) :=
              div_le_div_of_nonneg_left (abs_nonneg Q) (by positivity) (by linarith)
      linarith
  refine ⟨o, by rw [ho]; exact hT0, ?_⟩
  intro hsup
  obtain ⟨δ, hδ, hball⟩ := hsup c hcpos
  set s : ℝ := max (T - δ / 2) ((a + T) / 2) with hsdef
  have hsT : s < T := max_lt (by linarith) (by linarith)
  have hsa : a ≤ s := le_trans (by linarith) (le_max_right _ _)
  have hsδ : T - δ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsx : s ∈ 𝓢.survivalTimes x := hIco ⟨hsa, hsT⟩
  have hlt := hball s ⟨hsδ, hsT⟩ x rfl (𝓢.survivalPoint x s) (𝓢.survivesTo_survivalPoint hsx)
  linarith [hlow s ⟨hsa, hsT⟩]

/-! ## (SP2-fwd) over its children -/

/-- **(SP2-fwd) over (FL-w), (BI-w), (F1-0a) and (F1-0b).** First exit `T ≤ s < 0`: the
proved (F-2-w) gives a later `x''` whose kernel does not vanish along `x(·)` at `T`, while
(F1-R-w), the proved (F1-D) `weakBckwdsDevSlabRadiusDeath` and (F1-0) = (F1-0a) + (F1-0b) make
it vanish (the forward branch of `weakBckwdsDevSlabLimitBandWorldlineSurvival_of_children`). -/
theorem weakBckwdsDevSlabStaticProductTwoForward_of_children
    (hFl : WeakBckwdsDevSlabWideSliceFloorStatement.{u} E)
    (hBI : WeakBckwdsDevSlabWideForwardBandInvariantStatement.{u} E)
    (hrep : WeakBckwdsDevSlabKernelReproductionStatement.{u} E)
    (hub : WeakBckwdsDevSlabKernelUniformBoundStatement.{u} E) :
    WeakBckwdsDevSlabStaticProductTwoForwardStatement.{u} E := by
  have hR : WeakBckwdsDevSlabWideForwardReachStatement.{u} E :=
    weakBckwdsDevSlabWideForwardReach_of_children hFl hBI
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb s hs
  have hs' : s ∈ Ico ((x : Rl.flow.SpaceTime).time : ℝ) 0 := hs
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  have h0 : ((x : Rl.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h1 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h1
  refine weakBckwdsDev_mem_of_no_first_exit_le h0
    (fun σ hσ hσ0 => weakBckwdsDev_survivalTimes_mem_nhds hσ
      (by rw [hlim.2.1]; exact Iic_mem_nhds hσ0)) hs'.1 hs'.2 ?_
  intro T hxT hTs hIco hTS
  have hT0 : T < 0 := lt_of_le_of_lt hTs hs'.2
  obtain ⟨x'', hx'', hnot⟩ :=
    weakBckwdsDevSlabWorldlineKernelPersistsWide n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀
      Rl Cr hlim hI hIn hcompat x T hxT hT0 hIco
  apply hnot
  obtain ⟨κ, Rad, hRad, σ, r, hσI, hr, hTσ, hσR⟩ :=
    hR n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x q₀ G hq₀ hb
      T hxT hT0 hIco
  have hσS : σ ∈ 𝓢.survivalTimes x := hIco hσI
  set z := 𝓢.survivalPoint x σ
  have hzt : ((z : Rl.flow.SpaceTime).time : ℝ) = σ := by
    have hz := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at hz
  have hIcoz : Ico ((z : Rl.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes z := by
    intro s' hs''
    obtain ⟨w, hw⟩ := hIco ⟨by linarith [hs''.1, hσI.1], hs''.2⟩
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

/-- **(SP2-fwd) over its leaves**: (FL-w-row), (F2-ii) `Thm1560SlabRadiusCompareAwayStatement`,
(BI-w), (F1-0a) and (F1-0b). -/
theorem weakBckwdsDevSlabStaticProductTwoForward_of_leaves
    (hrow : WeakBckwdsDevSlabWideSliceRowFloorStatement.{u} E)
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E)
    (hBI : WeakBckwdsDevSlabWideForwardBandInvariantStatement.{u} E)
    (hrep : WeakBckwdsDevSlabKernelReproductionStatement.{u} E)
    (hub : WeakBckwdsDevSlabKernelUniformBoundStatement.{u} E) :
    WeakBckwdsDevSlabStaticProductTwoForwardStatement.{u} E :=
  weakBckwdsDevSlabStaticProductTwoForward_of_children
    (weakBckwdsDevSlabWideSliceFloor_of_children hrow haway) hBI hrep hub

end RicciFlow.Bamler.Structure
