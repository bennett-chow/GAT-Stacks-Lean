/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabStaticProductTwo
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabBackwardSliceFloorProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabBackwardRadiusStepProof

/-! # (SP2-bwd) backward survival of band points on `(-∞, 𝔱(x)]` (job J770)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_limit_from_almost_cone` at
`k = n - 2`, the Claim `eq_tdrrm_q_bound` (l.5801–5806), `eq_q_infty_idenitities` (l.5753) and
the worldline sentence l.5826–5828 ("defined on an interval of the form `(-∞, t*)`");
`Lem_tdrrm` (a), (g), l.4738–4760.

**Reuse of the hsv_band backward route (J594, J625, J632).** The hsv_band backward glue
(`weakBckwdsDevSlabLimitBandWorldlineSurvival_of_children`, first branch) runs (B-3) → (B-2) →
(B-1) → `weakBckwdsDev_Ioc_subset_of_backward_step` on `(-132, 𝔱(x)]`. For `(-∞, 𝔱(x)]`:

* (B-1) is window-free already: its engine `thm1560SlabRadiusBackwardSurvival_of_lt` (proved,
  J625) needs only `𝔱 < 0`. `thm1560SlabRadiusBackwardStep_of_le` below is (B-1) with the window
  `[-131, -1]`, `(-132, 𝔱(x)]` and `ρ ≤ 1` dropped (proved, the J625 argument).
* The backward induction covers `(s - 1, 𝔱(x)]` for each `s ≤ 𝔱(x)`, so a floor of `r̃` on each
  finite window `(a, b]`, `b < 0`, suffices: (SP2-bwd-floor)
  `WeakBckwdsDevSlabWindowSliceFloorStatement`. It is (B-2-fwd) on `(a, b]`
  (`weakBckwdsDevSlabForwardSliceFloor_of_window`), and it follows from the row floor on `(a, b]`,
  (SP2-bwd-row) `WeakBckwdsDevSlabWindowSliceRowFloorStatement` (= (F2-i) on `(a, b]`,
  `weakBckwdsDevSlabSliceRowFloor_of_window`), and the existing open
  `Thm1560SlabRadiusCompareAwayStatement` (F2-ii), through the proved transfer
  `thm1560_ofReal_half_le_slabRadius_of_family_away` (J632), with `r = min c (min (-b) 1)`.
* (SP2-bwd-band) `WeakBckwdsDevSlabWideBackwardBandInvariantStatement`: (B-3) for every `𝔱(x) < 0`
  and every survival time `σ ≤ 𝔱(x)`; it implies (B-3)
  (`weakBckwdsDevSlabBackwardBandInvariant_of_wide`).

So (SP2-bwd) ⇐ (SP2-bwd-floor) + (SP2-bwd-band)
(`weakBckwdsDevSlabStaticProductTwoBackward_of_children`), and
(SP2-bwd) ⇐ (SP2-bwd-row) + (F2-ii) + (SP2-bwd-band)
(`weakBckwdsDevSlabStaticProductTwoBackward_of_leaves`).

Nothing here uses hDevWA, any spine box, CSR(n, Δ ≥ 3), structure at `Δ ≥ 3`, `hstar`,
`NashRowOriginalRadius*`, `hessTensorAt`, `Box216BridgeTransport`, SC, SC-a, FX, WC1, WC2, PW-*,
K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, the `CurvBall` leaves,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, `d_s|ℛ = d_g`, a
single-circle link or time-shift invariance; hKSL is not touched.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The window-free backward step (proved) -/

/-- **(B-1) without a window** (Bamler III, `Lem_tdrrm` (g), backward half, l.4752–4757): for a
selected radius `r̃`, a survival time `σ < 0` of a regular `x` and `0 < ρ ≤ r̃(x(σ))`, `x`
survives at every time of `(σ - ρ², σ]`. The argument of `weakBckwdsDevSlabBackwardRadiusStep`:
for `τ ∈ (σ - ρ², σ]` take `r = (√(σ - τ) + ρ)/2`. -/
theorem thm1560SlabRadiusBackwardStep_of_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C)
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {ψ : ℕ → ℕ} {Rad : R.flow.SpaceTime → ℝ≥0∞} (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    (x : R.flow.regularPart) {σ : ℝ}
    (hσS : σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x) (hσ0 : σ < 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρL : ENNReal.ofReal ρ ≤
      Rad ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val) :
    Ioc (σ - ρ ^ 2) σ ⊆ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x := by
  intro τ hτ
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat
  have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
    have h1 := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h1
  refine thm1560_survivalTimes_subset hσS ?_
  set q : ℝ := Real.sqrt (σ - τ) with hq_def
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqρ : q < ρ := (Real.sqrt_lt' hρ).2 (by linarith [hτ.1])
  have hq2 : q ^ 2 = σ - τ := Real.sq_sqrt (by linarith [hτ.2])
  set r : ℝ := (q + ρ) / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrρ : r < ρ := by linarith
  have hqr : q < r := by linarith
  have hrL : ENNReal.ofReal r < Rad (𝓢.survivalPoint x σ).val :=
    ((ENNReal.ofReal_lt_ofReal_iff hρ).2 hrρ).trans_le hρL
  refine thm1560SlabRadiusBackwardSurvival_of_lt hlim hZ hI hIn hcompat hRad
    (𝓢.survivalPoint x σ) (by rw [htime]; exact hσ0) hr hrL ?_
  rw [htime]
  refine ⟨?_, hτ.2⟩
  nlinarith


/-! ## The children -/

variable (E) in
/-- **(SP2-bwd-row) The row floor of the slab radius along band families on a window `(a, b]`,
`b < 0`** (Bamler III, Claim `eq_tdrrm_q_bound`, l.5801–5835, at the row level;
`Prop_extending_splitting_maps_almost_radial`; `Aspt_working_ass` at `Δ = 2`). (F2-i)
`WeakBckwdsDevSlabSliceRowFloorStatement` with the window `(-132, -1/2)` replaced by `(a, b]`:
for every `a`, `b < 0`, `q₀ > 0` and `G` there is `c > 0` such that the slab radii along every
family of row points converging within `C` to a regular `z` with `𝔱(z) ∈ (a, b]` and lying in
the radial band `(q₀, G)` eventually are eventually `≥ c`. It implies (F2-i)
(`weakBckwdsDevSlabSliceRowFloor_of_window`).

*Why true.* The route of (F2-i) on the row window `[Tᵢ + a - 1, Tᵢ + b/2]`: `fᵢ ≤ G` puts the
family in `P*(xᵢ, Tᵢ; A(G, Y, a))`; `Prop_extending` at pole scale `1` makes it strongly
`(n - 1, η, βλ)`-split, `λ = min(√q₀/4, 1/2)` (time cap `s ≤ b/2 < 0`); the rows are
`εᵢ`-static and `εᵢ`-selfsimilar on `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`, which contains the window eventually;
`workingAssumptionTwo` (alternative (ii)) gives `r_Rm ≥ ηβλ`. The constant depends on
`(q₀, G, Y, a, b)`; letting it depend on the window only weakens the statement. Near `b = 0` the
band is empty (`q₀ ≤ qᵢ ≤ 4|s|(G - Wᵢ)`).

*Refute note.* Static flat rows: `r_Rm = ∞`. Static flat cone rows `C(S¹_θ) × ℝⁿ⁻²`:
`r_Rm ≈ c √q ≥ c √q₀` at every time. Size: 250–350 (as (F2-i), with the window as data). -/
def WeakBckwdsDevSlabWindowSliceRowFloorStatement : Prop :=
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
  ∀ a b : ℝ, b < 0 → ∀ q₀ G : ℝ, 0 < q₀ →
  ∃ c : ℝ, 0 < c ∧ ∀ z : Rl.flow.SpaceTime, z ∈ Rl.flow.regularPart →
    (z.time : ℝ) ∈ Ioc a b →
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

variable (E) in
/-- **(SP2-bwd-floor) `r̃ ≥ c √q∞` on a radial band, on a window `(a, b]`, `b < 0`** (Bamler III,
Claim `eq_tdrrm_q_bound`, l.5801–5806; `Lem_tdrrm` (a)). (B-2-fwd)
`WeakBckwdsDevSlabForwardSliceFloorStatement` with the window `(-132, -1/2)` replaced by
`(a, b]`: for every selected radius `r̃`, `a`, `b < 0`, `q₀ > 0` and `G` there is `ρ > 0` with
`r̃(z) ≥ ρ` at every regular `z` with `𝔱(z) ∈ (a, b]` in the band `(q₀, G)`.

*Why true.* Proved over (SP2-bwd-row) and (F2-ii) `Thm1560SlabRadiusCompareAwayStatement`
(`weakBckwdsDevSlabWindowSliceFloor_of_children`); it implies (B-2-fwd)
(`weakBckwdsDevSlabForwardSliceFloor_of_window`). -/
def WeakBckwdsDevSlabWindowSliceFloorStatement : Prop :=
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
  ∀ a b : ℝ, b < 0 → ∀ q₀ G : ℝ, 0 < q₀ →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Rl.flow.SpaceTime, z ∈ Rl.flow.regularPart →
    (z.time : ℝ) ∈ Ioc a b →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) z q₀ G →
    ENNReal.ofReal ρ ≤ Rad z

variable (E) in
/-- **(SP2-bwd-band) The radial band passes backwards along `∂_𝔱`, on `(-∞, 𝔱(x)]`** (Bamler
III, `eq_q_infty_idenitities`, l.5753, `∂_𝔱 q∞ = 0`, and l.5828, `∂_𝔱 y∞ = 0`). (B-3)
`WeakBckwdsDevSlabBackwardBandInvariantStatement` for every regular `x` with `𝔱(x) < 0` and every
survival time `σ ≤ 𝔱(x)`: if `x` lies in the band `(q₀, G)`, `q₀ > 0`, there is `G'` such that
every `x(σ)` lies in the band `(q₀/2, G')`. It implies (B-3)
(`weakBckwdsDevSlabBackwardBandInvariant_of_wide`).

*Why true.* The argument of (B-3), which has no time floor: on `ℛ`, `q∞(x(σ)) = q∞(x)`,
`|y∞(x(σ))| = |y∞(x)|` and `f∞(x(σ)) - W∞ = |𝔱(x)| (f∞(x) - W∞) / |σ| ≤ f∞(x) - W∞`
(`|σ| ≥ |𝔱(x)|`, `f∞ ≥ W∞` on the band), so `G' = G + 1` works for every `σ`; at a fixed `σ` the
row windows `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` contain `σ` eventually, and row values along families
converging to `x(σ)` (Bamler II Theorem 9.31) lie in the band `(q₀/2, G + 1)` eventually.

*Refute note.* Static cone `C(S¹_θ) × ℝⁿ⁻²`: `q∞ = r²` and `y∞` are constant along `∂_𝔱`, and
`f∞ = W∞ + (q∞ + |y∞|²)/(4|t|)` decreases backwards. Size: 200–300 (as (B-3)). -/
def WeakBckwdsDevSlabWideBackwardBandInvariantStatement : Prop :=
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
  ∃ G' : ℝ, ∀ σ ∈ Iic ((x : Rl.flow.SpaceTime).time : ℝ),
    σ ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
      ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val (q₀ / 2) G'

/-! ## The wide children imply the hsv_band children -/

/-- **(F2-i) from (SP2-bwd-row)**: `(-132, -1/2) ⊆ (-132, -1/2]`. -/
theorem weakBckwdsDevSlabSliceRowFloor_of_window
    (hW : WeakBckwdsDevSlabWindowSliceRowFloorStatement.{u} E) :
    WeakBckwdsDevSlabSliceRowFloorStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim q₀ G hq₀
  obtain ⟨c, hc, hf⟩ := hW n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim (-132)
    (-1 / 2) (by norm_num) q₀ G hq₀
  exact ⟨c, hc, fun z hz hzt => hf z hz ⟨hzt.1, hzt.2.le⟩⟩

/-- **(B-2-fwd) from (SP2-bwd-floor)**: `(-132, -1/2) ⊆ (-132, -1/2]`. -/
theorem weakBckwdsDevSlabForwardSliceFloor_of_window
    (hW : WeakBckwdsDevSlabWindowSliceFloorStatement.{u} E) :
    WeakBckwdsDevSlabForwardSliceFloorStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad q₀ G hq₀
  obtain ⟨ρ, hρ, hf⟩ := hW n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad
    (-132) (-1 / 2) (by norm_num) q₀ G hq₀
  exact ⟨ρ, hρ, fun z hz hzt => hf z hz ⟨hzt.1, hzt.2.le⟩⟩

/-- **(B-3) from (SP2-bwd-band)**: `𝔱(x) ≤ -1 < 0` and `(-132, 𝔱(x)] ⊆ (-∞, 𝔱(x)]`. -/
theorem weakBckwdsDevSlabBackwardBandInvariant_of_wide
    (hW : WeakBckwdsDevSlabWideBackwardBandInvariantStatement.{u} E) :
    WeakBckwdsDevSlabBackwardBandInvariantStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb
  obtain ⟨G', hG'⟩ := hW n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat
    x (by linarith [hx.2]) q₀ G hq₀ hb
  exact ⟨G', fun σ hσ => hG' σ (mem_Iic.2 hσ.2)⟩

/-! ## The glue -/

/-- **(SP2-bwd-floor) over (SP2-bwd-row) and (F2-ii).** The argument of
`weakBckwdsDevSlabForwardSliceFloor_of_children` with `r = min c (min (-b) 1)`: then
`r² ≤ r ≤ -b`, so `𝔱(z) + r²/4 ≤ 3b/4 < 0`, and the transfer
`thm1560_ofReal_half_le_slabRadius_of_family_away` gives `r̃(z) ≥ r/2`. -/
theorem weakBckwdsDevSlabWindowSliceFloor_of_children
    (hrow : WeakBckwdsDevSlabWindowSliceRowFloorStatement.{u} E)
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E) :
    WeakBckwdsDevSlabWindowSliceFloorStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad a b hb q₀ G hq₀
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim a b hb q₀ G hq₀
  set r : ℝ := min c (min (-b) 1) with hr_def
  have hr : 0 < r := lt_min hc (lt_min (by linarith) one_pos)
  refine ⟨r / 2, half_pos hr, fun z hz hzt hband => ?_⟩
  obtain ⟨κb, s, p, hκb, hconv, hbev⟩ := hband
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hz0 : (z.time : ℝ) < 0 := hzt.2.trans_lt hb
  have hrt : (z.time : ℝ) + r ^ 2 / 4 < 0 := by
    have h1 : r ≤ -b := (min_le_right _ _).trans (min_le_left _ _)
    have h1' : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : r ^ 2 ≤ -b := by nlinarith
    linarith [hzt.2]
  refine thm1560_ofReal_half_le_slabRadius_of_family_away haway htol hlim hRad hκb hz hz0 hconv
    hr hrt ?_
  filter_upwards [hev z hz hzt κb s p hκb hconv hbev] with m hm
  exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hm

/-- **(SP2-bwd) over (SP2-bwd-floor) and (SP2-bwd-band).** Fix `s ≤ 𝔱(x)`. (SP2-bwd-band) puts
every `x(σ)`, `σ ≤ 𝔱(x)` a survival time, in the band `(q₀/2, G')`; with the proved selection
`thm1560_exists_slabWindowRadius`, (SP2-bwd-floor) on `(s - 1, 𝔱(x)]` gives a floor `ρ` of `r̃`
there; the window-free step `thm1560SlabRadiusBackwardStep_of_le` extends the survival times by
`ρ²` backwards from each such `σ`, and `weakBckwdsDev_Ioc_subset_of_backward_step` covers
`(s - 1, 𝔱(x)] ∋ s`. -/
theorem weakBckwdsDevSlabStaticProductTwoBackward_of_children
    (hFl : WeakBckwdsDevSlabWindowSliceFloorStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabWideBackwardBandInvariantStatement.{u} E) :
    WeakBckwdsDevSlabStaticProductTwoBackwardStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb s hs
  have hs' : s ≤ ((x : Rl.flow.SpaceTime).time : ℝ) := hs
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  have h0 : ((x : Rl.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h1 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h1
  obtain ⟨G', hG'⟩ :=
    hB3 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀ hb
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
  obtain ⟨ρ, hρ, hfloor⟩ :=
    hFl n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad (s - 1)
      ((x : Rl.flow.SpaceTime).time : ℝ) hx (q₀ / 2) G' (half_pos hq₀)
  refine weakBckwdsDev_Ioc_subset_of_backward_step (a := s - 1) h0 (pow_pos hρ 2)
    (fun σ hσS hσ => ?_) ⟨by linarith, hs'⟩
  have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
    have h1 := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h1
  refine thm1560SlabRadiusBackwardStep_of_le htol hlim hI hIn hcompat hRad x hσS
    (hσ.2.trans_lt hx) hρ ?_
  refine hfloor _ (𝓢.survivalPoint x σ).2 ?_ (hG' σ (mem_Iic.2 hσ.2) hσS)
  rw [htime]
  exact hσ

/-- **(SP2-bwd) over its leaves**: (SP2-bwd-row), (F2-ii) `Thm1560SlabRadiusCompareAwayStatement`
(shared with hsv_band's (B-2)) and (SP2-bwd-band). -/
theorem weakBckwdsDevSlabStaticProductTwoBackward_of_leaves
    (hrow : WeakBckwdsDevSlabWindowSliceRowFloorStatement.{u} E)
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabWideBackwardBandInvariantStatement.{u} E) :
    WeakBckwdsDevSlabStaticProductTwoBackwardStatement.{u} E :=
  weakBckwdsDevSlabStaticProductTwoBackward_of_children
    (weakBckwdsDevSlabWindowSliceFloor_of_children hrow haway) hB3

end RicciFlow.Bamler.Structure
