/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialTransportSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialRadiusFloorPrime
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialContinuityProof
import RicciFlow.Bamler.Structure.LimitRowFamilyTimeNormalizeProof

/-! # b2-i′: row transport of the radial band along families of regular points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 q∞ = 0`), the Claim `eq_tdrrm_q_bound` (l.5802–5829, stated for `x'∞ ∈ ℛ` and argued at row
approximants of `x'∞`, l.5810) and the worldline sentence (l.5831–5834: trajectories of `∂_𝔱`,
which lie in `ℛ`). Source note: the project notes
`the project notes`, §2a.

**Why a primed node.** The frozen b2-i (`WeakBckwdsDevRowRadialTransportStatement`) transports
the band along the row worldline of *every* row band point, and its drift child
`WeakBckwdsDevRowRadialDriftStatement` needs derivative bounds at every row band point. Its
route reads the all-band-point floor b1-i, whose mass child is circular. The source never leaves
`ℛ`: `q∞` and its identities live on `ℛ`, and the worldlines of l.5831–5834 are trajectories of
`∂_𝔱` in `ℛ`. b2's only use of b2-i is along a band family of a regular `x`, read at a survival
time `σ` of `x`. The row worldlines of that family approximate the regular worldline
`x([t(x), σ])` (`limitRowSurvivorTransport`). So it suffices to transport along such families.

**Frozen here (add-only).**

* **b2-i′** `WeakBckwdsDevRowRadialTransportStatement'`: for a band family of a regular `x` with
  `t(x) ∈ [-2, -1]` and a survival time `σ ∈ [t(x), t₂]` of `x`, the family read at `σ` lies in
  the band `(q₀/2, G')`, eventually.
* **Drift′** `WeakBckwdsDevRowRadialDriftStatement'`: the pointwise drift bound of
  `WeakBckwdsDevRowRadialDriftStatement`, only along the row worldlines of a family converging
  to a regular `x`, for slab times between the family times and a survival time of `x`.

**Proved here.**

* `weakBckwdsDevRowRadialTransport'_of_unprimed`, `weakBckwdsDevRowRadialDrift'_of_unprimed`:
  the primed nodes are implied by their unprimed siblings.
* `weakBckwdsDevRowRadialTransport'_of_children`: b2-i′ over the proved continuity (A0) and
  Drift′ (`radialBand_transport_real_uIcc`, the first-exit argument on `[s, σ]` only).
* `weakBckwdsDevRadialBandInvariant_of_primed`: b2 over b2-i′ and the family survivor (ii).
* `weakBckwdsDevCaptureStaticPersistence'_of_primed`: the unchanged consumer 3b′-S′ over the
  kernel identity, b1-i′, the family transfer b1-ii and Drift′.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*`, the static-limit times clause, the all-band-point b1-i
nor a radial mass statement is a binder of any statement here. Survival of `x` to `σ` is a
hypothesis of b2-i′ and Drift′ exactly as in b2; forward survival is produced downstream by the
consumer (b1 floor plus `thm1560SlabRadiusDeath`), as in the source, l.5831–5834.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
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

/-! ## Real analysis: transport with drift bounds between `s` and `σ` only -/

/-- **The band transport, in real variables, with drift bounds only between `s` and `σ`.** As
`radialBand_transport_real`, but the derivative bounds are asked only at times in `[s, σ]` (in
either order). -/
theorem radialBand_transport_real_uIcc {g S f : ℝ → ℝ} {W Y q₀ G m η s σ : ℝ}
    (hm : 0 < m) (hm2 : m ≤ 1 / 2) (hη : 0 < η) (hη1 : η ≤ q₀ / 24)
    (hη2 : η ≤ 1 / 12) (hid : ∀ u, g u + S u = 4 * (-u) * (f u - W)) (hW0 : W ≤ 0)
    (hWY : -Y ≤ W)
    (hgc : ContinuousOn g (Icc (-3) (-m))) (hSc : ContinuousOn S (Icc (-3) (-m)))
    (hder : ∀ u ∈ uIcc s σ, q₀ / 4 ≤ g u →
      f u ≤ (10 * (|G| + |Y|) + 1) / (4 * m) →
      ∃ d e, HasDerivAt g d u ∧ HasDerivAt S e u ∧ |d| ≤ η ∧ |e| ≤ η)
    (hs : s ∈ Icc (-5 / 2 : ℝ) (-1 / 2)) (hσ : σ ∈ Icc (s - 1 / 2) (-m))
    (hq : q₀ ≤ g s) (hf : f s ≤ G) :
    q₀ / 2 ≤ g σ ∧ f σ ≤ (10 * (|G| + |Y|) + 1) / (4 * m) := by
  set A₀ : ℝ := 10 * (|G| + |Y|) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hfb : ∀ u ∈ Icc (-3 : ℝ) (-m), g u + S u ≤ A₀ + 1 → f u ≤ (A₀ + 1) / (4 * m) := by
    intro u hu hgS
    have hu2 : m ≤ -u := by linarith [hu.2]
    rw [le_div_iff₀ (by positivity)]
    have h4 := hid u
    by_cases hf0 : f u ≤ 0
    · nlinarith
    · push Not at hf0
      nlinarith [mul_le_mul_of_nonneg_left hu2 hf0.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ -u) (by linarith : (0 : ℝ) ≤ -W)]
  have hstart : g s + S s ≤ A₀ := by
    rw [hid s]
    have hfW : f s - W ≤ |G| + |Y| := by linarith [le_abs_self G, le_abs_self Y]
    by_cases hneg : f s - W ≤ 0
    · nlinarith [hs.2]
    · push Not at hneg
      nlinarith [hs.1, hs.2]
  have hsub : uIcc s σ ⊆ Icc (-3 : ℝ) (-m) := by
    intro u hu
    rcases le_total s σ with h | h
    · rw [uIcc_of_le h] at hu
      exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hσ.2]⟩
    · rw [uIcc_of_ge h] at hu
      exact ⟨by linarith [hu.1, hσ.1, hs.1], by linarith [hu.2, hs.2]⟩
  have hdist : |σ - s| ≤ 3 := abs_le.2 ⟨by linarith [hσ.1, hs.2], by linarith [hσ.2, hs.1]⟩
  have hB : 2 * η * |σ - s| ≤ 6 * η := by nlinarith [abs_nonneg (σ - s)]
  obtain ⟨hgσ, hSσ⟩ := abs_sub_le_of_drift (g := g) (h := S) hη (hgc.mono hsub)
    (hSc.mono hsub) hB (fun u hu h1 h2 => by
      have hu' := hsub hu
      have h1' := abs_le.1 h1; have h2' := abs_le.1 h2
      exact hder u hu (by linarith [h1'.1]) (hfb u hu' (by linarith [h1'.2, h2'.2])))
  have hσ' : σ ∈ Icc (-3 : ℝ) (-m) := ⟨by linarith [hσ.1, hs.1], hσ.2⟩
  have hgσ' := abs_le.1 (hgσ.trans hB)
  have hSσ' := abs_le.1 (hSσ.trans hB)
  refine ⟨by linarith [hgσ'.1], ?_⟩
  exact hfb σ hσ' (by linarith [hSσ'.2, hgσ'.2])

/-! ## The frozen nodes -/

variable (E) in
/-- **b2-i′: row transport of the radial band along band families of regular points** (Bamler
III, `eq_q_infty_idenitities`, l.5753, and l.5831–5834, at the row level). In the situation of
b2, for every `q₀ > 0`, `G` and `t₂ < 0` there is `G'` such that: for every regular `x` with
`t(x) ∈ [-2, -1]`, every family of row points `(p m, s m)` converging within `C` to `x` that
lies in the band `(q₀, G)` eventually, and every survival time `σ ∈ [t(x), t₂]` of `x`, the same
row points read at the slab time `σ` lie in the band `(q₀/2, G')` eventually.

*Why true (route).* `weakBckwdsDevRowRadialTransport'_of_children`: the first-exit argument of
b2-i along the static row worldline of `p m` between `s m` and `σ`, with the proved continuity
(A0) and the drift bounds of Drift′ there.

*Refute verdict.* Survives. Static flat rows `ℝⁿ` (flat tori of growing size): `q` is constant
in time and `f = |x|²/4τ`, so the band passes with `G' ≈ G/|t₂|`. On static flat cone rows the
same holds off the axis. `q₀ > 0` is needed (on the axis `q = 0` and halving gives nothing), and
`t₂ < 0` is needed (`f` blows up like `1/τ`). It is implied by b2-i
(`weakBckwdsDevRowRadialTransport'_of_unprimed`). -/
def WeakBckwdsDevRowRadialTransportStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∃ G' : ℝ, ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p x.val →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
    ∀ σ ∈ Icc ((x : R.flow.SpaceTime).time : ℝ) t₂,
      σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) (fun _ => σ) p (q₀ / 2) G'

variable (E) in
/-- **Drift′: the pointwise drift along row worldlines approximating a regular worldline**
(Bamler III, `eq_q_infty_idenitities`, l.5753, on `ℛ`; Bamler II Theorem 9.31). In the
situation of b2, for `q₁ > 0`, `G₁`, `t₂ < 0` and `η > 0`: for every regular `x` with
`t(x) ∈ [-2, -1]`, every family of row points `(p m, s m)` converging within `C` to `x`, and
every survival time `σ ∈ [t(x), t₂]` of `x`, eventually in `m`, at every slab time `u` between
`s m` and `σ` with `qⱼ(p m, Tⱼ + u) ≥ q₁` and `fⱼ(p m, Tⱼ + u) ≤ G₁`, the functions
`u ↦ qⱼ(p m, Tⱼ + u)` and `u ↦ Σₖ yⱼ,ₖ(p m, Tⱼ + u)²` have derivatives of size `≤ η` at `u`.

*Why true (route).* The worldline segment `x([t(x), σ])` is a compact subset of `ℛ`, and so is
a closed parabolic neighbourhood `K` of it in `ℛ` (`ℛ` is open). On `K` the rows converge
smoothly with `ψ_m^* ∂_t → ∂_t` (Bamler II Theorem 9.31), and `fⱼ → f∞`, `yⱼ → y∞`,
`qⱼ → q∞` smoothly (Bamler III l.5791–5795). The static row worldline of `p m` stays in
`ψ_m(K)` for `u` between `s m` and `σ`, eventually (the argument of `limitRowSurvivorTransport`
and the time normalization (ii-a)). So `∂_u qⱼ(p m, Tⱼ + u) → ∂_𝔱 q∞ = 0` and
`∂_u |yⱼ|²(p m, Tⱼ + u) → 2 y∞ · ∂_𝔱 y∞ = 0` (l.5753, `∂_𝔱 y∞ = Δ y∞ = 0`), uniformly on `K`.
No floor at non-regular points, no worldline beyond `σ` and no survival claim enters; the
local bounded geometry near `K` replaces the all-band-point floor b1-i. The band hypotheses are
not needed for this route; they only weaken the statement.

*Refute verdict.* Survives. Static flat rows and static flat cone rows: both derivatives
vanish. A row bubble of scale `δ → 0` at the row points is excluded because the points converge
into a compact part of `ℛ`, where the convergence is smooth. Without survival of `x` to `σ` it
can fail (the regular worldline may die before `σ`, Bamler II example after Theorem 9.58). It is
implied by the all-band-point drift (`weakBckwdsDevRowRadialDrift'_of_unprimed`). -/
def WeakBckwdsDevRowRadialDriftStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ q₁ G₁ t₂ η : ℝ, 0 < q₁ → t₂ < 0 → 0 < η →
  ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p x.val →
    ∀ σ ∈ Icc ((x : R.flow.SpaceTime).time : ℝ) t₂,
      σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
    ∀ᶠ m in atTop, ∀ u ∈ uIcc (s m) σ,
      q₁ ≤ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
        (y (L.subsequence (ξ (φ (κ m))))) ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + u)
        (p m) →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + u)
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p (p m) ≤ G₁ →
      ∃ d e : ℝ,
        HasDerivAt (fun v => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
          (y (L.subsequence (ξ (φ (κ m)))))
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v) (p m)) d u ∧
        HasDerivAt (fun v => ∑ k, y (L.subsequence (ξ (φ (κ m)))) k
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v) (p m) ^ 2) e u ∧
        |d| ≤ η ∧ |e| ≤ η

/-! ## The primed nodes are implied by the unprimed ones -/

/-- **b2-i implies b2-i′.** Eventually `s m ∈ (t(x) - 1/2, t(x) + 1/2) ⊆ [-5/2, -1/2]`, so
`σ ∈ [s m - 1/2, t₂]`, and b2-i applies at `(p m, s m, σ)`. -/
theorem weakBckwdsDevRowRadialTransport'_of_unprimed
    (hrow : WeakBckwdsDevRowRadialTransportStatement.{u} E) :
    WeakBckwdsDevRowRadialTransportStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₀ G t₂
    hq₀ ht₂
  obtain ⟨G', hev⟩ := hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
  refine ⟨G', fun x hxt κ s p hκ hconv hband σ hσ _ => ?_⟩
  have hs : Tendsto s atTop (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) := hconv.tendsto_time
  have hlo : ∀ᶠ m in atTop, ((x : R.flow.SpaceTime).time : ℝ) - 1 / 2 < s m :=
    hs.eventually (lt_mem_nhds (by linarith))
  have hhi : ∀ᶠ m in atTop, s m < ((x : R.flow.SpaceTime).time : ℝ) + 1 / 2 :=
    hs.eventually (gt_mem_nhds (by linarith))
  filter_upwards [(hlim.1.comp hκ).tendsto_atTop.eventually hev, hband, hlo, hhi]
    with m h1 h2 h3 h4
  exact h1 (p m) (s m) σ ⟨by linarith [hxt.1], by linarith [hxt.2]⟩
    ⟨by linarith [hσ.1], hσ.2⟩ h2.1 h2.2

/-- **The all-band-point drift implies Drift′.** Apply it at `t₂/2`: eventually
`s m ∈ (-3, t₂/2)`, so every `u` between `s m` and `σ ≤ t₂` lies in `[-3, t₂/2]`. -/
theorem weakBckwdsDevRowRadialDrift'_of_unprimed
    (hdrift : WeakBckwdsDevRowRadialDriftStatement.{u} E) :
    WeakBckwdsDevRowRadialDriftStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₁ G₁ t₂
    η hq₁ ht₂ hη x hxt κ s p hκ hconv σ hσ _
  have hs : Tendsto s atTop (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) := hconv.tendsto_time
  have hlo : ∀ᶠ m in atTop, -3 < s m := hs.eventually (lt_mem_nhds (by linarith [hxt.1]))
  have hhi : ∀ᶠ m in atTop, s m < t₂ / 2 :=
    hs.eventually (gt_mem_nhds (by linarith [hσ.1, hσ.2]))
  filter_upwards [(hlim.1.comp hκ).tendsto_atTop.eventually
      (hdrift n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₁ G₁ (t₂ / 2) η hq₁ (by linarith) hη),
    hlo, hhi] with m h1 h2 h3
  intro u hu
  have hu' : u ∈ Icc (-3 : ℝ) (t₂ / 2) := by
    rcases le_total (s m) σ with hle | hle
    · rw [uIcc_of_le hle] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2, hσ.2]⟩
    · rw [uIcc_of_ge hle] at hu
      exact ⟨by linarith [hu.1, hσ.1, hxt.1], by linarith [hu.2]⟩
  exact h1 (p m) u hu'

/-! ## b2-i′ over the continuity and Drift′ -/

/-- **b2-i′ over the continuity (A0) and Drift′.** With `m' = min(-t₂, 1/2)`,
`η = min(q₀/24, 1/12)` and `G' = (10(|G| + |Y|) + 1)/(4m')`: eventually the family point is a
band point at a slab time `s m ∈ [-5/2, -1/2]` with `σ ∈ [s m - 1/2, -m']`, the row functions
are continuous on `[-3, -m']` (A0), and Drift′ bounds their derivatives between `s m` and `σ`
at band `(q₀/4, G')`. `radialBand_transport_real_uIcc` concludes. -/
theorem weakBckwdsDevRowRadialTransport'_of_children
    (hcont : WeakBckwdsDevRowRadialContinuityStatement.{u} E)
    (hdrift : WeakBckwdsDevRowRadialDriftStatement'.{u} E) :
    WeakBckwdsDevRowRadialTransportStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₀ G t₂
    hq₀ ht₂
  set m' : ℝ := min (-t₂) (1 / 2) with hm_def
  have hm : 0 < m' := lt_min (by linarith) (by norm_num)
  have hm2 : m' ≤ 1 / 2 := min_le_right _ _
  have hmt : t₂ ≤ -m' := by linarith [min_le_left (-t₂) (1 / 2)]
  set η : ℝ := min (q₀ / 24) (1 / 12) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  refine ⟨(10 * (|G| + |Y|) + 1) / (4 * m'), ?_⟩
  intro x hxt κ s p hκ hconv hband σ hσ hσs
  have hs : Tendsto s atTop (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) := hconv.tendsto_time
  have hlo : ∀ᶠ m in atTop, ((x : R.flow.SpaceTime).time : ℝ) - 1 / 2 < s m :=
    hs.eventually (lt_mem_nhds (by linarith))
  have hhi : ∀ᶠ m in atTop, s m < ((x : R.flow.SpaceTime).time : ℝ) + 1 / 2 :=
    hs.eventually (gt_mem_nhds (by linarith))
  filter_upwards [(hlim.1.comp hκ).tendsto_atTop.eventually
      (hcont n hn hn2 Y X D ε y U ψ h t L ξ hξ hD (-m') (by linarith)),
    hdrift n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat (q₀ / 4)
      ((10 * (|G| + |Y|) + 1) / (4 * m')) t₂ η (by linarith) ht₂ hη x hxt κ s p hκ hconv σ
      hσ hσs,
    hband, hlo, hhi] with m hcm hdm hbm h3 h4
  obtain ⟨hgc, hSc⟩ := hcm (p m)
  exact radialBand_transport_real_uIcc
    (g := fun u => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
      (y (L.subsequence (ξ (φ (κ m))))) ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + u)
      (p m))
    (S := fun u => ∑ k, y (L.subsequence (ξ (φ (κ m)))) k
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + u) (p m) ^ 2)
    (f := fun u => kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + u)
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p (p m))
    (W := pointedNashEntropy (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T - 1)
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p) (Y := Y)
    hm hm2 hη (min_le_left _ _) (min_le_right _ _)
    (fun u => by simp only [LimitRow.radial]; ring)
    (limitRowNashNonpos Y _) (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).entropy
    hgc hSc (fun u hu h1 h2 => hdm u hu h1 h2)
    ⟨by linarith [hxt.1], by linarith [hxt.2]⟩ ⟨by linarith [hσ.1], hσ.2.trans hmt⟩
    hbm.1 hbm.2

/-! ## b2 and the consumer -/

/-- **b2 over b2-i′ and the family survivor (ii).** As
`weakBckwdsDevRadialBandInvariant_of_children`: the tail `m ↦ κ (m + M)` of the band family of
`x` read at `σ` converges within `C` to `x(σ)` by (ii), and b2-i′ puts it in the band
`(q₀/2, G')` eventually. -/
theorem weakBckwdsDevRadialBandInvariant_of_primed
    (hrow : WeakBckwdsDevRowRadialTransportStatement'.{u} E)
    (hsurv : LimitRowBandFamilySurvivorStatement.{u} E) :
    WeakBckwdsDevRadialBandInvariantStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS hI hIn hcompat x hxt q₀ G
    hq₀ hband t₂ ht₂
  obtain ⟨G', hev⟩ :=
    hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS hI hIn hcompat q₀ G t₂ hq₀ ht₂
  refine ⟨G', fun σ hσ hσs => ?_⟩
  obtain ⟨κ, s, p, hκ, hconv, hbev⟩ := hband
  have hadd : StrictMono (fun m : ℕ => m + M) := fun a b hab => Nat.add_lt_add_right hab M
  have hκM : StrictMono (fun m => κ (m + M)) := hκ.comp hadd
  have hconvM := hconv.comp hadd
  have hss : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ (m + M)))).shiftStart ≤
      ((x : R.flow.SpaceTime).time : ℝ) := by
    intro m
    have hk : M ≤ κ (m + M) := le_trans (Nat.le_add_left M m) (hκ.id_le _)
    obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le' hk
    have h3 := hshift k
    rw [← hk'] at h3
    linarith [hxt.1]
  have hfin := hsurv Y _
    ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD)
    φ R C hZ hI hIn hcompat x _ hκM _ _ hconvM σ hσ.1 (by linarith [hσ.2]) hσs hss
  refine ⟨fun m => κ (m + M), fun _ => σ, fun m => p (m + M), hκM, hfin, ?_⟩
  have hb := hev x hxt κ s p hκ hconv hbev σ hσ hσs
  filter_upwards [(tendsto_add_atTop_nat M).eventually hb] with m h1
  exact h1

/-- **The consumer 3b′-S′, unchanged, over the primed children.** 3b′-S′
(`WeakBckwdsDevCaptureStaticPersistenceStatement'`) over the kernel identity, b1-i′, the family
transfer b1-ii and Drift′. b1 is `weakBckwdsDevSliceRadiusFloorPosQ_of_children'`; b2 is
`weakBckwdsDevRadialBandInvariant_of_primed` over b2-i′ (from the proved continuity
`weakBckwdsDevRowRadialContinuity` and Drift′) and the family survivor (from the proved time
normalization `limitRowFamilyTimeNormalize`). Neither the all-band-point b1-i nor its mass
child enters. -/
theorem weakBckwdsDevCaptureStaticPersistence'_of_primed
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E)
    (htr : Thm1560SlabRadiusFamilyFloorStatement.{u} E)
    (hdrift : WeakBckwdsDevRowRadialDriftStatement'.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E :=
  weakBckwdsDevCaptureStaticPersistence'_of_children hK
    (weakBckwdsDevSliceRadiusFloorPosQ_of_children' hrow htr)
    (weakBckwdsDevRadialBandInvariant_of_primed
      (weakBckwdsDevRowRadialTransport'_of_children weakBckwdsDevRowRadialContinuity hdrift)
      (limitRowBandFamilySurvivor_of_timeNormalize limitRowFamilyTimeNormalize))

end RicciFlow.Bamler.Structure
