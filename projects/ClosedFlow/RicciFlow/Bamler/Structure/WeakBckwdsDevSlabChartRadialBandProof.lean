/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatBandPrime

/-! # (BM-Q): truth check, the subsequence-relative (BM-Q′), and its split (J655)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_qi_def` at `i = ∞`, l.5748;
`eq_q_infty_idenitities`, l.5753; proof of `Lem_weak_bckwds_pseudo`, l.7186–7199, l.7262–7277.

**(BM-Q) is false as stated.** J646's `WeakBckwdsDevSlabChartRadialBandStatement` asks for one
`Q` with `WeakBckwdsDevChartRadialRead`: the row radial functions
`qᵢ = 4τ(fᵢ - Wᵢ) - Σⱼ yᵢⱼ²` converge to `Q x` along EVERY row sequence converging within `Cr`
(every subsequence `κ` of the slab sequence). `Wᵢ` converges along the whole sequence
(`L.entropy_converges`), and so does `fᵢ` at regular points (Bamler II Theorem 9.31 for the
unique limit), but `Σⱼ yᵢⱼ²` read in the frame of `Cr` need not: nothing ties the frames of the
row hypotheses (`ψᵢ`, `L.chart i`, at the pole time and the slices `tᵢ`) to the correspondence
`Cr`, and when the limit has more symmetry than the `ℝ^{n-2}` factor the split plane is not
determined. Counterexample (`n = 3`): `Xᵢ` static flat cubic tori `ℝ³/(Lᵢℤ)³`, `Lᵢ → ∞` fast,
pole at `0`; `yᵢ = e^{-λᵢ(t - Tᵢ)} (Lᵢ/2π) sin(2π x₃/Lᵢ)` for even `i` and the same in `x₁` for
odd `i` (`λᵢ = (2π/Lᵢ)²`: heat equation, conjugate mean `0` by oddness, Gram error `→ 0`);
`ψᵢ` and `L.chart i` the standard chart for even `i` and the standard chart composed with the
isometry swapping `x₁, x₃` for odd `i`, so (v), the coordinate convergence and `IsRowMaximal`
hold; the cone limit is `ℝ × C(S¹_{2π})`. Take `Cr` the standard (non-swapping) gluing of the
slab tori to static `ℝ³`. At a chart point `z = (a, b, c)` with `a² ≠ c²`, the points `pₘ` of
coordinates `z` converge within `Cr` to `z`, `fₘ(pₘ)`, `Wₘ` converge, but `yₘ(pₘ)²` alternates
between `≈ c²` and `≈ a²`: no `Q` reads `q∞` at `z`.

**Revision (add-only).** The read is made relative to a subsequence `κ₁`
(`WeakBckwdsDevChartRadialRead'`), and (BM-Q′) `WeakBckwdsDevSlabChartRadialBandStatement'`
supplies, below every subsequence `κ`, a further one `κ'` with a continuous read along `κ ∘ κ'`.
(BM-L′) `WeakBckwdsDevSlabChartRadialEikonalStatement'` is (BM-L) for the relative read. The
closer `weakBckwdsDevSlabFarLimitFlatBand'_of_children'` tolerates the subsequence: it is handed
the far-point sequence along an arbitrary `κ` and passes to `κ ∘ κ'`
(`CentredLimitPointsConverge.comp`). Current hDevWA closer:
`weakBckwdsFlatDevelopmentWA_of_bandEightLeaves'`.

**Split of (BM-Q′)** (`weakBckwdsDevSlabChartRadialBand'_of_children`):

* **(Q1)** `WeakBckwdsDevSlabChartApproxStatement`: every chart point is approximated along a
  further subsequence of any subsequence.
* **(Q2)** `WeakBckwdsDevSlabChartRadialSubseqLimitStatement`: below every subsequence, a further
  one along which the row radial functions converge to a continuous `Q` at every chart point.
* **(Q3)** `WeakBckwdsDevSlabChartPotentialBoundStatement`: the row kernel potentials stay
  bounded above along sequences converging within `Cr` to chart points.

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Lem_tdrrm` (g) statement, SC,
SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma,
`Box216BridgeTransport`, hDevWA, spine box, `d_s|ℛ = d_g`, single-circle link or time-shift
invariance is used.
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

/-! ## The subsequence-relative chart read -/

/-- **The chart read of `q∞` at the slice `s∞`, along a subsequence `κ₁`.**
`WeakBckwdsDevChartRadialRead` with every row sequence taken along a further subsequence
`κ₁ ∘ κ`: some such sequence converges within `C` to `c(x, s∞)`, and along every such
sequence the row radial functions converge to `Q x`. -/
def WeakBckwdsDevChartRadialRead' [NeZero (Module.finrank ℝ E)] {Y : ℝ} {k : ℕ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (yr : ∀ j, Fin k → ℝ → (Z j).M → ℝ) (c : R.flow.RegularChart) (slim : ℝ)
    (hslim : slim ∈ c.times) (κ₁ : ℕ → ℕ) (Q : c.Carrier → ℝ) : Prop :=
  ∀ x : c.Carrier,
    (∃ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ₁ (κ m)))).M), StrictMono κ ∧
      Tendsto s atTop (𝓝 slim) ∧
      CentredLimitPointsConverge C (κ₁ ∘ κ) s p (c.toSpaceTime (x, ⟨slim, hslim⟩))) ∧
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ₁ (κ m)))).M), StrictMono κ →
      Tendsto s atTop (𝓝 slim) →
      CentredLimitPointsConverge C (κ₁ ∘ κ) s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
      Tendsto (fun m => (Z (φ (κ₁ (κ m)))).radial (yr (φ (κ₁ (κ m))))
        ((Z (φ (κ₁ (κ m)))).T + s m) (p m)) atTop (𝓝 (Q x))

/-! ## (BM-Q′) and (BM-L′) -/

variable (E) in
/-- **(BM-Q′) Below every subsequence, a continuous chart read of `q∞` along a further one, and
`q∞ > 0` gives a row band** (Bamler III, `eq_qi_def` at `i = ∞`, l.5748; Bamler II
Theorem 9.31). (BM-Q) `WeakBckwdsDevSlabChartRadialBandStatement` with the read made relative
to a further subsequence `κ ∘ κ'` of a given subsequence `κ`; (BM-Q) is false (module
docstring: the splitting coordinates need not converge along the whole sequence in the frame of
`Cr`).

*Why true.* Bamler II Theorem 9.31 along the `𝔽`-limit: smooth convergence on `ℛ` with
`ψᵢ(z) → z` within `Cr`; `Wᵢ → W∞` and `fᵢ → f∞` along the whole sequence; the `yᵢ` are locally
bounded in `C^∞` on `ℛ` (heat equation, conjugate mean zero, Gram bound), so by Arzelà–Ascoli
they converge along a further subsequence. Proved over (Q1)–(Q3)
(`weakBckwdsDevSlabChartRadialBand'_of_children`). -/
def WeakBckwdsDevSlabChartRadialBandStatement' : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ κ : ℕ → ℕ, StrictMono κ →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ Q : c.Carrier → ℝ, Continuous Q ∧
      WeakBckwdsDevChartRadialRead' Cr (fun j => y (L.subsequence (ξ j))) c slim hslim
        (κ ∘ κ') Q ∧
      ∀ x : c.Carrier, 0 < Q x → ∃ q₀ G : ℝ, 0 < q₀ ∧
        WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
          (c.toSpaceTime (x, ⟨slim, hslim⟩)) q₀ G

variable (E) in
/-- **(BM-L′) `√q∞` is `1`-Lipschitz along a flat slice ball, for a subsequence read** (Bamler
III, `eq_q_infty_idenitities`, l.5753). J646's (BM-L)
`WeakBckwdsDevSlabChartRadialEikonalStatement` with the read `WeakBckwdsDevChartRadialRead'`
along a subsequence `κ₁`.

*Why true.* As for (BM-L): along `κ₁` the read identifies `Q` with `q∞ ∘ c(·, s∞)` for the
subsequential limit `y∞` of the splitting coordinates, which is smooth with
`|∇q∞|²_{g'_{s∞}} = 4q∞` on `ℛ` (l.5753, smooth limit of the rows' almost radial identities,
Bamler II Theorem 9.31); integrate `|∇√(Q + δ)| ≤ 1` along `e ∘ segment`. Size: 100–150. -/
def WeakBckwdsDevSlabChartRadialEikonalStatement' : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∀ Q : c.Carrier → ℝ, Continuous Q →
    WeakBckwdsDevChartRadialRead' Cr (fun j => y (L.subsequence (ξ j))) c slim hslim κ₁ Q →
  ∀ (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier) (ρ : ℝ),
    LimitChartFlatStaticRegion c e ρ slim slim →
  ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
  ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
    Real.sqrt (Q (e v)) ≤ Real.sqrt (Q (e w)) + ‖v - w‖

/-! ## The closers over (BM-Q′) and (BM-L′) -/

/-- **(BM′) over (BM-Q′), (BM-L′), (BM-F).** J646's `weakBckwdsDevSlabFarLimitFlatBand'_of_children`
with the read along `κ ∘ κ'`: the far points converge within `Cr` along `κ`, hence along
`κ ∘ κ'` (`CentredLimitPointsConverge.comp`), where the read and the floor (BM-F) at
`M = (ρ + 2)²` give `Q(e w∞) ≥ (ρ + 2)²`; (BM-L′) from `w∞` gives `Q > 0` on `e(B̄(0, ρ'))`;
`V = {Q > 0}`, with bands by (BM-Q′). -/
theorem weakBckwdsDevSlabFarLimitFlatBand'_of_children'
    (hQ : WeakBckwdsDevSlabChartRadialBandStatement'.{u} E)
    (hL : WeakBckwdsDevSlabChartRadialEikonalStatement'.{u} E)
    (hF : WeakBckwdsDevSlabFarRowRadialFloorStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm C ρ hρ
  obtain ⟨A₁, hA⟩ := hF n hn h2 Y X D ε y U ψ h t ht L hLm C ((ρ + 2) ^ 2)
  refine ⟨A₁, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst hconv
    c e wlim hslim hwl hflat hq ρ' hρ' hρρ' => ?_⟩
  obtain ⟨κ', hκ', Q, hQc, hread, hband⟩ :=
    hQ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI κ hκ
  have hconv' := hconv
  rw [← hq] at hconv'
  have hconv'' := hconv'.comp hκ'
  have hT := (hread (e wlim)).2 id _ (fun m => z (κ₀ (κ (κ' m)))) strictMono_id
    (hst.comp hκ'.tendsto_atTop) hconv''
  have hκκ : Tendsto (fun m => κ₀ (κ (κ' m))) atTop atTop :=
    (hlim.1.comp (hκ.comp hκ')).tendsto_atTop
  have hQw : (ρ + 2) ^ 2 ≤ Q (e wlim) :=
    ge_of_tendsto hT (hκκ.eventually (hA ξ hξ hD s₀ z hs₀ hlo hy))
  have hsq : ρ + 2 ≤ Real.sqrt (Q (e wlim)) := Real.le_sqrt_of_sq_le hQw
  refine ⟨Q ⁻¹' Ioi 0, isOpen_Ioi.preimage hQc, ?_, fun x hx => hband x hx⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' : ‖w‖ ≤ ρ' := mem_closedBall_zero_iff.mp hw
  have hwb : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ :=
    mem_ball_zero_iff.mpr (by linarith)
  have hwlb : wlim ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ :=
    mem_ball_zero_iff.mpr (by linarith)
  have hlip := hL n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI
    (κ ∘ κ') (hκ.comp hκ') Q hQc hread e ρ hflat wlim hwlb w hwb
  have hdist : ‖wlim - w‖ ≤ ‖wlim‖ + ‖w‖ := norm_sub_le _ _
  exact Real.sqrt_pos.mp (by linarith)

/-- **hDevWA over eight leaves, with the subsequence read**: hB2, hsv_band, hFS (b-1′),
(BM-Q′), (BM-L′), (BM-F), hB3c, (KS-L). -/
theorem weakBckwdsFlatDevelopmentWA_of_bandEightLeaves'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hQ : WeakBckwdsDevSlabChartRadialBandStatement'.{u} E)
    (hL : WeakBckwdsDevSlabChartRadialEikonalStatement'.{u} E)
    (hF : WeakBckwdsDevSlabFarRowRadialFloorStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandSixLeaves' hB2 hsb hFS
    (weakBckwdsDevSlabFarLimitFlatBand'_of_children' hQ hL hF) hB3c hKSL

/-! ## The split of (BM-Q′) -/

variable (E) in
/-- **(Q1) Every chart point is approximated along a further subsequence** (Bamler II
Theorem 9.31; Bamler III `Cor_RRstar_RR`). In the setting of (BM-Q′), for every subsequence
`κ₁` and every chart point `x`, some row sequence along a further subsequence `κ₁ ∘ κ`, at
shifted times `sₘ → s∞`, converges within `Cr` to `c(x, s∞)`.

*Why true.* `c(x, s∞) ∈ ℛ` and the exceptional time set of `IsLimitRowSlabLimit` is `∅`;
Bamler II Theorem 9.31 (the proved `limitRowSmoothConvergenceAlong'`, consumed through
`exists_pointConvergesWithin_of_full_times`) gives points `ψᵢ(c(x, s∞))` converging within `Cr`
along the whole sequence, hence along `κ₁` (`pointConvergesWithin_reindex_comp`). Size: 60–120. -/
def WeakBckwdsDevSlabChartApproxStatement : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∀ x : c.Carrier,
    ∃ (κ : ℕ → ℕ) (s : ℕ → ℝ)
      (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ₁ (κ m)))).M), StrictMono κ ∧
      Tendsto s atTop (𝓝 slim) ∧
      CentredLimitPointsConverge Cr (κ₁ ∘ κ) s p (c.toSpaceTime (x, ⟨slim, hslim⟩))

variable (E) in
/-- **(Q2) Below every subsequence, the row radial functions converge at every chart point
along a further one, to a continuous limit** (Bamler III, `eq_qi_def` at `i = ∞`, l.5748;
Bamler II Theorem 9.31). In the setting of (BM-Q′), for every subsequence `κ` there are a
further subsequence `κ'` and a continuous `Q` such that, along every further subsequence
`κ ∘ κ' ∘ κ''`, row radial values at points converging within `Cr` to `c(x, s∞)` (shifted times
`→ s∞`) converge to `Q x`.

*Why true.* Along the diffeomorphisms of Bamler II Theorem 9.31, `fᵢ → f∞` smoothly on compacts
of `ℛ` (kernel convergence, as in `thm1569ChartSlicePotentialC2_of_densityLimit`), and
`Wᵢ → W∞` (`L.entropy_converges`) along the whole sequence; the `yᵢ` (heat equation, conjugate
mean zero, Gram bound) are locally bounded in `C^∞` on `ℛ`, so a diagonal Arzelà–Ascoli
subsequence `κ'` gives `yᵢ → y∞` locally uniformly; `Q := q∞ ∘ c(·, s∞)` is smooth, and points
converging within `Cr` to a regular point are eventually `ψᵢ`-close to it. Size: 250–400
(split next: the `y`-subsequence, the `f`/`W` part, the point-capture step). -/
def WeakBckwdsDevSlabChartRadialSubseqLimitStatement : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ κ : ℕ → ℕ, StrictMono κ →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ Q : c.Carrier → ℝ, Continuous Q ∧
    ∀ x : c.Carrier, ∀ (κ'' : ℕ → ℕ) (s : ℕ → ℝ)
      (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).M), StrictMono κ'' →
      Tendsto s atTop (𝓝 slim) →
      CentredLimitPointsConverge Cr ((κ ∘ κ') ∘ κ'') s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
      Tendsto (fun m => (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).radial
        (y (L.subsequence (ξ (κ₀ (κ (κ' (κ'' m)))))))
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).T + s m) (p m))
        atTop (𝓝 (Q x))

variable (E) in
/-- **(Q3) The row kernel potentials stay bounded above at chart points** (Bamler II
Theorem 9.31 and Theorem 9.12(f)). In the setting of (BM-Q′), along every row sequence
converging within `Cr` to `c(x, s∞)` (shifted times `→ s∞`) the row kernel potentials
`fᵢ(pₘ, Tᵢ + sₘ)` are eventually at most some `G`.

*Why true.* The limit kernel density at the regular point `c(x, s∞)` is positive
(`regularPartHeatKernel_pos`) and the row kernels converge to it (`density_tendsto` /
`density_joint`, as in J637/J644), so `fᵢ = -log((4πτ)^{n/2} Kᵢ)` converges, hence is bounded.
Size: 80–150. -/
def WeakBckwdsDevSlabChartPotentialBoundStatement : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ x : c.Carrier, ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ)
    (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).M), StrictMono κ →
    Tendsto s atTop (𝓝 slim) →
    CentredLimitPointsConverge Cr κ s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
    ∃ G : ℝ, ∀ᶠ m in atTop,
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).K
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).T + s m)
        (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).T
        (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).p (p m) ≤ G

/-- **(BM-Q′) over (Q1), (Q2), (Q3).** (Q2) gives `κ'` and `Q`; the read's existence clause is
(Q1) along `κ ∘ κ'`; for `Q x > 0` the (Q1) sequence has radial values eventually `> Q x / 2`
(Q2) and potentials eventually `≤ G` (Q3): the band `(Q x / 2, G)`. -/
theorem weakBckwdsDevSlabChartRadialBand'_of_children
    (hQ1 : WeakBckwdsDevSlabChartApproxStatement.{u} E)
    (hQ2 : WeakBckwdsDevSlabChartRadialSubseqLimitStatement.{u} E)
    (hQ3 : WeakBckwdsDevSlabChartPotentialBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartRadialBandStatement'.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI κ hκ
  obtain ⟨κ', hκ', Q, hQc, hconvQ⟩ :=
    hQ2 n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI κ hκ
  have hκκ' : StrictMono (κ ∘ κ') := hκ.comp hκ'
  refine ⟨κ', hκ', Q, hQc, fun x => ⟨hQ1 n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr
    hlim c slim hslim hslI (κ ∘ κ') hκκ' x, hconvQ x⟩, fun x hx => ?_⟩
  obtain ⟨κ'', s, p, hκ'', hs, hp⟩ := hQ1 n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr
    hlim c slim hslim hslI (κ ∘ κ') hκκ' x
  have hT := hconvQ x κ'' s p hκ'' hs hp
  obtain ⟨G, hG⟩ := hQ3 n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim
    hslI x ((κ ∘ κ') ∘ κ'') s p (hκκ'.comp hκ'') hs hp
  refine ⟨Q x / 2, G, half_pos hx, (κ ∘ κ') ∘ κ'', s, p, hκκ'.comp hκ'', hp, ?_⟩
  filter_upwards [hT.eventually (lt_mem_nhds (half_lt_self hx)), hG] with m h1 h2
  exact ⟨h1.le, h2⟩

end RicciFlow.Bamler.Structure
