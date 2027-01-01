/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabStaticProductTwoBackward
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialRadiusFloorPrime
import RicciFlow.Bamler.Structure.LimitRowFamilyTimeNormalizeProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalTransport

/-! # (SP2-bwd-band) the radial band passes backwards on `(-∞, 𝔱(x)]` (job J780)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753,
`∂_𝔱 q∞ = 0`) and l.5826–5829 (`∂_𝔱 y∞ = 0`, worldlines of `∂_𝔱` in `ℛ`); Bamler II
Theorem 9.31 (b), (c) (smooth convergence on `ℛ`, `ψ_k^* ∂_t → ∂_t`).

`weakBckwdsDevSlabWideBackwardBandInvariant_of_children` proves the frozen
`WeakBckwdsDevSlabWideBackwardBandInvariantStatement` (J770,
`WeakBckwdsDevSlabStaticProductTwoBackward.lean`) over the backward mirror of b2's split
(`weakBckwdsDevRadialBandInvariant_of_children`, with b2-i′'s family form):

* **(BB-row)** `WeakBckwdsDevRowRadialBackwardTransportStatement` (open): a band family of a
  regular `x`, `𝔱(x) < 0`, read at any survival time `σ ≤ 𝔱(x)` of `x`, lies in the band
  `(q₀/2, G')` eventually, with `G'` independent of `σ` (`G' = G + 1` works).
* **(BB-fam)** `LimitRowBandFamilyBackwardSurvivorStatement` (PROVED here,
  `limitRowBandFamilyBackwardSurvivor`): the same family read at `σ` converges within `C` to
  `x(σ)`. It is the proved time normalization `limitRowFamilyTimeNormalize` followed by
  **(BB-tr)** `LimitRowSurvivorBackwardTransportStatement` (PROVED here,
  `limitRowSurvivorBackwardTransport`): the argument of `limitRowSurvivorTransport` run from
  the upper end of the worldline segment `[σ, 𝔱(x)]` down to `σ`, with the in-chart forward and
  backward transports making the convergence locally constant along the worldline.

The assembly passes to a tail `m ↦ κ (m + M)` of the band family whose rows all reach back to
`σ` (`LimitRow.shiftStart_tendsto_atBot`), applies (BB-fam) at `σ`, and reads (BB-row) along the
tail. So (SP2-bwd-band) ⇐ (BB-row) alone.

Nothing here uses hDevWA, any spine box, CSR(n, Δ ≥ 3), structure at `Δ ≥ 3`, any Δ = 2
statement, `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Box216BridgeTransport`, SC, SC-a,
FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, the `CurvBall` leaves,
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

/-! ## The children -/

variable (E) in
/-- **(BB-tr) Backward survivor transport** (Bamler II Theorem 9.31 (b), (c)). For an `𝔽`-limit
of limit rows with tolerances tending to `0`, a regular `x` with `𝔱(x) < 0`, row points `p m`
converging within `C` at the constant slab time `𝔱(x)` to `x`, and a survival time `σ ≤ 𝔱(x)`
of `x` in the regular part of `R` such that every row of the family reaches back to `σ`: the same
row points at the slab time `σ` converge within `C` to `x(σ)`. Proved below
(`limitRowSurvivorBackwardTransport`).

*Refute note.* Not vacuous: static flat rows. Without survival in `ℛ` the worldline could leave
the regular part; `shiftStart ≤ σ` makes the row points at `σ` exist. -/
def LimitRowSurvivorBackwardTransportStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
    ∀ (x : R.flow.regularPart), ((x : R.flow.SpaceTime).time : ℝ) < 0 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (p : ∀ m, (Z (φ (κ m))).M),
      CentredLimitPointsConverge C κ (fun _ => ((x : R.flow.SpaceTime).time : ℝ)) p x.val →
    ∀ σ : ℝ, σ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
      σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      (∀ m, (Z (φ (κ m))).shiftStart ≤ σ) →
      CentredLimitPointsConverge C κ (fun _ => σ) p
        ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

variable (E) in
/-- **(BB-fam) A converging family follows the survival worldline backwards** (Bamler II
Theorem 9.31 (b), (c)). As b2's child (ii) `LimitRowBandFamilySurvivorStatement`, for an earlier
survival time: row points `p m` at slab times `s m` converging within `C` to a regular `x` with
`𝔱(x) < 0`, and a survival time `σ ≤ 𝔱(x)` of `x` such that every row of the family reaches back
to `σ`: the same row points read at `σ` converge within `C` to `x(σ)`. Proved below
(`limitRowBandFamilyBackwardSurvivor`). -/
def LimitRowBandFamilyBackwardSurvivorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
    ∀ (x : R.flow.regularPart), ((x : R.flow.SpaceTime).time : ℝ) < 0 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M),
      LimitRowPointsConvergeWithin C κ s p x.val →
    ∀ σ : ℝ, σ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
      σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      (∀ m, (Z (φ (κ m))).shiftStart ≤ σ) →
      LimitRowPointsConvergeWithin C κ (fun _ => σ) p
        ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

variable (E) in
/-- **(BB-row) Row transport of the radial band backwards along a band family, on
`(-∞, 𝔱(x)]`** (Bamler III, `eq_q_infty_idenitities`, l.5753, and l.5826–5829, at the row
level; `Aspt_working_ass` at `Δ = 2` only through the proved `workingAssumptionTwo`). In the
setting of (SP2-bwd-band): for a regular `x` with `𝔱(x) < 0`, `q₀ > 0`, `G`, and a family of
row points `(p m, s m)` converging within `C` to `x` in the band `(q₀, G)` eventually, there is
`G'` such that for every survival time `σ ≤ 𝔱(x)` of `x` the same row points read at the slab
time `σ` lie in the band `(q₀/2, G')` eventually.

*Why true (route).* Fix `σ`. By (BB-fam) on a tail, the family at `σ` converges to `x(σ) ∈ ℛ`,
and the row worldlines of `p m` between `s m` and `σ` approximate the compact segment
`x([σ, 𝔱(x)]) ⊆ ℛ`, where `qⱼ → q∞`, `yⱼ → y∞`, `fⱼ → f∞` smoothly (Bamler II Theorem 9.31,
l.5791–5795). On `ℛ`, `∂_𝔱 q∞ = 0` and `∂_𝔱 |y∞|² = 0`, so `q∞(x(σ)) = q∞(x) ≥ q₀` and
`f∞(x(σ)) - W∞ = |𝔱(x)| (f∞(x) - W∞) / |σ| ≤ f∞(x) - W∞` (`f∞ ≥ W∞ + q₀/(4|𝔱|)` on the band);
hence `qⱼ(p m, Tⱼ + σ) ≥ q₀/2` and `fⱼ(p m, Tⱼ + σ) ≤ G + 1` eventually. Equivalently, at the
row level: the first-exit argument of `radialBand_transport_real_uIcc` on `[σ, s m]` with
Drift′ (`WeakBckwdsDevRowRadialDriftStatement'`) on the wider window, `η` chosen after `σ`
(`|σ - s m|` is bounded for fixed `σ`), the continuity (A0), and
`f(σ) - W = (g + S)(σ)/(4|σ|) ≤ |s m| (f(s m) - W)/|σ| + o(1)`.

*Refute note.* Static flat rows: `q` and `|y|` constant along worldlines, `f = |x|²/4τ`
decreases backwards. Static flat cone rows `C(S¹_θ) × ℝⁿ⁻²` off the axis: the same. `q₀ > 0`
is needed (on the axis halving gives nothing). Size: 250–350 (as b2-i′; split into a wide-window
Drift′ and a wide real first-exit lemma). -/
def WeakBckwdsDevRowRadialBackwardTransportStatement : Prop :=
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
  ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).M),
    StrictMono κ → LimitRowPointsConvergeWithin Cr κ s p x.val →
    LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) κ₀ κ
      (fun j => y (L.subsequence (ξ j))) s p q₀ G →
  ∃ G' : ℝ, ∀ σ ∈ Iic ((x : Rl.flow.SpaceTime).time : ℝ),
    σ ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
    LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) κ₀ κ
      (fun j => y (L.subsequence (ξ j))) (fun _ => σ) p (q₀ / 2) G'

/-! ## (BB-tr) and (BB-fam), proved -/

/-- **(BB-tr), proved.** The survival worldline `Γ` of `x` on `[σ, 𝔱(x)]` stays in `ℛ` at
negative times; near each `Γ(r)` it follows a regular chart, where the proved in-chart forward
and backward transports (`limitRowWorldlineForwardTransport`,
`limitRowWorldlineTransport_of_children`) make "the row points at `τ` converge to `Γ(τ)`" locally
constant in `τ`; it holds at `𝔱(x)`, hence at `σ` (`isPreconnected_prop_of_locally_iff`). The
argument of `limitRowSurvivorTransport`, started at the upper end. -/
theorem limitRowSurvivorBackwardTransport :
    LimitRowSurvivorBackwardTransportStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat x hx0 κ hκ p hconv σ hσx hσS hshift
  classical
  have hR : R.times = Iic 0 := hZ.2.1
  set S := R.flow.regularPartSpacetime hI hIn hcompat with hSdef
  set t₁ : ℝ := ((x : R.flow.SpaceTime).time : ℝ) with ht₁
  have hsv : S.SurvivesTo x σ (S.survivalPoint x σ) :=
    RicciFlowSpacetime.survivesTo_survivalPoint hσS
  obtain ⟨Γ, hΓ, hΓ0, hΓ1⟩ := hsv
  have htx : S.time x = t₁ := rfl
  rw [htx, uIcc_of_ge hσx] at hΓ
  rw [htx] at hΓ0
  let P : ℝ → Prop := fun τ =>
    CentredLimitPointsConverge C κ (fun _ => τ) p ((Γ τ : R.flow.regularPart) : R.flow.SpaceTime)
  have hP0 : P t₁ := by
    change CentredLimitPointsConverge C κ (fun _ => t₁) p
      ((Γ t₁ : R.flow.regularPart) : R.flow.SpaceTime)
    rw [hΓ0]
    exact hconv
  have hbwd : LimitRowWorldlineTransportStatement.{u} E :=
    limitRowWorldlineTransport_of_children limitRowImageWorldlineClose
  have hloc : ∀ s ∈ Icc σ t₁, ∃ U ∈ 𝓝 s, ∀ τ ∈ U ∩ Icc σ t₁, (P s ↔ P τ) := by
    intro s hs
    have hs0 : s < 0 := lt_of_le_of_lt hs.2 hx0
    have hts : (((Γ s : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = s := hΓ.time_eq hs
    obtain ⟨c, hcn, ⟨⟨y, s'⟩, hys⟩⟩ := (Γ s).2
    have hs' : (s' : ℝ) = s := by
      have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hys
      simp only [RegularChart.toSpaceTime_time] at h
      exact h.trans hts
    have hnw : 𝓝[R.times] s = 𝓝 s :=
      nhdsWithin_eq_nhds.2 (by rw [hR]; exact Iic_mem_nhds hs0)
    rw [hts, hnw] at hcn
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hcn
    rw [Real.ball_eq_Ioo] at hball
    set V := Ioo (s - ε) (s + ε) with hVdef
    have hVint : V ⊆ interior c.times := interior_maximal hball isOpen_Ioo
    have hVo : ∀ r ∈ V, r ∈ c.openTimes := fun r hr =>
      ⟨hball hr, mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hr) hball)⟩
    set T' := Icc σ t₁ ∩ Icc (s - ε / 2) (s + ε / 2) with hT'
    have hT'V : T' ⊆ V := fun r hr => ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩
    let G : ℝ → R.flow.regularPart := fun r =>
      if hr : r ∈ c.openTimes then c.toRegularPartChart (y, ⟨r, hr⟩) else Γ s
    have hG : S.IsWorldlineOn G T' := by
      intro r _
      refine ⟨c.toRegularPartChart, ⟨c, rfl⟩, y, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r' hr'
      have h1 : r' ∈ c.openTimes := hVo r' (hT'V hr')
      exact ⟨h1, by simp only [G, dite_eq_left h1]⟩
    have hsT : s ∈ T' := ⟨hs, by linarith, by linarith⟩
    have hsV : s ∈ c.openTimes := hVo s (hT'V hsT)
    have hGs : Γ s = G s := by
      apply Subtype.ext
      simp only [G, dite_eq_left hsV]
      rw [← hys]
      change c.toSpaceTime (y, s') = c.toSpaceTime (y, inclusion c.openTimes_subset ⟨s, hsV⟩)
      congr 2
      exact Subtype.ext hs'
    have hEq := (hΓ.mono inter_subset_left).eqOn
      ((ordConnected_Icc.inter ordConnected_Icc).isPreconnected) hG hsT hGs
    have hval : ∀ τ (hτ : τ ∈ T'), ((Γ τ : R.flow.regularPart) : R.flow.SpaceTime) =
        c.toSpaceTime (y, ⟨τ, hball (hT'V hτ)⟩) := by
      intro τ hτ
      rw [hEq hτ]
      simp only [G, dite_eq_left (hVo τ (hT'V hτ))]
      rfl
    have hpair : ∀ τ₁ (h₁ : τ₁ ∈ T') τ₂ (h₂ : τ₂ ∈ T'), τ₁ ≤ τ₂ → (P τ₁ ↔ P τ₂) := by
      intro τ₁ h₁ τ₂ h₂ hle
      have hint : Icc τ₁ τ₂ ⊆ interior c.times := fun r hr =>
        hVint ⟨by linarith [(hT'V h₁).1, hr.1], by linarith [(hT'V h₂).2, hr.2]⟩
      have hst : ∀ n, (Z (φ (κ n))).shiftStart ≤ τ₁ := fun n => (hshift n).trans h₁.1.1
      change CentredLimitPointsConverge C κ (fun _ => τ₁) p
          ((Γ τ₁ : R.flow.regularPart) : R.flow.SpaceTime) ↔
        CentredLimitPointsConverge C κ (fun _ => τ₂) p
          ((Γ τ₂ : R.flow.regularPart) : R.flow.SpaceTime)
      rw [hval τ₁ h₁, hval τ₂ h₂]
      exact ⟨limitRowWorldlineForwardTransport Y Z hlim φ R C hZ κ hκ p c y τ₁ τ₂ _ _ hle hint
        hst, hbwd Y Z hlim φ R C hZ κ hκ p c y τ₂ τ₁ _ _ hle hint hst⟩
    refine ⟨Ioo (s - ε / 2) (s + ε / 2), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    rintro τ ⟨hτU, hτ⟩
    have hτT : τ ∈ T' := ⟨hτ, hτU.1.le, hτU.2.le⟩
    rcases le_total s τ with hle | hle
    · exact hpair s hsT τ hτT hle
    · exact (hpair τ hτT s hsT hle).symm
  have hPσ : P σ := isPreconnected_prop_of_locally_iff isPreconnected_Icc P hloc
    (right_mem_Icc.2 hσx) (left_mem_Icc.2 hσx) hP0
  change CentredLimitPointsConverge C κ (fun _ => σ) p
    ((Γ σ : R.flow.regularPart) : R.flow.SpaceTime) at hPσ
  rw [hΓ1] at hPσ
  exact hPσ

/-- **(BB-fam) over (BB-tr)**: the proved time normalization reads the family at `𝔱(x)`
(`shiftStart ≤ σ ≤ 𝔱(x)`), and (BB-tr) carries it down to `σ`. -/
theorem limitRowBandFamilyBackwardSurvivor_of_transport
    (htr : LimitRowSurvivorBackwardTransportStatement.{u} E) :
    LimitRowBandFamilyBackwardSurvivorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat x hx0 κ hκ s p hconv σ hσx hσS hss
  have h0 := limitRowFamilyTimeNormalize Y Z hlim φ R C hZ x.val x.2 hx0 κ hκ s p hconv
    (fun m => (hss m).trans hσx)
  exact htr Y Z hlim φ R C hZ hI hIn hcompat x hx0 κ hκ p h0 σ hσx hσS hss

/-- **(BB-fam), proved.** -/
theorem limitRowBandFamilyBackwardSurvivor :
    LimitRowBandFamilyBackwardSurvivorStatement.{u} E :=
  limitRowBandFamilyBackwardSurvivor_of_transport limitRowSurvivorBackwardTransport

/-! ## The assembly -/

/-- **(SP2-bwd-band) over (BB-row) and (BB-fam).** Fix `σ ≤ 𝔱(x)`, a survival time of `x`.
Pass the band family of `x` to a tail `m ↦ κ (m + M)` whose rows all reach back to `σ`
(`LimitRow.shiftStart_tendsto_atBot`); (BB-fam) makes the tail read at `σ` converge within `C`
to `x(σ)`, and (BB-row) puts it in the band `(q₀/2, G')` eventually. -/
theorem weakBckwdsDevSlabWideBackwardBandInvariant_of_children
    (hrow : WeakBckwdsDevRowRadialBackwardTransportStatement.{u} E)
    (hfam : LimitRowBandFamilyBackwardSurvivorStatement.{u} E) :
    WeakBckwdsDevSlabWideBackwardBandInvariantStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb
  obtain ⟨κ, s, p, hκ, hconv, hbev⟩ := hb
  obtain ⟨G', hG'⟩ := hrow n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn
    hcompat x hx q₀ G hq₀ κ s p hκ hconv hbev
  refine ⟨G', fun σ hσ hσS => ?_⟩
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hstart : ∀ᶠ m in atTop,
      (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).shiftStart ≤ σ :=
    ((LimitRow.shiftStart_tendsto_atBot _ htol).comp
      (hlim.1.comp hκ).tendsto_atTop).eventually_le_atBot σ
  obtain ⟨M, hM⟩ := eventually_atTop.1 hstart
  have hadd : StrictMono (fun m : ℕ => m + M) := fun a b hab => Nat.add_lt_add_right hab M
  have hκM : StrictMono (fun m => κ (m + M)) := hκ.comp hadd
  have hconvM := hconv.comp hadd
  have hfin := hfam Y _ htol κ₀ Rl Cr hlim hI hIn hcompat x hx _ hκM _ _ hconvM σ hσ hσS
    (fun m => hM (m + M) (Nat.le_add_left M m))
  refine ⟨fun m => κ (m + M), fun _ => σ, fun m => p (m + M), hκM, hfin, ?_⟩
  exact (tendsto_add_atTop_nat M).eventually (hG' σ hσ hσS)

/-- **(SP2-bwd-band) over (BB-row) alone.** -/
theorem weakBckwdsDevSlabWideBackwardBandInvariant_of_rowTransport
    (hrow : WeakBckwdsDevRowRadialBackwardTransportStatement.{u} E) :
    WeakBckwdsDevSlabWideBackwardBandInvariantStatement.{u} E :=
  weakBckwdsDevSlabWideBackwardBandInvariant_of_children hrow limitRowBandFamilyBackwardSurvivor

end RicciFlow.Bamler.Structure
