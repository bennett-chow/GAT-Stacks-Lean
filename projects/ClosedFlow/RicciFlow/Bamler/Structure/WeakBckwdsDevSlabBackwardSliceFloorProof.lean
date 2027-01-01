/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineSurvivalBandRedesign
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFamilyTransferSplit

/-! # (B-2) and (B-2-fwd): the floor of `r̃` on a radial band at slices in `(-132, -1/2)` (J632)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the Claim `eq_tdrrm_q_bound`
(l.5801–5806, `r̃(x'∞) ≥ c(Y) √q∞(x'∞)` at every `x'∞ ∈ ℛ`, every time), its proof
(l.5808–5835), and `Lem_tdrrm` (a) (l.4738–4745). Bamler II Theorem 9.31 (b), (c).

**Truth check of (B-2)** (`WeakBckwdsDevSlabBackwardSliceFloorStatement`). Static split model
`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, `M'∞ = C(S¹_{a₁} ⊔ … ⊔ S¹_{a_N})` a flat cone over a link with
possibly several circles, `q∞ = r²` (cone radius squared, `q∞ = 4τ(f∞ - W∞) - |y∞|²`). The
singular set is contained in `{r = 0} × ℝⁿ⁻²` (the common tip of the sheets), so a regular
point at cone radius `√q∞` is at distance `√q∞` from it, and the flat region around it gives
`r̃ ≥ c √q∞` (the cone is scale invariant). The number of circles plays no role. At band points
`q∞ ≥ q₀`, so `r̃ ≥ c √q₀`; at slices `< -1/2` the pole time `0` is at least `1/2` away, so
the floor `min(c √q₀, 1/2)` is uniform. The source Claim holds at every time of `ℛ`, with
`c = c(Y)`. (B-2) is TRUE, and so is J624's (B-2-fwd) on `(-132, -1/2)`, at no extra cost.

**The split.** `weakBckwdsDevSlabForwardSliceFloor_of_children` proves (B-2-fwd)
(`WeakBckwdsDevSlabForwardSliceFloorStatement`, J624) and
`weakBckwdsDevSlabBackwardSliceFloor_of_children` proves (B-2) (through J624's
`weakBckwdsDevSlabBackwardSliceFloor_of_forward`) over:

* **(F2-i)** `WeakBckwdsDevSlabSliceRowFloorStatement` (new, below): the row floor of the slab
  radius along band families of regular points at slices `(-132, -1/2)`. This is the row-level
  content of the Claim; it is b1-i′ (`WeakBckwdsDevRowRadialRadiusFloorStatement'`) on the
  longer window, with a fixed time cap (`t < -1/2`).
* **(F2-ii)** `Thm1560SlabRadiusCompareAwayStatement` (existing, open,
  `Thm1560SlabRadiusFamilyTransferSplit.lean`): the selected radius at a regular point does not
  depend on the subsequence, away from the pole time. The proved transfer
  `thm1560_ofReal_half_le_slabRadius_of_family_away` (below; a copy of the argument of
  `thm1560SlabRadiusFamilyTransfer'_of_away`, whose file cannot be imported here) turns a radius
  floor `r` along a band family on any subsequence into `r̃(z) ≥ r/2`.

**(F2-iii) Glue (proved).** The band family of `z` (along an arbitrary subsequence `κb`) has
slab radii `≥ c` by (F2-i); with `r = min(c, 1/2)` and `t(z) < -1/2`, `t(z) + r²/4 < 0`, so
(F2-ii) gives a whole-sequence family with radii `> r/2`, and the proved `Lem_tdrrm` (a) reading
`thm1560_ofReal_le_slabRadius_of_eventually` gives `r̃(z) ≥ r/2`, whatever subsequence selected
`r̃`. The floor is `ρ = min(c, 1/2)/2`.

Why not `thm1560SlabRadiusAlongSelection` alone: it reads `r̃` only along families indexed by the
selection sequence, while the band of (B-2) is given along an arbitrary subsequence; a
cross-subsequence step (of the radius, as here, or of the band) is unavoidable.

No `Lem_tdrrm` (g) constant, `B1`, `B1-ii`, `NashRowOriginalRadius*`, `hstar`, `hessTensorAt`,
`SC`, `SC-a`, `FX`, `WC1`, `WC2`, `PW-*`, `K′`, `D`, `D-K`, `K1`, `K1-a`, `LemWeakBckwdsPseudo`
or `CurvBall` lemma, `Box216BridgeTransport`, b1 (`hb1`), b2 (`hb2`), `hDevWA`, spine box,
structure at `Δ ≥ 3`, `d_s|ℛ = d_g`, single-circle link or time-shift invariance is used.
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

/-! ## (F2-i) The row floor on the long window -/

variable (E) in
/-- **(F2-i) The row floor of the slab radius along band families at slices `(-132, -1/2)`**
(Bamler III, Claim `eq_tdrrm_q_bound`, l.5801–5835, at the row level;
`Prop_extending_splitting_maps_almost_radial`; `Aspt_working_ass` at `Δ = 2`). In the setting of
(B-2), for every `q₀ > 0` and `G` there is `c > 0` such that: for every regular `z` with
`t(z) ∈ (-132, -1/2)` and every family of row points `(p m, s m)` along a subsequence `κ` of `κ₀`
converging within `C` to `z` and lying in the radial band `(q₀, G)` eventually (the clause of
`LimitRowBandAlong`, written out), the slab radii are eventually `≥ c`.

*Why true (route).* b1-i′ (`WeakBckwdsDevRowRadialRadiusFloorStatement'`, children (St′),
(SplitSmall′), the proved entropy floor) on the window `[-133, -1/4]` instead of `[-4, t₂/2]`.
`fᵢ ≤ G` puts the family in `P*(xᵢ, Tᵢ; A(G, Y))` (`Lem_nu_Pstar_bound`, l.5810);
`Prop_extending` at pole scale `1` makes it strongly `(n - 1, η, βλ)`-split,
`λ = min(√q₀/4, 1/2)` (the time cap `Tᵢ + s ≤ Tᵢ - η` holds since `s ≤ -1/4`); the rows are
`εᵢ`-static and `εᵢ`-selfsimilar on `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ] ⊇ [Tᵢ - 133, Tᵢ - 1/4]` eventually;
`workingAssumptionTwo`, alternative (ii), gives `r_Rm ≥ ηβλ`; the slab radius dominates `r_Rm`.
The constant depends on `(q₀, G, Y)` only.

*Refute verdict.* Survives. Static flat rows: `r_Rm = ∞`. Static flat cone rows (one or several
circles): `r_Rm ≈ c √q ≥ c √q₀`. `q₀ > 0` is needed (the axis), `G` is needed (far points).
Size: 250–350 (split as b1-i′: staticity (St′), almost-splitting (SplitSmall′) on the window). -/
def WeakBckwdsDevSlabSliceRowFloorStatement : Prop :=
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
  ∀ q₀ G : ℝ, 0 < q₀ →
  ∃ c : ℝ, 0 < c ∧ ∀ z : Rl.flow.SpaceTime, z ∈ Rl.flow.regularPart →
    (z.time : ℝ) ∈ Ioo (-132 : ℝ) (-1 / 2) →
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

/-! ## (F2-ii) The transfer away from the pole time -/

/-- **A slab-radius floor `r` along a subsequence family bounds `r̃(z) ≥ r/2`, away from the pole
time, over `Thm1560SlabRadiusCompareAwayStatement`** (Bamler II Theorem 9.31 (b), (c); Bamler III
`Lem_tdrrm` (a)). The argument of `thm1560SlabRadiusFamilyTransfer'_of_away` and
`thm1560SlabRadiusFamilyFloor'_of_full'` (`Thm1560SlabRadiusAwayBypass.lean`, not importable
here: a name clash with `WeakBckwdsDevRowRadialRadiusFloorPrime.lean`): a radius `r̃₁` selected
along `κ` has `r̃₁(z) ≥ r`; if a whole-sequence family `a → z` had radii `≤ r/2` frequently, a
radius `r̃₂` selected along that frequent subsequence would have `r̃₂(z) > r/2` (CompareAway)
and yet be frequently `≤ r/2` along `a` (`thm1560WindowRadiusFrequent`). -/
theorem thm1560_ofReal_half_le_slabRadius_of_family_away
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E) [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ}
    {Rad : R.flow.SpaceTime → ℝ≥0∞} (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {s : ℕ → ℝ} {x : ∀ m, (Z (φ (κ m))).M}
    {z : R.flow.SpaceTime} (hz : z ∈ R.flow.regularPart) (hzt : (z.time : ℝ) < 0)
    (hconv : LimitRowPointsConvergeWithin C κ s x z) {r : ℝ} (hr : 0 < r)
    (hrt : (z.time : ℝ) + r ^ 2 / 4 < 0)
    (hev : ∀ᶠ m in atTop, ENNReal.ofReal r ≤ selbrSlabRadius Z R (φ (κ m)) (x m) (s m)) :
    ENNReal.ofReal (r / 2) ≤ Rad z := by
  obtain ⟨a, ha, -⟩ := exists_limitRowPointConverges hZ z
  refine thm1560_ofReal_le_slabRadius_of_eventually hlim hZ hRad hzt ha ?_
  obtain ⟨ψ₁, Rad₁, hRad₁⟩ :=
    thm1560_exists_slabWindowRadius hlim (isLimitRowSlabLimit_subseq hZ hκ)
  obtain ⟨xs, hxs, hxconv⟩ := hconv
  have hxs' := limitRowPointConverges_of_pointsConvergeWithin C κ z xs hxconv
  have hR₁ : ENNReal.ofReal r ≤ Rad₁ z := by
    refine le_of_forall_lt fun c hc => ?_
    have hcne : c ≠ ⊤ := ne_top_of_lt hc
    have hcr : c.toReal < r := by
      have := (ENNReal.toReal_lt_toReal hcne ENNReal.ofReal_ne_top).2 hc
      rwa [ENNReal.toReal_ofReal hr.le] at this
    set θ : ℝ := (c.toReal + r) / 2 with hθ
    have hθr : θ < r := by linarith
    have hcθ : c < ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_toReal hcne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := c)])).2
        (by linarith)
    refine hcθ.trans_le (thm1560_ofReal_le_slabRadius_of_eventually hlim
      (isLimitRowSlabLimit_subseq hZ hκ) hRad₁ hzt hxs' ?_)
    filter_upwards [hev] with m hm
    have h1 := (hxs m).1
    have h2 := (hxs m).2
    change ENNReal.ofReal θ < selbrSlabRadius Z R (φ (κ m)) (xs m).point.val (xs m).time
    rw [h1, h2]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hθr).trans_le hm
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨σ, hσ, hσP⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨ψ₂, Rad₂, hRad₂⟩ :=
    thm1560_exists_slabWindowRadius hlim (isLimitRowSlabLimit_subseq hZ hσ)
  have hR₂ : ENNReal.ofReal (r / 2) < Rad₂ z :=
    haway Y Z hlim φ R C hZ κ hκ ψ₁ Rad₁ hRad₁ σ hσ ψ₂ Rad₂ hRad₂ z hz r hr hrt hR₁
  have hfreq := thm1560WindowRadiusFrequent Y Z hlim (φ ∘ σ) R
    (thm1528SubseqCorrespondence Z φ R C σ) (isLimitRowSlabLimit_subseq hZ hσ) ψ₂ Rad₂ hRad₂ z
    hzt (r / 2) hR₂ (fun k => a (σ k)) (limitRowPointConverges_subseq ha hσ)
  obtain ⟨k, hk⟩ := hfreq.exists
  exact hσP k hk

/-! ## (F2-iii) The glue -/

/-- **(B-2-fwd) over the row floor (F2-i) and `Thm1560SlabRadiusCompareAwayStatement` (F2-ii).**
The band family of `z` has slab radii `≥ c ≥ r := min(c, 1/2)` by (F2-i); `t(z) < -1/2` gives
`t(z) + r²/4 < 0`, so the transfer `thm1560_ofReal_half_le_slabRadius_of_family_away` gives
`r̃(z) ≥ r/2`, whatever subsequence selected `r̃`. -/
theorem weakBckwdsDevSlabForwardSliceFloor_of_children
    (hrow : WeakBckwdsDevSlabSliceRowFloorStatement.{u} E)
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E) :
    WeakBckwdsDevSlabForwardSliceFloorStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad q₀ G hq₀
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim q₀ G hq₀
  have hr : 0 < min c (1 / 2) := lt_min hc one_half_pos
  refine ⟨min c (1 / 2) / 2, half_pos hr, fun z hz hzt hband => ?_⟩
  obtain ⟨κb, s, p, hκb, hconv, hbev⟩ := hband
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hz0 : (z.time : ℝ) < 0 := by linarith [hzt.2]
  have hrt : (z.time : ℝ) + min c (1 / 2) ^ 2 / 4 < 0 := by
    have h1 : min c (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h3 : min c (1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [hzt.2]
  refine thm1560_ofReal_half_le_slabRadius_of_family_away haway htol hlim hRad hκb hz hz0 hconv
    hr hrt ?_
  filter_upwards [hev z hz hzt κb s p hκb hconv hbev] with m hm
  exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hm

/-- **(B-2) over (F2-i) and (F2-ii)**, through (B-2-fwd) and J624's
`weakBckwdsDevSlabBackwardSliceFloor_of_forward` (`(-132, -1] ⊆ (-132, -1/2)`). -/
theorem weakBckwdsDevSlabBackwardSliceFloor_of_children
    (hrow : WeakBckwdsDevSlabSliceRowFloorStatement.{u} E)
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E) :
    WeakBckwdsDevSlabBackwardSliceFloorStatement.{u} E :=
  weakBckwdsDevSlabBackwardSliceFloor_of_forward
    (weakBckwdsDevSlabForwardSliceFloor_of_children hrow haway)

end RicciFlow.Bamler.Structure
