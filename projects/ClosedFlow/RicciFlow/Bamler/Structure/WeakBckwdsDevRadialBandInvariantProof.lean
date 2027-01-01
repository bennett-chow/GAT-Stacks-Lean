/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSliceRadiusFloorPosQProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalTransport

/-! # b2 (the radial band passes forwards along `∂_𝔱`) over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753) and
l.5826–5829 (`∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0`); Bamler II Theorem 9.31 (b), (c). Source note:
the project notes
`the project notes`, §2a.

`weakBckwdsDevRadialBandInvariant_of_children` proves the frozen
`WeakBckwdsDevRadialBandInvariantStatement` (b2, `WeakBckwdsDevSurvivalFloorExitPosQ.lean`)
over two children.

* **(i) row transport** `WeakBckwdsDevRowRadialTransportStatement`: on the rows, a row point in
  the band `(q₀, G)` at a slab time `s ∈ [-5/2, -1/2]` stays in the band `(q₀/2, G')` along its
  (static) row worldline at every slab time `σ ∈ [s - 1/2, t₂]`, eventually in the row index,
  with `G'` depending only on `(q₀, G, t₂)`. This is the row form of `∂_𝔱 q∞ = 0`,
  `∂_𝔱 y∞ = 0` and `f = W + (q + |y|²)/4τ`.
* **(ii) family survivor** `LimitRowBandFamilySurvivorStatement`: row points converging within
  `C` (at varying times) to a regular `x` converge, read at a later survival time `σ < 0` of
  `x`, to the survivor `x(σ)`. Proved here (`limitRowBandFamilySurvivor_of_timeNormalize`) over
  **(ii-a) time normalization** `LimitRowFamilyTimeNormalizeStatement` (the same row points
  read at the constant time `t(x)` converge to `x`, Bamler II Theorem 9.31 (b), (c) at one
  regular point) and the proved `limitRowSurvivorTransport` on the window `(t(x) - 1, 0)`.

`weakBckwdsDevRadialBandInvariant_of_rowTransport_timeNormalize` is b2 over (i) and (ii-a).

The assembly passes to the tail `m ↦ κ (m + M)` of the band family (so that every row of it
reaches back to the survival times), applies (ii) at `σ` and reads (i) along the family. The
row values never leave the rows, so no limit function `q∞` is needed.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
`WeakBckwdsDevSurvivalFloorExitStatement`, the endpoint floor nor the static-limit times clause
is a binder of any statement here. Child (ii) assumes survival; it does not produce it.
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

/-! ## The children -/

variable (E) in
/-- **Child (i): row transport of the radial band** (Bamler III, `eq_q_infty_idenitities`,
l.5753, and l.5828, at the row level). For rows satisfying (i)–(v), every `q₀ > 0`, `G` and
`t₂ < 0` there is `G'` such that, eventually in the row index `j`, every row point `x` with
`qⱼ(x, Tⱼ + s) ≥ q₀` and `fⱼ(x, Tⱼ + s) ≤ G` at a slab time `s ∈ [-5/2, -1/2]` has
`qⱼ(x, Tⱼ + σ) ≥ q₀/2` and `fⱼ(x, Tⱼ + σ) ≤ G'` at every slab time `σ ∈ [s - 1/2, t₂]`.

*Why true (route).* A continuity argument in `σ` from `s`. While `(x, Tⱼ + σ)` stays in the band
`(q₀/2, G' + 1)`, child (i) of b1 (`WeakBckwdsDevRowRadialRadiusFloorStatement`) gives
`r_Rm ≥ c` there, so the row is smooth with bounded derivatives on `P(x, Tⱼ + σ; c)`, and the
conjugate kernel density is bounded below there (`fⱼ` bounded, gradient bound). The
`εⱼ`-static, `εⱼ`-selfsimilar and strong splitting bounds are `L²` bounds against that density
on `[Tⱼ - εⱼ⁻¹, Tⱼ - εⱼ]`; with the derivative bounds they become pointwise: `|Ric|`,
`|∇²fⱼ - g/2τ|`, `|∇²yⱼ|` and `|τ|∇fⱼ|² - (fⱼ - Wⱼ)|` are `o(1)` at `(x, Tⱼ + σ)`. Then
`∂_σ qⱼ = -4(fⱼ - Wⱼ) + 4τ ∂_σ fⱼ - 2Σ yⱼ Δyⱼ = o(1)` and `∂_σ yⱼ = Δyⱼ = o(1)`, so
`qⱼ(x, ·)` and `|yⱼ(x, ·)|` move by `o(1)` over `[s - 1/2, t₂]`, and
`fⱼ = Wⱼ + (qⱼ + |yⱼ|²)/4τ ≤ 0 + (4·3(G + Y) + o(1))/(4|t₂|)`, using `Wⱼ ∈ [-Y, 0]` and
`τ ≥ |t₂|`. The band is never left.

*Refute verdict.* Survives. Static flat rows: `q = x²ₙ₋₁ + x²ₙ` is constant along worldlines and
`f = |x|²/4τ` grows like `1/τ`, which is why `G'` depends on `t₂ < 0`. Halving `q₀` absorbs the
`o(1)`. Shrinking solitons are excluded by staticity. The backward margin `1/2` keeps
`σ ≥ -3` inside the region of child (i) of b1. -/
def WeakBckwdsDevRowRadialTransportStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∃ G' : ℝ, ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s σ : ℝ),
      s ∈ Icc (-5 / 2 : ℝ) (-1 / 2) → σ ∈ Icc (s - 1 / 2) t₂ →
      q₀ ≤ (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
        ((weakBckwdsDevSlabRows h L hξ hD j).T + s) x →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T + s)
        (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p x ≤ G →
      q₀ / 2 ≤ (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
          ((weakBckwdsDevSlabRows h L hξ hD j).T + σ) x ∧
        kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
          (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T + σ)
          (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p x ≤ G'

variable (E) in
/-- **Child (ii): a converging family follows the survival worldline** (Bamler II Theorem 9.31
(b), (c): smooth convergence on `ℛ`, time-preserving maps with `ψ_k^* ∂_t → ∂_t`, convergence
within `C` of regular points is `ψ_k⁻¹`-convergence). For an `𝔽`-limit of limit rows with
tolerances tending to `0`, row points `p m` of `Z (φ (κ m))` at slab times `s m` converging
within `C` to a regular point `x`, and a survival time `σ ∈ [t(x), 0)` of `x` in the regular
part of `R` such that every row of the family reaches back to `t(x)`: the same row points read at
the slab time `σ` converge within `C` to the survivor `x(σ)`. Proved below over the
time normalization (`limitRowBandFamilySurvivor_of_timeNormalize`).

*Why true (route).* The worldline segment `x([t(x), σ])` is a compact subset of `ℛ ⊆ ℛ*`
(`limitRowRegularStar`, on a window `(a, 0)`, `a < t(x)`, of a tail with its `Setting`,
`IsLimitRowSlabLimit.exists_setting_restrict`). Near `x` the family is `o(1)`-close to
`ψ_k(x)`, and since `s m → t(x)` and the rows are smooth there with `ψ_k^* ∂_t → ∂_t`, the static
row worldline of `p m` meets the slice `t(x)` within `o(1)` of `ψ_k(x)`
(`PointConvergesWithin.of_tendsto_edist`). From the constant-time family at `t(x)` the proved
`limitRowSurvivorTransport` (on `R|(a, 0)`, via `survivesTo_restrictRegularPart_iff`) carries
the convergence to `σ`.

*Refute verdict.* Survives. Not vacuous: static flat rows. Without survival it fails (a regular
worldline can die forwards, Bamler II, example after Theorem 9.58). Without the `shiftStart`
binder the row points at `σ` need not exist. `σ < 0` keeps `σ` off the singleton slice `0`. -/
def LimitRowBandFamilySurvivorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
    ∀ (x : R.flow.regularPart) (κ : ℕ → ℕ), StrictMono κ →
    ∀ (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M),
      LimitRowPointsConvergeWithin C κ s p x.val →
    ∀ σ : ℝ, ((x : R.flow.SpaceTime).time : ℝ) ≤ σ → σ < 0 →
      σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      (∀ m, (Z (φ (κ m))).shiftStart ≤ ((x : R.flow.SpaceTime).time : ℝ)) →
      LimitRowPointsConvergeWithin C κ (fun _ => σ) p
        ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

variable (E) in
/-- **Child (ii-a): time normalization of a family converging to a regular point** (Bamler II
Theorem 9.31 (b), (c)). For an `𝔽`-limit of limit rows with tolerances tending to `0` and row
points `p m` of `Z (φ (κ m))` at slab times `s m` converging within `C` to a regular point `x`
at a time `t(x) < 0`, every row of the family reaching back to `t(x)`: the same row points read
at the slab time `t(x)` converge within `C` to `x`.

*Why true (route).* `x ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar` on a window `(a, 0)`, `a < t(x)`, of a
tail with its `Setting`). Near `x` the rows converge smoothly along the whole sequence with
`ψ_k^* ∂_t → ∂_t`; the family is eventually `o(1)`-close to `ψ_k` of a point near `x` at time
`s m`, the row metrics have bounded time derivative there, and `s m → t(x)`, so the static row
worldline of `p m` meets the slice `t(x)` within `o(1)` of `ψ_k(x)`. Convergence within `C` of
regular points is `ψ_k⁻¹`-convergence (`PointConvergesWithin.of_tendsto_edist`).

*Refute verdict.* Survives. Not vacuous: static flat rows. It fails at singular `x` (a row
curvature bubble moves the static worldline by `O(1)` in `o(1)` time relative to the scale), so
regularity is a binder; `shiftStart ≤ t(x)` makes the row points at `t(x)` exist. -/
def LimitRowFamilyTimeNormalizeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (x : R.flow.SpaceTime), x ∈ R.flow.regularPart → (x.time : ℝ) < 0 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M),
      LimitRowPointsConvergeWithin C κ s p x →
      (∀ m, (Z (φ (κ m))).shiftStart ≤ (x.time : ℝ)) →
      LimitRowPointsConvergeWithin C κ (fun _ => (x.time : ℝ)) p x

/-! ## Child (ii) over the time normalization -/

/-- **Child (ii) over the time normalization (ii-a) and the proved survivor transport.** The
family is first read at the constant slab time `t(x)` (ii-a). On the open window
`J = (t(x) - 1, 0)` the survival of `x` to `σ` in `R` is survival in the regular part of `R|J`
(`survivesTo_restrictRegularPart_iff`), and the proved `limitRowSurvivorTransport` carries the
convergence from `t(x)` to `σ`. -/
theorem limitRowBandFamilySurvivor_of_timeNormalize
    (hnorm : LimitRowFamilyTimeNormalizeStatement.{u} E) :
    LimitRowBandFamilySurvivorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat x κ hκ s p hconv σ hxσ hσ0 hσs hss
  have hR : R.times = Iic 0 := hZ.2.1
  have hab : ((x : R.flow.SpaceTime).time : ℝ) - 1 < 0 := by linarith
  have hJ : Ioo (((x : R.flow.SpaceTime).time : ℝ) - 1) 0 ⊆ R.times := by
    intro r hr
    rw [hR]
    exact mem_Iic.2 hr.2.le
  have hconc := (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hcJ : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (MetricFlow.IsHConcentrated.restrict _ hconc hJ))
  have hopen : IsOpen (Subtype.val ⁻¹' Ioo (((x : R.flow.SpaceTime).time : ℝ) - 1) 0 :
      Set R.times) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleft : ∀ r : Ioo (((x : R.flow.SpaceTime).time : ℝ) - 1) 0,
      MetricFlow.IsLeftAccumulationTime (Ioo (((x : R.flow.SpaceTime).time : ℝ) - 1) 0) r := by
    intro r
    have h1 : ((x : R.flow.SpaceTime).time : ℝ) - 1 < r := r.2.1
    have h2 : (r : ℝ) < 0 := r.2.2
    refine MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Ioo r
      ⟨⟨(((x : R.flow.SpaceTime).time : ℝ) - 1 + r) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show (((x : R.flow.SpaceTime).time : ℝ) - 1 + r) / 2 < (r : ℝ) by linarith
  have hsv := RicciFlowSpacetime.survivesTo_survivalPoint hσs
  have hzt : ((((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ :
      R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = σ := hsv.time_eq
  have hxJ : ((x : R.flow.SpaceTime).time : ℝ) ∈
      Ioo (((x : R.flow.SpaceTime).time : ℝ) - 1) 0 := ⟨by linarith, by linarith⟩
  have hzJ : ((((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ :
      R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) ∈
      Ioo (((x : R.flow.SpaceTime).time : ℝ) - 1) 0 := by
    rw [hzt]
    exact ⟨by linarith, hσ0⟩
  obtain ⟨x', hx'e⟩ : ∃ x', MetricFlow.restrictRegularPartHomeomorph hJ ordConnected_Ioo hopen
      hleft x' = ⟨x, hxJ⟩ := ⟨_, Homeomorph.apply_symm_apply _ _⟩
  obtain ⟨zz, hzze⟩ : ∃ zz, MetricFlow.restrictRegularPartHomeomorph hJ ordConnected_Ioo hopen
      hleft zz = ⟨(R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ, hzJ⟩ :=
    ⟨_, Homeomorph.apply_symm_apply _ _⟩
  have hsurvJ : ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
      (Ioo_nontrivial_of_lt hab) hcJ).SurvivesTo x' σ zz := by
    refine (MetricFlow.survivesTo_restrictRegularPart_iff hJ ordConnected_Ioo hopen hleft hI
      hIn (Ioo_nontrivial_of_lt hab) hcompat hcJ x' zz σ).2 ?_
    rw [hx'e, hzze]
    exact hsv
  have hconv0 := hnorm Y Z hlim φ R C hZ x.val x.2 (by linarith) κ hκ s p hconv hss
  have hv : (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val =
      x.val :=
    congrArg (fun w => w.val.val) hx'e
  have hx0 : CentredLimitPointsConverge C κ (fun _ => ((x : R.flow.SpaceTime).time : ℝ)) p
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val := by
    rw [hv]
    exact hconv0
  have hfin := limitRowSurvivorTransport Y Z hlim φ R C hZ κ hκ p
    (((x : R.flow.SpaceTime).time : ℝ) - 1) 0 ((x : R.flow.SpaceTime).time : ℝ) σ hab hJ hcJ
    x' zz hss hxσ hx0 hsurvJ
  have hv' : (R.flow.restrictSpaceTimeEquiv hJ (zz : (R.flow.restrict hJ).SpaceTime)).val =
      ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val :=
    congrArg (fun w => w.val.val) hzze
  rw [hv'] at hfin
  exact hfin

/-! ## The assembly -/

/-- **b2 over the row transport and the family survivor.** The band family of `x` is passed to
its tail `m ↦ κ (m + M)`, all of whose rows reach back past `-3`. At a survival time
`σ ∈ [t(x), t₂]` the same row points read at `σ` converge within `C` to `x(σ)` (ii), and
eventually their slab times lie in `(t(x) - 1/2, t(x) + 1/2) ⊆ [-5/2, -1/2]`, so the row
transport (i) puts them in the band `(q₀/2, G')`. -/
theorem weakBckwdsDevRadialBandInvariant_of_children
    (hrow : WeakBckwdsDevRowRadialTransportStatement.{u} E)
    (hsurv : LimitRowBandFamilySurvivorStatement.{u} E) :
    WeakBckwdsDevRadialBandInvariantStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift _ hI hIn hcompat x hxt q₀ G
    hq₀ hband t₂ ht₂
  obtain ⟨G', hev⟩ := hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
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
  have hs : Tendsto s atTop (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) := hconv.tendsto_time
  have hsM : Tendsto (fun m => s (m + M)) atTop (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) :=
    hs.comp (tendsto_add_atTop_nat M)
  have hφκ : Tendsto (fun m => φ (κ (m + M))) atTop atTop :=
    (hZ.1.comp hκM).tendsto_atTop
  have hlo : ∀ᶠ m in atTop, ((x : R.flow.SpaceTime).time : ℝ) - 1 / 2 < s (m + M) :=
    hsM.eventually (lt_mem_nhds (by linarith))
  have hhi : ∀ᶠ m in atTop, s (m + M) < ((x : R.flow.SpaceTime).time : ℝ) + 1 / 2 :=
    hsM.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hφκ.eventually hev, (tendsto_add_atTop_nat M).eventually hbev, hlo, hhi]
    with m h1 h2 h3 h4
  exact h1 (p (m + M)) (s (m + M)) σ
    ⟨by linarith [hxt.1], by linarith [hxt.2]⟩ ⟨by linarith [hσ.1], hσ.2⟩ h2.1 h2.2

/-- **b2 over the row transport (i) and the time normalization (ii-a).** -/
theorem weakBckwdsDevRadialBandInvariant_of_rowTransport_timeNormalize
    (hrow : WeakBckwdsDevRowRadialTransportStatement.{u} E)
    (hnorm : LimitRowFamilyTimeNormalizeStatement.{u} E) :
    WeakBckwdsDevRadialBandInvariantStatement.{u} E :=
  weakBckwdsDevRadialBandInvariant_of_children hrow
    (limitRowBandFamilySurvivor_of_timeNormalize hnorm)

end RicciFlow.Bamler.Structure
