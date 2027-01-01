/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialTransportPrime

/-! # b1″ and b2″: the band floor and the band invariance along a prescribed subsequence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (a) (l.4743, the selection
l.4770–4860), the Claim `eq_tdrrm_q_bound` (l.5802–5829; the row approximants of `x'∞`, l.5810,
"for infinitely many `i`", l.5813–5820), and l.5831–5834. Source note:
the project notes
`the project notes`, §2a.

**Why.** The consumer 3b′-S′ (`weakBckwdsDevCaptureStaticPersistence'_of_children`) selects
`r̃` along a fresh `ψ` and feeds b1 the arbitrary band family that b2 produces at `x(σ)`. b1 then
has to compare a family along an unrelated subsequence with `r̃` (the family transfer b1-ii).
Here the selection is made inside the index sequence of the band family of `x` (i), and the band
is transported along that same sequence (b2″), so b1 only reads `r̃` along families indexed by
`ψ` itself (b1″), which is the defining window convergence of `r̃`.

**Frozen here (add-only).**

* **Along** `Thm1560SlabRadiusAlongSelectionStatement`: along a family indexed by the selection
  sequence `ψ` itself and converging within `C` to `z`, `t(z) < 0`, the slab radii tend to `r̃(z)`.
* **b1″** `WeakBckwdsDevSliceRadiusFloorPosQStatement''`: b1 for band families indexed by `ψ`.
* **b2″** `WeakBckwdsDevRadialBandInvariantStatement''`: b2 for a band family indexed by a
  prescribed `ψ`; the output family at `x(σ)` is the same points along the same `ψ`.

**Proved here.**

* (i) `thm1560_exists_slabWindowRadius_subseq`: `r̃` selected along a subsequence of a given
  strictly increasing `κ₀` (the diagonal argument started at `κ₀`).
* `weakBckwdsDevSliceRadiusFloorPosQ''_of_children`: b1″ over b1-i′ and Along.
* `weakBckwdsDevRadialBandInvariant''_of_children`: b2″ over b2-i′ and the family survivor.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*`, the static-limit times clause, the all-band-point b1-i,
a radial mass statement, b1-ii nor `Thm1560SlabRadiusCompareAway*` is a binder here.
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

/-! ## (i) The selection inside a given subsequence -/

/-- **The diagonal selection of a window radius inside a given subsequence `κ₀`.** As
`exists_subseq_selbrWindowConv`, with the diagonal argument started at `κ₀`. -/
theorem exists_subseq_selbrWindowConv_of_subseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hsel : SelbrPointSelection Z φ R C ρr) (hext : SelbrExtension Z φ R C ρr)
    {κ₀ : ℕ → ℕ} (hκ₀ : StrictMono κ₀) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ rad : R.flow.SpaceTime → ℝ≥0∞,
      ∀ z, SelbrWindowConv Z φ R C ρr (κ₀ ∘ ρ) z (rad z) := by
  have hshift : ∀ (κ : ℕ → ℕ) (z : R.flow.SpaceTime) (v : ℝ≥0∞) (m : ℕ),
      (StrictMono (fun k => κ (k + m)) → SelbrWindowConv Z φ R C ρr (fun k => κ (k + m)) z v) →
      (StrictMono κ → SelbrWindowConv Z φ R C ρr κ z v) := fun κ z v m h hκ =>
    selbrWindowConv_of_shift hlim hZ ρr hκ m (h (hκ.comp fun _ _ h => Nat.add_lt_add_right h m))
  have hsel' : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ z : R.flow.SpaceTime,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ v : ℝ≥0∞,
        Hered (fun κ z v => StrictMono κ → SelbrWindowConv Z φ R C ρr κ z v) (κ ∘ ρ) z v := by
    intro κ hκ z
    obtain ⟨ρ, hρ, v, hv⟩ := hsel κ hκ z
    exact ⟨ρ, hρ, v, fun σ hσ _ => hv σ hσ⟩
  have hext' : ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : ℝ≥0∞,
        Hered (fun κ z v => StrictMono κ → SelbrWindowConv Z φ R C ρr κ z v) κ q v) →
      ∃ rad : R.flow.SpaceTime → ℝ≥0∞, ∀ z,
        (StrictMono κ → SelbrWindowConv Z φ R C ρr κ z (rad z)) := by
    obtain ⟨Q, hQ, hQe⟩ := hext
    refine ⟨Q, hQ, fun κ hκ hq => ?_⟩
    obtain ⟨rad, hrad⟩ := hQe κ hκ fun q hqQ => by
      obtain ⟨v, hv⟩ := hq q hqQ
      exact ⟨v, fun σ hσ => hv σ hσ (hκ.comp hσ)⟩
    exact ⟨rad, fun z _ => hrad z⟩
  obtain ⟨ρ, hρ, rad, hrad⟩ := exists_subseq_forall_of_diagonal _ hshift hsel' hext' hκ₀
  exact ⟨ρ, hρ, rad, fun z => hrad z (hκ₀.comp hρ)⟩

/-- **(i) `r̃` selected inside a given subsequence `κ₀`** (Bamler III, `Lem_tdrrm` (a): "consider
an arbitrary subsequence … pass to a further subsequence", l.4742–4743). -/
theorem thm1560_exists_slabWindowRadius_subseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ₀ : ℕ → ℕ} (hκ₀ : StrictMono κ₀) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ Rad : R.flow.SpaceTime → ℝ≥0∞,
      Thm1560IsSlabWindowRadius Z φ R C (κ₀ ∘ ρ) Rad := by
  obtain ⟨ρ, hρ, rad, hrad⟩ := exists_subseq_selbrWindowConv_of_subseq hlim hZ
    (selbrSlabRadius Z R) (thm1560WindowPointSelection Y Z hlim φ R C hZ)
    (thm1560WindowExtension_of_children thm1560WindowCompare thm1560WindowFamilyExtension
      Y Z hlim φ R C hZ) hκ₀
  exact ⟨ρ, hρ, rad, hκ₀.comp hρ, hrad⟩

/-! ## The frozen nodes -/

variable (E) in
/-- **Along: the selected radius along a family indexed by the selection sequence** (Bamler III,
`Lem_tdrrm` (a), l.4743). For an `𝔽`-limit of limit rows with tolerances tending to `0`, a radius
`r̃` selected along `ψ` (`Thm1560IsSlabWindowRadius`), and row points `p m` of `Z (φ (ψ m))` at
slab times `s m` converging within `C` to `z` with `t(z) < 0`: the slab radii at `(p m, s m)`
tend to `r̃(z)`.

*Why true (route).* This is the window clause `SelbrWindowConv` of `r̃` read on one family. Take
the window `(t(z) - 1, 0)` and a far tail `N` of `φ ∘ ψ` with its `Setting`
(`IsLimitRowSlabLimit.exists_setting_restrict` for the subsequence limit); the family has slab
times in the window eventually, so a tail of it is a window family of that tail
(`restrictCorrespondence_pointConvergesWithin_of_mem`), with `C.reindex (Option.map ψ)` matched to
`thm1528SubseqCorrespondence Z φ R C ψ` (`thm1528SubseqCorrespondence_heq`). Its radii tend to
`r̃(z)`, and a tail of a sequence converges iff the sequence does. The argument is that of
`thm1560_ofReal_le_slabRadius_of_eventually`, without the passage from `φ` to `φ ∘ ψ`.

*Refute verdict.* Survives; it is the definition of `r̃` read on one family, and it needs no
regularity of `z`. Only families indexed by `ψ` itself are covered: along a proper subsequence
of `ψ` the window clause along `ψ` is not hereditary as stated, and along an unrelated
subsequence it says nothing (that is b1-ii). `t(z) < 0` keeps `z` off the pole slice. -/
def Thm1560SlabRadiusAlongSelectionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
    ∀ (s : ℕ → ℝ) (p : ∀ m, (Z (φ (ψ m))).M) (z : R.flow.SpaceTime), (z.time : ℝ) < 0 →
      LimitRowPointsConvergeWithin C ψ s p z →
      Tendsto (fun m => selbrSlabRadius Z R (φ (ψ m)) (p m) (s m)) atTop (𝓝 (Rad z))

variable (E) in
/-- **b1″: the slice floor of `r̃` on band families indexed by the selection sequence**
(Bamler III, Claim `eq_tdrrm_q_bound`, l.5802–5829, with the approximants of l.5810 along the
sequence that defines `r̃`, l.4743). As b1 (`WeakBckwdsDevSliceRadiusFloorPosQStatement`), for a
radius `r̃` selected along `ψ`, but the band at `z` is given by a family indexed by `ψ` itself.

*Why true (route).* `weakBckwdsDevSliceRadiusFloorPosQ''_of_children`: b1-i′ gives slab radii
`≥ c` eventually along the family, with `c` independent of `z`, and Along gives that these radii
tend to `r̃(z)`.

*Refute verdict.* Survives. It is implied by b1 (a family indexed by `ψ` is a band family in the
sense of `WeakBckwdsDevRadialBand`). Static flat rows: `r̃ = ∞`. Static flat cone rows:
`r̃ ≈ c√q ≥ c√q₀`. `q₀ > 0`, `G` and `t₂ < 0` are needed as in b1. -/
def WeakBckwdsDevSliceRadiusFloorPosQStatement'' : Prop :=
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
    ∀ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
      Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad →
    ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart →
      (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
      ∀ (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
        LimitRowPointsConvergeWithin C κ s p z →
        LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
          (fun j => y (L.subsequence (ξ j))) s p q₀ G →
        ENNReal.ofReal ρ ≤ Rad z

variable (E) in
/-- **b2″: the radial band passes forwards along a prescribed sequence** (Bamler III,
`eq_q_infty_idenitities`, l.5753, and l.5831–5834). In the situation of b2, for a regular `x`
with `t(x) ∈ [-2, -1]` and a band family `(p m, s m)` of `x` indexed by a prescribed strictly
increasing `κ` with `κ m ≥ M`: for every `t₂ < 0` there is `G'` such that at every survival time
`σ ∈ [t(x), t₂]` of `x` the same row points read at `σ` converge within `C` to `x(σ)`, along the
same `κ`, and lie in the band `(q₀/2, G')` eventually.

*Why true (route).* `weakBckwdsDevRadialBandInvariant''_of_children`: the convergence is the
family survivor (ii) (proved over the proved time normalization), and the band is b2-i′. Only the
regular worldline `x([t(x), σ])` and row points approximating it are used.

*Refute verdict.* Survives. It implies b2 (the output family is a band family of `x(σ)`). Static
flat rows: the band passes with `G' ≈ G/|t₂|`. Survival of `x` to `σ` is a binder: without it
`x(σ)` is not defined. `κ m ≥ M` makes the rows reach back past `t(x)`. -/
def WeakBckwdsDevRadialBandInvariantStatement'' : Prop :=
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
    ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    ∀ (κ : ℕ → ℕ), StrictMono κ → (∀ m, M ≤ κ m) →
    ∀ (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      LimitRowPointsConvergeWithin C κ s p x.val →
    ∀ q₀ G : ℝ, 0 < q₀ →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
    ∀ t₂ : ℝ, t₂ < 0 →
    ∃ G' : ℝ, ∀ σ ∈ Icc ((x : R.flow.SpaceTime).time : ℝ) t₂,
      σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      LimitRowPointsConvergeWithin C κ (fun _ => σ) p
          ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val ∧
        LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
          (fun j => y (L.subsequence (ξ j))) (fun _ => σ) p (q₀ / 2) G'

/-! ## The closures -/

/-- **b1″ over b1-i′ and Along.** b1-i′ at `(q₀, G, t₂)` gives `c > 0` and slab radii `≥ c`
eventually along the family; Along gives that they tend to `r̃(z)`. -/
theorem weakBckwdsDevSliceRadiusFloorPosQ''_of_children
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E)
    (halong : Thm1560SlabRadiusAlongSelectionStatement.{u} E) :
    WeakBckwdsDevSliceRadiusFloorPosQStatement''.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS κ Rad hRad q₀ G t₂ hq₀ ht₂
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS q₀ G t₂ hq₀ ht₂
  refine ⟨c, hc, fun z hz hzt s p hconv hband => ?_⟩
  have hT := halong Y _ ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto
    hD) φ R C hZ κ Rad hRad s p z (by linarith [hzt.2]) hconv
  exact ge_of_tendsto hT (hev z hz hzt κ s p hRad.1 hconv hband)

/-- **b2″ over b2-i′ and the family survivor (ii).** -/
theorem weakBckwdsDevRadialBandInvariant''_of_children
    (hrow : WeakBckwdsDevRowRadialTransportStatement'.{u} E)
    (hsurv : LimitRowBandFamilySurvivorStatement.{u} E) :
    WeakBckwdsDevRadialBandInvariantStatement''.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS hI hIn hcompat x hxt κ hκ
    hκM s p hconv q₀ G hq₀ hband t₂ ht₂
  obtain ⟨G', hev⟩ :=
    hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS hI hIn hcompat q₀ G t₂ hq₀ ht₂
  refine ⟨G', fun σ hσ hσs => ⟨?_, hev x hxt κ s p hκ hconv hband σ hσ hσs⟩⟩
  have hss : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).shiftStart ≤
      ((x : R.flow.SpaceTime).time : ℝ) := by
    intro m
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hκM m)
    have h3 := hshift k
    rw [← hk] at h3
    linarith [hxt.1]
  exact hsurv Y _ ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD)
    φ R C hZ hI hIn hcompat x κ hκ s p hconv σ hσ.1 (by linarith [hσ.2]) hσs hss

end RicciFlow.Bamler.Structure
