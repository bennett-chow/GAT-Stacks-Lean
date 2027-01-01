/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedSpacetimeStarCoverFiniteSplit

/-! # Child (W) `LimitRowSlabLimitOnStarCover`: Theorem 15.28(a) on a window limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4988–4995) at `Δ = 4` (`Cor_working_ass_holds`, l.5996) in
the setting of Subsection `subsec_setup_limit` (l.4471–4480) with `I_∞ = (-S, 0]`; Lemma 15.16
(`Lem_tdrrm`, l.4741–4748), (a) the curvature scale `r̃_Rm` and (b) `𝒮 ⊆ 𝒮* = {r̃_Rm = 0}`.

`limitRowSlabLimitOnStarCover_of_children` closes the frozen child (W)
`LimitRowSlabLimitOnStarCoverStatement` of `NoncollapsedSpacetimeStarCoverFiniteSplit.lean`.

## Which steps of `rowLimitSingularStarCover_four` use the full slab

The proof of the full-slab theorem (`NoncollapsedSpacetimeStarCoverSplit.lean:77`) has four
steps, and each one only reads a window `(a, 0)` of the limit, `a < -T`:

1. `thm1528RadiusSelection`: a subsequence and `r̃` for every window (over `IsLimitRowSlabLimit`
   and `tolerance → 0`);
2. `IsLimitRowSlabLimit.exists_setting_restrict`: the Section 9.4 `Setting` of the window
   `(a, 0)` for a far tail (`tolerance → 0` only to get `shiftStart < a`);
3. `thm1528Cover_four_euclidean` (`thm1528Cover_of_pole_le` with `limitRowWindowRadiusTransfer`,
   or `thm1528Cover_dimOne`): Theorem 15.28(a) on the window;
4. `thm1528RadiusSingular_of_chartRealization` (`Lem_tdrrm`(b)): `r̃ = 0` on `𝒮` at window
   times.

All four are stated over `IsLimitRowSlabLimit` (`R.times = (-∞, 0]`) and `tolerance → 0`, and
their window objects (`limitRowWindow`, `limitRowWindowCorrespondence`, `IsThm1528Radius`) are
typed over `Iic 0`. A window limit over `(-S, 0]` is not the restriction of a full slab limit
(the rows have windows of bounded length `ε_k⁻¹ > S`, so no full limit exists), and the J234
finite-window machinery (`boxFiniteWindowShared`) only produces the window limit. So no
reduction to the proved theorem is available: the four steps get `…On` siblings, over the
window objects `limitRowWindowOn`, `limitRowWindowCorrespondenceOn`, `IsThm1528RadiusOn` defined
here for any time set `A`. For `I_∞ = (-S, 0]` every row already starts below `-S`
(`shiftStart = -ε_k⁻¹ < -S`), so every window `(a, 0)` with `-S ≤ a` serves the whole
sequence (`M = 0`).

## Children

* (W1) `LimitRowSlabLimitOnSettingStatement`: the `Setting` adapter (step 2), proved here
  (`limitRowSlabLimitOnSetting`);
* (W2) `LimitRowSlabLimitOnRadiusSelectionStatement`: `r̃` along a subsequence (step 1);
* (W3) `LimitRowSlabLimitOnCoverStatement`: Theorem 15.28(a) at `Δ = 4` on a window (step 3);
* (W4) `LimitRowSlabLimitOnRadiusSingularStatement`: `𝒮 ⊆ {r̃ = 0}` on a window (step 4).

`limitRowSlabLimitOnStarCover_of_selection_cover_singular` is (W) over (W2)–(W4).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `BoxesTwoSixteenEighteenSweep`,
`NashRowStarCoverGlue` or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The window data over a general time set `A` -/

/-- The family `ℕ ∪ {∞}` of a limit-row slab limit over the time set `A`. -/
abbrev limitRowFamilyOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A) :
    ∀ o : Option ℕ, MetricFlowPair.{0} (o.elim A (fun k => Icc (Z (φ k)).shiftStart 0)) :=
  varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0) (fun k => (Z (φ k)).slabPair) R

/-- The tail `k ↦ k + M` of the family over `A`. -/
abbrev limitRowTailOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (M : ℕ) (o : Option ℕ) :
    MetricFlowPair.{0} ((o.map (fun k => k + M)).elim A
      (fun k => Icc (Z (φ k)).shiftStart 0)) :=
  limitRowFamilyOn Z φ R (o.map (fun k => k + M))

/-- The tail pairs over `A` restricted to the window `Ioo a 0`. -/
abbrev limitRowWindowOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (M : ℕ) (a : ℝ) (o : Option ℕ) :
    MetricFlowPair.{0} ((o.map (fun k => k + M)).elim A
      (fun k => Icc (Z (φ k)).shiftStart 0) ∩ Ioo a 0) :=
  (limitRowTailOn Z φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)

/-- The tail correspondence over `A` restricted to the window `Ioo a 0`. -/
abbrev limitRowWindowCorrespondenceOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow) A)
    (M : ℕ) (a : ℝ) :
    MetricFlow.Correspondence.{0, 0} (fun o => (limitRowWindowOn Z φ R M a o).flow)
      (A ∩ Ioo a 0) :=
  restrictIndexedCorrespondence (limitRowTailOn Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)

/-- A point of the limit `R` at a window time, as a point of the window limit flow. -/
def limitRowWindowPointOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (M : ℕ) (a : ℝ) {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0)
    (y : R.flow.Slice ⟨s, hs⟩) : (limitRowWindowOn Z φ R M a none).flow.SpaceTime :=
  ⟨⟨s, ⟨⟨R.subset hs, hsw⟩, hs⟩⟩, y⟩

/-- The point of the underlying row manifold under a point of the `k`-th window row. -/
def limitRowWindowRowPointOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (M : ℕ) (a : ℝ) (k : ℕ) (z : (limitRowWindowOn Z φ R M a (some k)).flow.SpaceTime) :
    (Z (φ (k + M))).M :=
  z.point.val

/-- **`r̃_Rm` (`Lem_tdrrm`(a)) on a window of a limit over `A`** (sibling of
`IsThm1528Radius`): for every limit point `z` at a window time and every sequence of row points
converging to it within the window correspondence, the curvature scales of the rows (at the
untranslated times `Tᵢ + tᵢ`) converge to `rad z`. -/
def IsThm1528RadiusOn [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y)
    (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A)
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow) A)
    (M : ℕ) (a : ℝ) (rad : R.flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ (z : R.flow.SpaceTime) (hsw : (z.time : ℝ) ∈ Ioo a 0)
    (W : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime),
    W none = limitRowWindowPointOn Z φ R M a z.time.2 hsw z.point →
    (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
    Tendsto (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPointOn Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) atTop (𝓝 (rad z))

/-! ## The children -/

variable (E) in
/-- **Child (W1): the `Setting` adapter on a window limit** (sibling of
`IsLimitRowSlabLimit.exists_setting_restrict`). For limit rows of window length `ε_k⁻¹ > S`, an
`𝔽`-limit `(φ, R, C)` over `(-S, 0]`, `-S ≤ a` and any tail `M`: every slab of the tail starts
below `a`, and the tail pairs and correspondence restricted to `(a, 0)` satisfy `Setting` of
Bamler II, Section 9.4, with `J = ∅ ∩ (a, 0)` and `H_n`.
*Source:* Bamler II, Section 9.4 (the standing assumptions); the setting l.4471–4480.
*Why true:* `shiftStart = -ε_k⁻¹ < -S ≤ a`; the remaining fields are those of
`exists_setting_restrict` (fully defined by `CompactnessBounds`, intrinsic slab pairs,
`H_n`-concentration restricts, `ConvergesWithinOnCompacts` passes to the tail and to `(a, 0)`;
`(a, 0)` is left-open with no greatest element).
*Size:* 50–80 (port of `exists_setting_restrict`). -/
def LimitRowSlabLimitOnSettingStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C → ∀ a : ℝ, -S ≤ a → ∀ M : ℕ,
      (∀ k, (Z (φ (k + M))).shiftStart < a) ∧
      Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E))

variable (E) in
/-- **Child (W2): `r̃_Rm` along a subsequence on a window limit** (`Lem_tdrrm`(a); sibling of
`thm1528RadiusSelection`). For limit rows of window length `> S` and an `𝔽`-limit `(φ, R, C)`
over `(-S, 0]` there are a subsequence `ψ`, a correspondence `C'` making `(φ ∘ ψ, R, C')` an
`𝔽`-limit over `(-S, 0]` (the reindexed `C`), and `r̃ : 𝒳 → [0, ∞]` which is a curvature scale
in the sense of `IsThm1528RadiusOn` on every window `(a, 0)`, `-S < a`, with its `Setting`.
*Source:* Lemma 15.16(a), l.4741–4748, and its proof (Claims 15.17–15.18), in the setting
l.4471–4480 with `T_∞ = S`.
*Why true:* the proof of `thm1528RadiusSelection` (`Thm1528SublevelCoverProof.lean:273`) reads
one window at a time: `r_Rm(xᵢ) → 0` along the whole sequence at singular points (Claim
15.17(a)); at regular points any two sequences converging within a window have the same
`liminf` / `limsup` of radii (Claim 15.17(b), in that window's smooth convergence); a diagonal
subsequence over a countable dense set and the `1`-Lipschitz bound of `r_Rm` give the limit
everywhere. Here all windows lie in `(-S, 0)` and every row covers `[-S, 0]`, so no tail is
discarded.
*Size:* 200–250 (port of the selection over `limitRowWindowOn`). -/
def LimitRowSlabLimitOnRadiusSelectionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ C' : MetricFlow.Correspondence.{0, 0}
          (fun o => (limitRowFamilyOn Z (φ ∘ ψ) R o).flow) (Ioc (-S) 0),
        IsLimitRowSlabLimitOn Z (φ ∘ ψ) (Ioc (-S) 0) R C' ∧
        ∃ rad : R.flow.SpaceTime → ℝ≥0∞, ∀ (a : ℝ) (M : ℕ), -S < a →
          Setting (limitRowWindowOn Z (φ ∘ ψ) R M a)
            (limitRowWindowCorrespondenceOn Z (φ ∘ ψ) R C' M a) (∅ ∩ Ioo a 0)
            (bamlerHn (Module.finrank ℝ E)) →
          IsThm1528RadiusOn Z (φ ∘ ψ) R C' M a rad

variable (E) in
/-- **Child (W3): Theorem 15.28(a) at `Δ = 4` on a window of a limit over `(-S, 0]`** (sibling
of `thm1528Cover_four_euclidean`, with constants chosen per limit). Under Assumption 15.6 at
`Δ = 4`, for a window `(a, 0)` with `-S < a < -T`, its `Setting`, a curvature scale `r̃`
on it, the pole `x₀` and `ε > 0`: there are `r̄, C` such that for `r ∈ (0, r̄]` at most
`C r^{-(n-2)-ε}` points of `𝒮* = {r̃ = 0}` (at window times) have `P*(x'_i; r)` covering
`𝒮* ∩ P*(x₀; A, T, 0)`.
In TeX: $\#\{x'_i\} \le C r^{-n-2+\Delta-\varepsilon}$, $\Delta = 4$,
$\mathcal S^* \cap P^*(x_\infty; A, -T) \subset \bigcup_i P^*(x'_i; r)$.
*Source:* Theorem 15.28(a), l.4991–4995, and its proof through Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4935), in the setting l.4471–4480 with `T_∞ = S`; for
`I_∞ = (-S, 0]` the printed range `-T - r² ∈ I_∞` is the bounded range `r ≤ r̄`.
*Why true:* the proof of `thm1528Cover_of_pole_le` (`n ≥ 2`, `4 ≤ n + 2`, with
`limitRowWindowRadiusTransfer`) and of `thm1528Cover_dimOne` (`n = 1`) reads only the window
`(a, 0)`: its `Setting`, `r̃` on it, and Assumption 15.6 on the rows at times in
`[Tᵢ + a, Tᵢ]`, which every row contains (`ε_k⁻¹ > S > -a`). The cover of `{r̃ ≤ r}` (Prop
15.26) is recentred on `𝒮*` at the cost of a factor `3` in `r`; `r̄² < a + S` keeps the bases
`t_{x'_i} - r²` in `(-S, 0]`.
*Size:* 200–250 for the port of `thm1528Cover_of_pole_le`'s window glue, over the proved
Proposition 15.26 machinery (split again if it passes 250). -/
def LimitRowSlabLimitOnCoverStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{0} n 4 →
  ∀ {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ), (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C → ∀ (a : ℝ) (M : ℕ), -S < a →
    Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528RadiusOn Z φ R C M a rad →
    ∀ (A Tm : ℝ≥0), a < -(Tm : ℝ) →
    ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
    ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times, ∀ ε : ℝ, 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
      ∃ c : Finset R.flow.SpaceTime,
        (c : Set R.flow.SpaceTime) ⊆ thm1528Star rad a ∧
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-((n : ℝ) - 2) - ε) ∧
        ∀ z ∈ thm1528Star rad a ∩ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ R.times,
            z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

variable (E) in
/-- **Child (W4): `r̃_Rm = 0` on `𝒮` on a window of a limit over `(-S, 0]`** (`Lem_tdrrm`(b);
sibling of `thm1528RadiusSingular_of_chartRealization`).
*Source:* Lemma 15.16(b), l.4741–4748; Claim 15.17(a), l.4782.
*Why true:* the proof of `thm1528RadiusSingular_of_chartRealization` on the window `(a, 0)`:
take row points `xᵢ → z` within the window correspondence
(`exists_pointConvergesWithin_of_full_times`); if `r̃(z) > 0` the radii have positive `liminf`,
the chart realization (`LimitRowWindowChartRealizationStatement`, read on the window) gives the
bounds of Definition 9.20, so the window point of `z` is in `ℛ*`, hence in `ℛ` of the window,
hence `z ∈ ℛ` (`isRegularPoint_restrict_iff`; `(a, 0)` is open in `(-S, 0]`), a contradiction.
*Size:* 150–250 (with the window chart realization over `limitRowWindowOn`). -/
def LimitRowSlabLimitOnRadiusSingularStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C → ∀ (a : ℝ) (M : ℕ), -S < a →
    Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528RadiusOn Z φ R C M a rad →
    ∀ z ∈ R.flow.singularPart, (z.time : ℝ) ∈ Ioo a 0 → rad z = 0

/-! ## (W1) proved -/

/-- A limit row starts at `-ε⁻¹`: `shiftStart = -tolerance⁻¹`. -/
theorem LimitRow.shiftStart_eq_neg_inv {Y : ℝ} (X : LimitRow.{0} E Y) :
    X.shiftStart = -X.tolerance⁻¹ := by
  simp only [LimitRow.shiftStart, splittingStart]
  ring

/-- **(W1) proved: the `Setting` adapter on a window limit.** Every row starts at
`-ε_k⁻¹ < -S ≤ a`; the remaining fields are those of `exists_setting_restrict`. -/
theorem limitRowSlabLimitOnSetting : LimitRowSlabLimitOnSettingStatement E := by
  intro _ Y Z S hS φ R C hZ a ha M
  obtain ⟨-, -, -, hRb, -, -, -, hconv⟩ := hZ
  have hlt (k : ℕ) : (Z (φ (k + M))).shiftStart < a := by
    have h := hS (φ (k + M))
    rw [LimitRow.shiftStart_eq_neg_inv]
    linarith
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  have hfull (o : Option ℕ) : (limitRowTailOn Z φ R M o).IsFullyDefinedOn
      ((o.map (fun k => k + M)).elim (Ioc (-S) 0) (fun k => Icc (Z (φ k)).shiftStart 0)) := by
    cases o with
    | none => exact (hRb (Ioc (-S) 0) subset_rfl).fully
    | some k => exact (Z (φ (k + M))).slabPair_isFullyDefinedOn
  have hconc (o : Option ℕ) :
      (limitRowTailOn Z φ R M o).flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := by
    cases o with
    | none => exact (hRb (Ioc (-S) 0) subset_rfl).concentrated
    | some k =>
      exact ((Z (φ (k + M))).slabPair_compactnessBounds (b := fun _ => 1) subset_rfl
        zero_le_one (fun _ _ => le_rfl)).concentrated
  refine ⟨hlt, ?_⟩
  refine {
    ordConnected := ?_
    fullyDefined := fun o t ht => ⟨ht, hfull o ht.1⟩
    almostAlwaysIntrinsic := fun k =>
      ((Z (φ (k + M))).slabPair_isIntrinsic.isAlmostAlwaysIntrinsic).restrict
        inter_subset_right
    hConcentrated := fun o =>
      MetricFlow.IsHConcentrated.restrict _ (hconc o) inter_subset_right
    leftOpen := ?_
    ambient := rfl
    converges := (hconv.comp_strictMono hκ).restrict (Ioo a 0)
    terminal := ?_ }
  · intro o
    cases o with
    | none => exact ordConnected_Ioc.inter ordConnected_Ioo
    | some k => exact ordConnected_Icc.inter ordConnected_Ioo
  · intro o t ht
    have h1 : a < t := ht.2.1
    have h2 : t < 0 := ht.2.2
    refine ⟨(a + t) / 2, ⟨?_, by linarith, by linarith⟩, by linarith⟩
    cases o with
    | none => exact show (a + t) / 2 ∈ Ioc (-S) 0 from ⟨by linarith, by linarith⟩
    | some k =>
      exact show (Z (φ (k + M))).shiftStart ≤ (a + t) / 2 ∧ (a + t) / 2 ≤ 0 from
        ⟨by linarith [hlt k], by linarith⟩
  · intro tm htm
    exfalso
    have h1 : a < tm := htm.1.2.1
    have h2 : tm < 0 := htm.1.2.2
    have hmem : tm / 2 ∈ Ioc (-S) 0 ∩ Ioo a 0 :=
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h3 : tm / 2 ≤ tm := htm.2 hmem
    linarith

/-! ## The glue -/

/-- **(W) over (W1)–(W4).** Select `r̃` along a subsequence (W2); take the window
`a = (-S - T) / 2 ∈ (-S, -T)` with its `Setting` (W1, tail `M = 0`); Theorem 15.28(a) on it
(W3) covers `𝒮* ∩ P*(x₀; A, T, 0)` with centres at window times, hence negative; a singular
point of the region at a negative time has time in `[-T, 0) ⊆ (a, 0)`, so it lies in
`𝒮* = {r̃ = 0}` (W4). -/
theorem limitRowSlabLimitOnStarCover_of_children
    (hset : ∀ n : ℕ, LimitRowSlabLimitOnSettingStatement (EuclideanSpace ℝ (Fin n)))
    (hsel : ∀ n : ℕ, LimitRowSlabLimitOnRadiusSelectionStatement (EuclideanSpace ℝ (Fin n)))
    (hcov : ∀ n : ℕ, LimitRowSlabLimitOnCoverStatement (EuclideanSpace ℝ (Fin n)) n)
    (hsing : ∀ n : ℕ, LimitRowSlabLimitOnRadiusSingularStatement (EuclideanSpace ℝ (Fin n))) :
    LimitRowSlabLimitOnStarCoverStatement := by
  intro n _ hcsr Y Z S hS φ R C hZ x₀ hx₀ A Tm hbase ε hε
  obtain ⟨ψ, -, C', hZ', rad, hrad⟩ := hsel n Z S hS φ R C hZ
  have hTS : -S < -(Tm : ℝ) := by
    have h : (x₀.time : ℝ) - Tm ∈ Ioc (-S) 0 := R.subset hbase
    rw [hx₀] at h
    linarith [h.1]
  set a : ℝ := (-S - Tm) / 2 with ha
  have hSa : -S < a := by rw [ha]; linarith
  have haT : a < -(Tm : ℝ) := by rw [ha]; linarith
  obtain ⟨-, hSet⟩ := hset n Z S hS (φ ∘ ψ) R C' hZ' a hSa.le 0
  have hrad0 := hrad a 0 hSa hSet
  obtain ⟨rbar, Cst, hrbar, hc⟩ := hcov n finrank_euclideanSpace_fin hcsr Z S hS (φ ∘ ψ) R C'
    hZ' a 0 hSa hSet rad hrad0 A Tm haT x₀ hx₀ hbase ε hε
  refine ⟨rbar, Cst, hrbar, fun r hr0 hr1 => ?_⟩
  obtain ⟨c, hcS, hcard, hcov'⟩ := hc r ⟨hr0, hr1⟩
  refine ⟨c, fun q hq => (hcS (Finset.mem_coe.2 hq)).1.2, hcard, ?_⟩
  intro z hz hzS hzneg
  have hzlo : (x₀.time : ℝ) - Tm ≤ z.time := by
    obtain ⟨hy, -⟩ := hz
    exact hy
  have hzt : (z.time : ℝ) ∈ Ioo a 0 := ⟨by rw [hx₀] at hzlo; linarith, hzneg⟩
  have h0 : rad z = 0 :=
    hsing n Z S hS (φ ∘ ψ) R C' hZ' a 0 hSa hSet rad hrad0 z hzS hzt
  exact hcov' z ⟨⟨hzt, h0⟩, hz⟩

/-- **(W) over (W2)–(W4)**, (W1) being proved (`limitRowSlabLimitOnSetting`). -/
theorem limitRowSlabLimitOnStarCover_of_selection_cover_singular
    (hsel : ∀ n : ℕ, LimitRowSlabLimitOnRadiusSelectionStatement (EuclideanSpace ℝ (Fin n)))
    (hcov : ∀ n : ℕ, LimitRowSlabLimitOnCoverStatement (EuclideanSpace ℝ (Fin n)) n)
    (hsing : ∀ n : ℕ, LimitRowSlabLimitOnRadiusSingularStatement (EuclideanSpace ℝ (Fin n))) :
    LimitRowSlabLimitOnStarCoverStatement :=
  limitRowSlabLimitOnStarCover_of_children (fun _ => limitRowSlabLimitOnSetting) hsel hcov hsing

end RicciFlow.Bamler.Structure
