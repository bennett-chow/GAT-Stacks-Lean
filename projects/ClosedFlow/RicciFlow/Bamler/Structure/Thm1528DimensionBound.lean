/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550Full
import RicciFlow.Bamler.Structure.LimitSingularSliceNull
import RicciFlow.Bamler.Structure.LimitRowRegularStar
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-! # Theorem 15.28: the size of the singular set (`Thm_SS_dimension_bound_limit`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28
(`Thm_SS_dimension_bound_limit`, TeX lines 4988–5006, proof lines 5017–5200), ledger `Thm15.28`,
at general `n` with `Δ` a parameter.

## Setting and readings

* The setting of `Thm1560Statement` (`Thm1560Static.lean`): rows `LimitRow E Y` at scale `1`
  (so `τ₀ = 1`), tolerances `εᵢ → 0`, an `𝔽`-limit `(φ, R, C)` over `I_∞ = (-∞, 0]`
  (`IsLimitRowSlabLimit`), Assumption 15.6 at `Δ` (`CanonicalSplittingRegularity n Δ`,
  `n = dim E`), and a window `Ioo a 0`, tail `M`, with its `Setting`.
* **The curvature scale `r̃_Rm`** (`Lem_tdrrm`(a)). "A subsequence that allows the definition of
  `r̃_Rm`" is read as the hypothesis `IsThm1528Radius Z φ R C M a rad`: along the window sequence
  itself, `r_Rm(xᵢ) → rad(x)` whenever `xᵢ → x` within the window correspondence, for every
  limit point `x` at a window time. Since `φ` is arbitrary, passing to a subsequence is another
  instance of the same statement.
* `𝒮* = {r̃_Rm = 0}` at window times (`thm1528Star`), as in the proof of (a) ("since
  `𝒮* = {r̃_Rm = 0}`"); `𝒮 = R.flow.singularPart`; `P*(x_∞; A, -T)` is
  `parabolicNeighborhood x₀ A T 0` at the pole `x₀` (time `0`). Times `t ≤ a` are reached by
  other windows: every `t < 0` lies in some window.
* "Measure zero (in the sense of Bamler II)" is the pinned `IsMeasureZeroSubset`
  (journal Definition 3.19), the predicate of Lane C's box #8.
* (c) `d_{g_t}` is `sliceEDist` of the Ricci flow spacetime `regularPartSpacetime` (journal
  Definition 9.2), compared with the slice distance `d_t`.
* (d) "uniformly bounded `u ∈ C⁰(ℛ_{[t',0)}) ∩ C^∞(ℛ_{(t',0)})` with `□u = 0`"
  (`Thm1528RegularHeatSolution`): bounded and continuous on `ℛ_{[t',0)}`, jointly smooth in every
  regular chart at interior chart times in `(t', 0)`, with `∂_s u = Δ_{g_s} u` there. "The heat
  flow with initial condition `u χ_{ℛ_{t'}}`" is `x ↦ ∫ u χ_{ℛ_{t'}} dν_{x;t'}`.

## Refutation findings and REVISE notes

1. (Agreed with the coordinator.) The header "If `Δ ≥ 4`" (l.4990) contradicts the case splits
   of (b) and (d); it is dropped. Guards per clause: (a) none; (b) every time `3 ≤ Δ`,
   almost every time `1 ≤ Δ`; (c) `4 ≤ Δ`; (d) `3 ≤ Δ`.
2. **(a) is false as printed for large `r` when `T_∞ = ∞`.** The printed range is every `r > 0`
   with `-T - r² ∈ I_∞`; for `I_∞ = (-∞, 0]` this is every `r > 0`. If `n + 2 - Δ + ε > 0`, then
   `C r^{-n-2+Δ-ε} < 1` for `r` large, forcing `N = 0`, so `𝒮* ∩ P*(x_∞; A, -T) = ∅`.
   Counterexample: the static cone `ℝ⁴/ℤ₂ × (-∞, 0]` (the blow-down limit of Eguchi–Hanson,
   `n = 4`, `Δ = 4` by `Prop_reg_codim_4`), with `x_∞` the vertex at time `0`: the singular
   worldline lies in `P*(x_∞; A, -T)`. Frozen with `r ∈ (0, r̄]`, `r̄ = r̄(Y, A, T, ε) > 0`, the
   range of Proposition 15.26 (`Prop_cover_sublevel_tdrrm`), which the proof cites. (For
   `T_∞ < ∞` the printed range is bounded and the printed form is equivalent.)
3. Quantifiers: `r̄` and `C` are chosen after `Y, A, T, ε` and before the rows (they are
   `C(Y₀, τ₀, A, T, ε)`, `τ₀ = 1`); they do not depend on `r`, the sequence, or the window.
   Exponent `-n - 2 + Δ - ε`: the Minkowski dimension of `𝒮*` is `≤ n + 2 - Δ` in the parabolic
   dimension `n + 2`; the sign is right.
4. Centres. Proposition 15.26 gives centres in `{r̃ ≤ r}`. Recentring them on `𝒮*` costs a
   factor `3` in `r` (proved here, `thm1528Cover_of_children`), and `𝒮* ⊆ 𝒮` at window times is
   the direction `ℛ ⊆ {r̃ > 0}` of `Cor_RRstar_RR` (proved here from the radius-transfer child,
   `thm1528Star_subset_singularPart`). So the printed centre condition `x'_i ∈ 𝒮` holds; the
   frozen form also records `x'_i ∈ 𝒮*`. The cover is of `𝒮*`, as printed.
5. (b) "all `t ∈ I_∞ ∖ {0}`": `t = 0` is excluded since `r̃` lives on `𝒳_{<0}`; Definition 3.19
   is vacuous at the final time anyway. The a.e. form is guarded by `1 ≤ Δ` (true for every
   `Δ ≥ 1`; for `Δ = 0` the integrated bound `C r^{Δ-ε}` does not tend to `0`).
6. (c) "for all `t ∈ I_∞`": at `t = 0` the slice is a point, so the claim is trivial there.

## Children and glue

* `Thm1528SublevelCoverStatement` (Proposition 15.26 on the window, child);
* `LimitRowWindowRadiusTransferStatement` (existing child, `LimitRowRegularStar.lean`);
* `Thm1528NullEveryOfCoverStatement`, `Thm1528NullAEOfCoverStatement` ((b) from (a), with the
  pole mass `Lem_nu_Pstar_bound`; Lane C);
* `Thm1528LengthMetricOfNullStatement`, `Thm1528HeatFlowOfNullStatement` ((c), (d) from (b)).

Proved: `thm1528Star_subset_singularPart`, `thm1528Cover_of_children`, `thm1528_of_children`,
and Lane C's adapter `thm1528Cover_singularSliceCoverAt` (over the child
`Thm1528RadiusSingularStatement`, `Lem_tdrrm`(b)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The curvature scale in the limit and `𝒮*` -/

/-- `𝒮* = {r̃_Rm = 0}` at the window times `Ioo a 0`. -/
def thm1528Star {I : Set ℝ} {F : MetricFlow.{u} I} (rad : F.SpaceTime → ℝ≥0∞) (a : ℝ) :
    Set F.SpaceTime :=
  {z | (z.time : ℝ) ∈ Ioo a 0 ∧ rad z = 0}

/-- The sublevel set `{r̃_Rm ≤ r}` at the window times `Ioo a 0`. -/
def thm1528Sublevel {I : Set ℝ} {F : MetricFlow.{u} I} (rad : F.SpaceTime → ℝ≥0∞) (a : ℝ)
    (r : ℝ≥0) : Set F.SpaceTime :=
  {z | (z.time : ℝ) ∈ Ioo a 0 ∧ rad z ≤ (r : ℝ≥0∞)}

/-- **`r̃_Rm` (`Lem_tdrrm`(a)) on the window.** For every limit point `z` at a window time and
every sequence of row points converging to it within the window correspondence, the curvature
scales of the rows (at the untranslated times `Tᵢ + tᵢ`) converge to `rad z`. -/
def IsThm1528Radius [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) (rad : R.flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ (z : R.flow.SpaceTime) (hsw : (z.time : ℝ) ∈ Ioo a 0)
    (W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime),
    W none = limitRowWindowPoint Z φ R M a z.time.2 hsw z.point →
    (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
    Tendsto (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPoint Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) atTop (𝓝 (rad z))

/-- **(d), the hypothesis on `u`**: `u` is uniformly bounded and continuous on `ℛ_{[t',0)}`,
and in every regular chart, at interior chart times `s ∈ (t', 0)`, jointly smooth with
`∂_s u = Δ_{g_s} u` (`□u = 0`; in a regular chart `∂_𝔱` is the time direction). -/
def Thm1528RegularHeatSolution {I : Set ℝ} (F : MetricFlow.{u} I) (t' : ℝ)
    (u : F.SpaceTime → ℝ) : Prop :=
  (∃ B : ℝ, ∀ x ∈ F.regularPart, t' ≤ (x.time : ℝ) → (x.time : ℝ) < 0 → |u x| ≤ B) ∧
  ContinuousOn u {x | x ∈ F.regularPart ∧ t' ≤ (x.time : ℝ) ∧ (x.time : ℝ) < 0} ∧
  ∀ c : F.RegularChart,
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × c.Carrier => c.chartValue u q.1 q.2)
      {q | q.1 ∈ interior c.times ∧ t' < q.1 ∧ q.1 < 0} ∧
    ∀ s ∈ interior c.times, t' < s → s < 0 → ∀ p : c.Carrier,
      HasDerivAt (fun σ => c.chartValue u σ p)
        (sliceLaplacian c.metric s (c.chartValue u s) p) s

/-! ## The frozen statements -/

variable (E) in
/-- **Theorem 15.28(a)** (l.4991–4995), for every `Δ`. For `A`, `T` (`Tm`) and `ε > 0` there
are `r̄, C > 0` (before the rows) such that for every window with `a < -T`, every `r̃_Rm` and every
`r ∈ (0, r̄]` there are at most `C r^{-n-2+Δ-ε}` points `x'_i ∈ 𝒮 ∩ P*(x_∞; A, -T)` (also in
`𝒮*`) whose `P*(x'_i; r)` cover `𝒮* ∩ P*(x_∞; A, -T)`. Centres in `𝒮`, cover of
`𝒮* = {r̃_Rm = 0}`, as printed; `r ≤ r̄` per REVISE note 2. -/
def Thm1528CoverStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (A Tm : ℝ≥0) (ε : ℝ), 0 < ε → ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      a < -(Tm : ℝ) →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times,
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
        ∃ c : Finset R.flow.SpaceTime,
          (c : Set R.flow.SpaceTime) ⊆ R.flow.singularPart ∩ thm1528Star rad a ∩
            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ thm1528Star rad a ∩ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

variable (E) in
/-- **Theorem 15.28(b), every time, `Δ ≥ 3`** (l.4996): for every `r̃_Rm` on a window, every
slice `𝒮*_t`, `t ∈ (a, 0)`, has measure zero (Definition 3.19). -/
def Thm1528NullSliceEveryStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      ∀ t : R.times, (t : ℝ) ∈ Ioo a 0 →
        R.flow.IsMeasureZeroSubset t {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ thm1528Star rad a}

variable (E) in
/-- **Theorem 15.28(b), almost every time** (l.4996, printed for `Δ = 1, 2`; guarded by
`1 ≤ Δ`, REVISE note 5): `𝒮*_t` has measure zero for almost every window time. -/
def Thm1528NullSliceAEStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 1 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
        ∀ t : R.times, (t : ℝ) ∈ Ioo a 0 → (t : ℝ) ∈ G →
          R.flow.IsMeasureZeroSubset t {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ thm1528Star rad a}

variable (E) in
/-- **Theorem 15.28(b)**: both null-slice statements. -/
def Thm1528NullSliceStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ ∧ Thm1528NullSliceAEStatement.{u} E n Δ

variable (E) in
/-- **Theorem 15.28(c), `Δ ≥ 4`** (l.4997): for every time `t`, the length metric `d_{g_t}` of
`(ℛ_t, g_t)` (`sliceEDist` of `regularPartSpacetime`) equals the slice distance `d_t` on
`ℛ_t`. -/
def Thm1528LengthMetricStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times) (p q : R.flow.Slice t)
        (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
        (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
        (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩ =
          edist p q

variable (E) in
/-- **Theorem 15.28(d), `Δ ≥ 3`** (l.4998–5000): a uniformly bounded `u` that is continuous on
`ℛ_{[t',0)}` and a smooth solution of `□u = 0` on `ℛ_{(t',0)}` is, on `ℛ_{(t',0)}`, the heat flow
`x ↦ ∫ u χ_{ℛ_{t'}} dν_{x;t'}` of the metric flow. -/
def Thm1528HeatFlowStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
      ∀ x ∈ R.flow.regularPart, ∀ h : t' ≤ x.time, (t' : ℝ) < x.time → (x.time : ℝ) < 0 →
        u x = ∫ y, Set.indicator
            {y : R.flow.Slice t' | (⟨t', y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}
            (fun y => u ⟨t', y⟩) y ∂(R.flow.kernel t' x.time h x.point)

variable (E) in
/-- **Bamler III, Theorem 15.28 (`Thm_SS_dimension_bound_limit`, TeX l.4988), with the header
`Δ ≥ 4` dropped**: (a), (b), (c), (d) with their own guards. See the module docstring. -/
def Thm1528Statement (n Δ : ℕ) : Prop :=
  Thm1528CoverStatement.{u} E n Δ ∧ Thm1528NullSliceStatement.{u} E n Δ ∧
    Thm1528LengthMetricStatement.{u} E n Δ ∧ Thm1528HeatFlowStatement.{u} E n Δ

/-! ## Children -/

variable (E) in
/-- **Child: Proposition 15.26 (`Prop_cover_sublevel_tdrrm`, l.4931–4935) on the window.** As
`Thm1528CoverStatement`, but with centres in, and cover of, `{r̃_Rm ≤ r} ∩ P*(x_∞; A, -T)`.
*Why true:* it is the printed proposition for the window sequence (the margin `-T - ε² ∈ I_∞`
is automatic for `I_∞ = (-∞, 0]`, and `-T > a` keeps `P*` in the window). Its proof: points off
`S̃^{ε, n+2-Δ}_{σ,ε}` (Prop 15.24) have, by Assumption 15.6, Prop 15.12 and `Lem_tdrrm`,
`r̃ ≥ c σ`; take `σ = c⁻¹ r` and Bamler I's basic covering. The repository proves this in the
original-sequence setting (`exists_continuous_eventual_originalRadius_sublevel_cover`, skeleton
edge `Prop15_26_2`, uniform constants, `k = n + 2 - Δ ≥ 0`); for `Δ ≥ n + 3` Assumption 15.6
fails (strongly `k`-split is trivial for `k ≤ 0`, `isStronglySplit_of_nonpos`, which would force
`r_Rm = ∞` on shrinking spheres), so the statement is vacuous there. -/
def Thm1528SublevelCoverStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (A Tm : ℝ≥0) (ε : ℝ), 0 < ε → ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      a < -(Tm : ℝ) →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times,
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
        ∃ c : Finset R.flow.SpaceTime,
          (c : Set R.flow.SpaceTime) ⊆ thm1528Sublevel rad a r ∩
            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ thm1528Sublevel rad a r ∩ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

variable (E) in
/-- **Child: `r̃_Rm = 0` on `𝒮` (`Lem_tdrrm`(b); Claim 15.17(a), l.4782).** *Why true:* if
`z ∈ 𝒮` at a window time and `xᵢ → z` (such sequences exist,
`exists_pointConvergesWithin_of_full_times`) had `liminf r_Rm(xᵢ) > 0`, then Claim 15.17(a)
(`LimitRowWindowChartRealizationStatement` and `isSmoothAt_of_eventually_chart_bounds`) would put
the window point in `ℛ* ⊆ ℛ`, and regularity in the window is regularity in `R`
(`isRegularPoint_restrict_iff`); so the limit `rad z` of `r_Rm(xᵢ)` is `0`. -/
def Thm1528RadiusSingularStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      ∀ z ∈ R.flow.singularPart, (z.time : ℝ) ∈ Ioo a 0 → rad z = 0

variable (E) in
/-- **Child ((b), every time, from (a); Lane C).** *Why true* (l.5017): for `t ∈ (a, 0)` pick
`-T ∈ (a, t)`; `𝒮*_t ⊆ ⋃_A P*(x_∞; A, -T)` (finite `W₁` distances); by (a) with
`ε < Δ - 2` and `Lem_nu_Pstar_bound` (`ν_{x_∞;t}(P*(x'; r) ∩ 𝒳_t) ≤ C rⁿ`),
`ν_{x_∞;t}(𝒮*_t ∩ P*) ≤ C r^{-n-2+Δ-ε} rⁿ → 0`; a null set of a conjugate heat flow is a
measure-zero subset (`measure_eq_zero_iff_isMeasureZeroSubset`). The engine is
`radius_zero_local_nullity_of_sublevel_covers` with radius `r̃`. -/
def Thm1528NullEveryOfCoverStatement (n Δ : ℕ) : Prop :=
  Thm1528CoverStatement.{u} E n Δ → Thm1528NullSliceEveryStatement.{u} E n Δ

variable (E) in
/-- **Child ((b), almost every time, from (a)).** *Why true* (Lem 15.27(a), first bound): each
`P*(x'; r)` has space-time `ν`-mass `≤ C r^{n+2}`, so `∫ ν_t(𝒮*_t ∩ P*) dt ≤ C r^{Δ-ε} → 0`
for `ε < Δ`, hence `ν_t(𝒮*_t) = 0` for a.e. `t` (the first branch of
`radius_zero_local_nullity_of_sublevel_covers`). -/
def Thm1528NullAEOfCoverStatement (n Δ : ℕ) : Prop :=
  Thm1528CoverStatement.{u} E n Δ → Thm1528NullSliceAEStatement.{u} E n Δ

variable (E) in
/-- **Child ((c) from (b)).** Source: proof of (c), l.5019–5086, after Chen–Wang. *Why true:*
`d_t ≤ d_{g_t}` is clear; by (b) it suffices to show that every `d_{g_t}`-`1`-Lipschitz `u` on
`ℛ*_t` is `d_t`-`1`-Lipschitz. Cut off with `η_r` (Lem 15.27(b)):
`∫ (|∇u_r| - 1)₊ ≤ C r^{-1} |{0 < r̃ ≤ 2r} ∩ P*| ≤ C r^{Δ-3-ε} ≤ C r^{.5}` for `Δ ≥ 4`; the
heat flows of `u_r` on the rows satisfy `|∇u*| - 1 ≤ C r^{.5}` along geodesics at a.e. later
time (`□|∇u*| ≤ 0`, Bamler I Gaussian bounds), so
`|∫ u_r dν_{x'} - ∫ u_r dν_{x''}| ≤ (1 + C r^{.5}) d_{t*}(x', x'')`; let `r → 0`, then use
future continuity. -/
def Thm1528LengthMetricOfNullStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ → Thm1528LengthMetricStatement.{u} E n Δ

variable (E) in
/-- **Child ((d) from (b)).** Source: proof of (d), l.5088–5200. *Why true:* subtract the
metric-flow heat flow of `u χ_{ℛ_{t'}}`, so `u|ℛ_{t'} = 0`; for `v = K(x*; ·)`, the
integration-by-parts Claim with the cutoffs `η_r` (boundary terms
`≤ C r^{-2} |{r̃ ≤ 2r} ∩ P*|_{space-time} ≤ C r^{Δ-2-ε} → 0` for `Δ ≥ 3`, Lem 15.27(a)) gives
`∫_{ℛ*_{t''}} u² v dg ≤ 0`; `v > 0` on `ℛ`, and `𝒮*_{t''}` is null by (b), so `u ≡ 0` on
`ℛ_{t''}`. -/
def Thm1528HeatFlowOfNullStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ → Thm1528HeatFlowStatement.{u} E n Δ

/-! ## Glue -/

/-- **`𝒮* ⊆ 𝒮` at window times** (`ℛ ⊆ {r̃ > 0}`, the direction of `Cor_RRstar_RR` proved from
`Thm_NN_in_limit`), over the radius-transfer child. -/
theorem thm1528Star_subset_singularPart [NeZero (Module.finrank ℝ E)]
    (htr : LimitRowWindowRadiusTransferStatement.{u} E) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : IsThm1528Radius Z φ R C M a rad) :
    thm1528Star rad a ⊆ R.flow.singularPart := by
  intro z hz
  obtain ⟨hsw, hz0⟩ := hz
  change z ∉ R.flow.regularPart
  intro hreg
  have ha : a < 0 := hsw.1.trans hsw.2
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (limitRowWindow_nontrivial ha hlt hS (some k)).nonempty) hS.hConcentrated
    (limitRowWindowPoint Z φ R M a z.time.2 hsw z.point)
  have hreg' : W none ∈ (limitRowWindow Z φ R M a none).flow.regularPart := by
    rw [hW]
    exact limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M a z.time.2 hsw z.point hreg
  have hpos := htr Y Z hlim φ R C hZ a M hS W hreg' hconv
  rw [(hrad z hsw W hW hconv).liminf_eq, hz0] at hpos
  exact lt_irrefl _ hpos

/-- **Theorem 15.28(a) over Proposition 15.26 and the radius transfer.** Apply Proposition 15.26
at `r / 3`; recentre each neighbourhood `P*(q; r/3)` meeting `𝒮* ∩ P*` at one of its points
`y`: `P*(q; r/3) ⊆ P*(y; r)` (`parabolicNeighborhood_subset_of_overlap_of_le`); the centres lie
in `𝒮*`, hence in `𝒮`. -/
theorem thm1528Cover_of_children {n Δ : ℕ} (hsub : Thm1528SublevelCoverStatement.{u} E n Δ)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E) : Thm1528CoverStatement.{u} E n Δ := by
  intro _ hn hΔ Y A Tm ε hε
  obtain ⟨rb, Cs, hrb, hCs, h⟩ := hsub hn hΔ Y A Tm ε hε
  refine ⟨3 * rb, Cs / (3 : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε), by positivity,
    div_nonneg hCs (by positivity), ?_⟩
  intro Z hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase r hr
  classical
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hle : ∀ w : R.flow.SpaceTime, (w.time : ℝ) ≤ 0 := fun w =>
    (Set.ext_iff.mp hZ.2.1 _).1 w.time.2
  have hr0 : 0 < (r : ℝ) := hr.1
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = (r : ℝ) / 3 := ⟨r / 3, by push_cast; ring⟩
  have hs0 : 0 < s := by rw [← NNReal.coe_pos, hs]; positivity
  obtain ⟨c, -, hcard, hcov⟩ := h Z hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase s
    ⟨by rw [hs]; positivity, by rw [hs]; linarith [hr.2]⟩
  have hstar := thm1528Star_subset_singularPart htr hlim hZ hlt hS hrad
  let P := R.flow.parabolicNeighborhood x₀ A Tm 0 hbase
  let T : R.flow.SpaceTime → Set R.flow.SpaceTime := fun q =>
    {y | y ∈ thm1528Star rad a ∩ P ∧ ∃ hb : (q.time : ℝ) - (s ^ 2 : ℝ≥0) ∈ R.times,
      y ∈ R.flow.parabolicNeighborhood q s (s ^ 2) (s ^ 2) hb}
  let f : R.flow.SpaceTime → R.flow.SpaceTime := fun q =>
    if hq : (T q).Nonempty then hq.some else q
  have hf : ∀ q, (T q).Nonempty → f q ∈ T q := fun q hq => by
    simp only [f, hq, ↓reduceDIte]
    exact hq.some_mem
  refine ⟨(c.filter fun q => (T q).Nonempty).image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨hst, hP⟩, -⟩ := hf q (Finset.mem_filter.mp hq).2
    exact ⟨⟨hstar hst, hst⟩, hP⟩
  · have h1 : (((c.filter fun q => (T q).Nonempty).image f).card : ℝ) ≤ c.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    refine h1.trans (hcard.trans (le_of_eq ?_))
    rw [hs, Real.div_rpow hr0.le (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · intro z hz
    obtain ⟨⟨hzt, hz0⟩, hzP⟩ := hz
    have hzs : z ∈ thm1528Sublevel rad a s ∩ P := ⟨⟨hzt, by rw [hz0]; exact bot_le⟩, hzP⟩
    obtain ⟨q, hqc, hb, hzq⟩ := hcov z hzs
    have hqT : (T q).Nonempty := ⟨z, ⟨⟨hzt, hz0⟩, hzP⟩, hb, hzq⟩
    obtain ⟨-, _hb', hfq⟩ := hf q hqT
    refine ⟨f q, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hqc, hqT⟩),
      hmem _ (by linarith [hle (f q), (r ^ 2 : ℝ≥0).coe_nonneg]), ?_⟩
    refine parabolicNeighborhood_subset_of_overlap_of_le R.flow q (f q) s s (s ^ 2) (s ^ 2)
      (s ^ 2) (s ^ 2) r (r ^ 2) (r ^ 2) ?_ ?_ ?_ hb
      (hmem _ (by linarith [hle (f q), (s ^ 2 : ℝ≥0).coe_nonneg])) _
      ⟨f q, hfq, mem_parabolicNeighborhood_self R.flow (f q) s (s ^ 2) (s ^ 2) hs0 _⟩ hzq
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]

/-- **Theorem 15.28 over its children.** (a) from Proposition 15.26 and the radius transfer;
(b) from (a) (Lane C); (c), (d) from (b). -/
theorem thm1528_of_children {n Δ : ℕ} (hsub : Thm1528SublevelCoverStatement.{u} E n Δ)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E)
    (hEvery : Thm1528NullEveryOfCoverStatement.{u} E n Δ)
    (hAE : Thm1528NullAEOfCoverStatement.{u} E n Δ)
    (hLen : Thm1528LengthMetricOfNullStatement.{u} E n Δ)
    (hHeat : Thm1528HeatFlowOfNullStatement.{u} E n Δ) : Thm1528Statement.{u} E n Δ := by
  have hcov : Thm1528CoverStatement.{u} E n Δ := thm1528Cover_of_children hsub htr
  have hnull : Thm1528NullSliceEveryStatement.{u} E n Δ := hEvery hcov
  exact ⟨hcov, ⟨hnull, hAE hcov⟩, hLen hnull, hHeat hnull⟩

/-! ## Lane C's adapter -/

/-- **(a) gives Lane C's `SingularSliceCoverAt` at every window time, `Δ ≥ 3`.** The pieces are
`U A = P*(x_∞; A, -T) ∩ 𝒳_{<0}`, `A ∈ ℕ`, with `-T = (a + t) / 2`; they cover the slice at `t`
since `W₁` distances of kernels are finite (`kernelProbability_wassersteinOnePrimal_ne_top`);
`η = (Δ - 2) / 2`; singular points of `U A` lie in `𝒮*` by `Lem_tdrrm`(b). -/
theorem thm1528Cover_singularSliceCoverAt {n Δ : ℕ} [NeZero (Module.finrank ℝ E)]
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsing : Thm1528RadiusSingularStatement.{u} E)
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) (h3 : 3 ≤ Δ)
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : IsThm1528Radius Z φ R C M a rad)
    (t : R.times) (ht : (t : ℝ) ∈ Ioo a 0) : SingularSliceCoverAt R.flow n Δ t := by
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast h3
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure
    (R.conjugate.probability ⟨0, hmem 0 le_rfl⟩ : Measure (R.flow.Slice ⟨0, hmem 0 le_rfl⟩))
  let x₀ : R.flow.SpaceTime := ⟨⟨0, hmem 0 le_rfl⟩, x0⟩
  have hx₀ : (x₀.time : ℝ) = 0 := rfl
  obtain ⟨Tm, hTm⟩ : ∃ Tm : ℝ≥0, (Tm : ℝ) = -((a + (t : ℝ)) / 2) :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by linarith [ht.1, ht.2])⟩
  have hbase : (x₀.time : ℝ) - Tm ∈ R.times := hmem _ (by rw [hx₀]; linarith [Tm.coe_nonneg])
  have haT : a < -(Tm : ℝ) := by rw [hTm]; linarith [ht.1]
  have hconc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  refine ⟨fun A : ℕ => R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase ∩
    {z | (z.time : ℝ) < 0}, ?_, ?_⟩
  · intro x _
    have hy : (⟨(x₀.time : ℝ) - Tm, hbase⟩ : R.times) ≤ t := by
      change (x₀.time : ℝ) - Tm ≤ (t : ℝ)
      rw [hx₀, hTm]
      linarith [ht.1]
    have hfin := kernelProbability_wassersteinOnePrimal_ne_top R.flow hconc
      ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time t (sub_le_self _ Tm.coe_nonneg) hy x₀.point x
    obtain ⟨A, hA⟩ := exists_nat_gt (wassersteinOnePrimal
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
        (sub_le_self _ Tm.coe_nonneg) x₀.point)
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ t hy x)).toReal
    have hlt' : wassersteinOnePrimal
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
          (sub_le_self _ Tm.coe_nonneg) x₀.point)
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ t hy x) < (A : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hA
    refine ⟨A, ⟨hy, ?_, ?_⟩, ht.2⟩
    · change (t : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
      rw [hx₀]
      simp only [NNReal.coe_zero, add_zero]
      exact ht.2.le
    · exact_mod_cast hlt'
  · intro A
    have hη : 0 < ((Δ : ℝ) - 2) / 2 := by linarith
    obtain ⟨rb, Cs, hrb, hCs, hc⟩ := hcov hn hΔ Y (A : ℝ≥0) Tm (((Δ : ℝ) - 2) / 2) hη
    refine ⟨-(Tm : ℝ) - 1, 1, rb, Cs, ((Δ : ℝ) - 2) / 2,
      hmem _ (by linarith [Tm.coe_nonneg]), one_pos, hrb, hCs, hη, by linarith, ?_, ?_⟩
    · intro z hz
      obtain ⟨⟨hzl, -, -⟩, -⟩ := hz
      have : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := hzl
      rw [hx₀] at this
      linarith
    · intro r hr
      obtain ⟨c, hcsub, hcard, hcov'⟩ :=
        hc Z hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase r hr
      refine ⟨c, ?_, hcard, ?_⟩
      · intro q hq
        obtain ⟨⟨hqS, hqstar⟩, hqP⟩ := hcsub hq
        obtain ⟨hqt, -⟩ := hqstar
        exact ⟨hqS, hqP, hqt.2⟩
      · intro z hz hzS
        obtain ⟨hzP, hzt0⟩ := hz
        have hzl : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := by
          obtain ⟨hzl, -, -⟩ := hzP
          exact hzl
        rw [hx₀] at hzl
        have hzt : (z.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, hzt0⟩
        exact hcov' z ⟨⟨hzt, hsing Y Z hlim φ R C hZ a M hlt hS rad hrad z hzS hzt⟩, hzP⟩

end RicciFlow.Bamler.Structure
