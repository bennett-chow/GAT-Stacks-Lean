/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnSelectionSplit
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnRadiusSingularProof
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # (Fam) the single-family extension on a window limit over `(-S, 0]`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4815 (the
countable set `Q`) and l.4834–4860 (the extension claim), in the setting l.4471–4480 with
`I_∞ = (-S, 0]`.

`thm1528WindowFamilyExtension` (`Thm1528WindowChildrenClosed.lean:25`) is stated for
`IsLimitRowSlabLimit` over `Iic 0` (windows `limitRowWindow`, far tails), not for a generic
`Setting`, so it cannot be instantiated on `limitRowWindowOn`. Its proof
(`selbrFamilyExtension_of_children`, `Thm1528WindowFamilyExtensionProof.lean:450`) has two
parts: the choice of `Q` with one window family per point, and the convergence of the radii
along one window family (`selbr_window_family_tendsto`, l.331). The first part is proved here
on the window; the second is the child (Fam-T).

## Proved here

* `limitRowSlabLimitOnFamilyExtension_of_tendsto` — (Fam) ⇐ (Fam-T): `Q` countable and dense
  in `ℛ(R)` (`secondCountableTopology_regularPart_of_ordConnected`, `(-S, 0]` order connected
  and nontrivial when `S > 0`; for `S ≤ 0` there is no point of negative time), and the window
  family on `((t(z) - S) / 2, 0)` of tail `0` (`limitRowSlabLimitOn_exists_window_family`);
* `limitRowSlabLimitOn_mem_smoothSet_of_liminf_pos` — the smoothness step of (Fam-T)
  (sibling of `selbrWindowSmooth_rowRadius`), from (Real).

## Children (open)

* (Fam-T) `LimitRowSlabLimitOnFamilyTendstoStatement` — the radii along one window family
  converge (port of `selbr_window_family_tendsto`), to be closed over
* (Fam-Sp) `LimitRowSlabLimitOnWindowSpatialModulusStatement` (l.4836–4846) and
* (Fam-Nb) `LimitRowSlabLimitOnWindowNeighbourhoodStatement` (l.4848–4859),

with the smoothness step given by the proved (Real) `limitRowWindowChartRealizationOn` (J323).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `Box216BridgeTransport` or `Box*Closure`
lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (Fam-T): the radii along one window family converge** (sibling of
`selbr_window_family_tendsto`, `Thm1528WindowFamilyExtensionProof.lean:331`). Let `Q` be dense
in the regular part `ℛ` of `R`, and let `κ` be a strict subsequence with hereditary window
values on `Q`. Then along every family converging within the window `(a, 0)`, `-S < a`, of
tail `0`, the row curvature scales converge along `κ`.
In TeX: $\tilde r_{\mathrm{Rm}}$ on a dense $Q \subset \mathcal R$ determines
$\lim_i r_{\mathrm{Rm}}(x_i)$ for every $x_i \to z$.
*Source:* l.4834–4860 (the radius modulus l.4836–4846, `SYNConvParabNbhd` l.4848–4859).
*Why true:* the proof of `selbr_window_family_tendsto` on `limitRowWindowOn` (W1
`limitRowSlabLimitOnSetting` gives the `Setting` of every window and tail, so no far tail is
needed). If the limit `X none` is in `ℛ*` of the window, (Fam-Sp) and the `1`-Lipschitz /
`|∂_t r_Rm²| ≤ C(n)` bound (`curvatureRadius_le_of_close`) give a neighbourhood on which radii
are within `ε`; a `q ∈ Q` in it (the window is open in `R`, and its regular points are those of
`R`, `limitRowWindowPointOn_mem_regularPart_of_window`) has convergent radii along its window
family, so `limsup ≤ liminf + ε` (`ennreal_tendsto_of_forall_close`). Otherwise the radii tend
to `0`: else along some `η` they stay `> e`, (Real) `limitRowWindowChartRealizationOn` with
`isSmoothAt_of_eventually_chart_bounds` puts the limit in `ℛ*` of the `κ ∘ η` window, hence in
`ℛ`; a nearby `q ∈ Q` has value `> e / 2` (modulus along `κ ∘ η`), and (Fam-Nb) along `κ` puts
the limit in `ℛ*`, a contradiction.
*Size:* 250–350 (port of `selbr_window_family_tendsto` ~140, `selbrWindowModulus_rowRadius`
~60, the window image/reindex helpers ~80); split first into (Fam-Sp), (Fam-Nb) and the glue. -/
def LimitRowSlabLimitOnFamilyTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ Q : Set R.flow.SpaceTime, R.flow.regularPart ⊆ closure Q →
    ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : ℝ≥0∞, Hered (LimitRowWindowConvOn Z φ S R C) κ q v) →
    ∀ a : ℝ, -S < a →
    ∀ X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime,
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
      ∃ v : ℝ≥0∞, Tendsto (fun j => curvatureRadius (Z ((φ ∘ κ) (j + 0))).S
        (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a j (X (some j)))
        ((Z ((φ ∘ κ) (j + 0))).T + (X (some j)).time)) atTop (𝓝 v)

variable (E) in
/-- **Child (Fam-Sp): the spatial modulus at a point of `ℛ*` on a window** (sibling of
`Thm1528WindowSpatialModulusStatement`; intended child of (Fam-T)). Along a strict `κ`, on the
window `(a, 0)`, `-S < a < 0`, of tail `0`, let a window family `X` converge to a point of `ℛ*`.
For every `δ > 0` there is a neighbourhood `U` of the limit such that along every window family
`X'` converging to a point of `U`, eventually the row distance of `X_k` and `X'_k` in
`g_{Tᵢ + t(X_k)}` is `< δ`.
*Source:* l.4836–4846.
*Why true:* the proof of `thm1528WindowSpatialModulus` on `limitRowWindowOn`: the uniform chart
clause of Lemma 9.23 (`lemma923_chart_uniform_bounded`) at `X none ∈ ℛ*`, eventually
`2`-Lipschitz convergence charts, worldlines in `H_n`-concentrated window limits, and the
slices of the window rows being the row manifold with the distance of `g_{Tᵢ + s}`.
*Size:* port of `thm1528WindowSpatialModulus` (see its file for the length). -/
def LimitRowSlabLimitOnWindowSpatialModulusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (a : ℝ) (hSa : -S < a) (ha : a < 0)
      (hlt : ∀ k, (Z ((φ ∘ κ) (k + 0))).shiftStart < a)
      (hSet : Setting (limitRowWindowOn Z (φ ∘ κ) R 0 a)
        (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime),
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
      X none ∈ smoothSet (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a) (∅ ∩ Ioo a 0)
        hSet.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hSet)
        hSet.regularPartsCompatible' →
      ∀ δ : ℝ, 0 < δ → ∃ U ∈ 𝓝 (X none),
        ∀ X' : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime, X' none ∈ U →
        (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
            (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
            (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0) →
        ∀ᶠ k in atTop, riemannianEDistOf ((Z ((φ ∘ κ) (k + 0))).S.base.metric
            ((Z ((φ ∘ κ) (k + 0))).T + (X (some k)).time))
          (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a k (X (some k)))
          (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a k (X' (some k))) < ENNReal.ofReal δ

variable (E) in
/-- **Child (Fam-Nb): smooth convergence spreads from nearby points of large radius, on a
window** (sibling of `Thm1528WindowNeighbourhoodStatement`; intended child of (Fam-T)). Along a
strict `κ`, on the window `(a, 0)`, `-S < a < 0`, of tail `0`, let `x` be a regular point of the
window limit and `ε > 0`. There is a neighbourhood `U` of `x` such that, if a window family
converging to a point of `U` has row curvature scales eventually `> ε`, then `x ∈ ℛ*`.
*Source:* l.4848–4859, citing Bamler II `SYNConvParabNbhd` (journal Theorem 9.24).
*Why true:* the proof of `thm1528WindowNeighbourhood` on `limitRowWindowOn`: `P(X'_k; ε)` is
unscathed with `|Rm| ≤ ε⁻²`, Theorem 9.24 along `κ` gives smooth convergence on a parabolic
neighbourhood of the limit `q` of size `c ε`, which contains `x` once `U` is small (for
`t(q) < t(x)` via the worldline of `x`, `x ∈ ℛ`).
*Size:* port of `thm1528WindowNeighbourhood` (see its file for the length). -/
def LimitRowSlabLimitOnWindowNeighbourhoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (a : ℝ) (hSa : -S < a) (ha : a < 0)
      (hlt : ∀ k, (Z ((φ ∘ κ) (k + 0))).shiftStart < a)
      (hSet : Setting (limitRowWindowOn Z (φ ∘ κ) R 0 a)
        (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (x : (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.SpaceTime),
      x ∈ (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.regularPart →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ U ∈ 𝓝 x,
        ∀ X' : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime, X' none ∈ U →
        (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
            (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
            (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0) →
        (∀ᶠ k in atTop, ε < curvatureRadius (Z ((φ ∘ κ) (k + 0))).S
          (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a k (X' (some k)))
          ((Z ((φ ∘ κ) (k + 0))).T + (X' (some k)).time)) →
        x ∈ smoothSet (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
            (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a) (∅ ∩ Ioo a 0)
          hSet.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hSet)
          hSet.regularPartsCompatible'

/-! ## The smoothness step of (Fam-T), proved -/

/-- **A positive `liminf` of radii puts the limit in `ℛ*`, on a window** (`Cl_rrm_RRstar_conv`
(a), l.4777–4780; sibling of `selbrWindowSmooth_rowRadius`, the smoothness child of
`selbrFamilyExtension_of_children`): the proved (Real) `limitRowWindowChartRealizationOn` and
`isSmoothAt_of_eventually_chart_bounds`, as in `limitRowSlabLimitOnRadiusSingular`. -/
theorem limitRowSlabLimitOn_mem_smoothSet_of_liminf_pos [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {a : ℝ} (hSa : -S < a) (ha : a < 0)
    (hlt : ∀ k, (Z ((φ ∘ κ) (k + 0))).shiftStart < a)
    (hSet : Setting (limitRowWindowOn Z (φ ∘ κ) R 0 a)
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
        (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
        (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (hpos : 0 < liminf (fun j => curvatureRadius (Z ((φ ∘ κ) (j + 0))).S
        (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a j (X (some j)))
        ((Z ((φ ∘ κ) (j + 0))).T + (X (some j)).time)) atTop) :
    X none ∈ smoothSet (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
        (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a) (∅ ∩ Ioo a 0)
      hSet.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hSet)
      hSet.regularPartsCompatible' := by
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealizationOn Z S hS (φ ∘ κ) R _
    (isLimitRowSlabLimitOn_subseq hZ hκ) a 0 hSa hSet X hconv hpos
  exact isSmoothAt_of_eventually_chart_bounds (hI := hSet.ordConnected_times)
    (hIn := limitRowWindowOn_nontrivial hSa ha hlt hSet)
    (hcompat := hSet.regularPartsCompatible') X hconv (limitRowWindowOn_htop (X none)) hr hα hc

/-! ## The glue -/

/-- **(Fam) over (Fam-T)** (the choice of `Q` and of the family in
`selbrFamilyExtension_of_children`, on the window). For `S > 0`, `ℛ(R)` is second countable
(`(-S, 0]` is order connected and nontrivial), so it has a countable dense `D`, and
`Q = D` serves every window. At `z` with `t(z) < 0` take the window family on
`((t(z) - S) / 2, 0)` of tail `0`; (Fam-T) makes its radii converge. For `S ≤ 0` the time set
`(-S, 0]` has no negative time, so `Q = ∅` works. -/
theorem limitRowSlabLimitOnFamilyExtension_of_tendsto
    (htd : LimitRowSlabLimitOnFamilyTendstoStatement E) :
    LimitRowSlabLimitOnFamilyExtensionStatement E := by
  intro _ Y Z S hS φ R C hZ
  have hR : R.times = Ioc (-S) 0 := hZ.2.1
  by_cases hS0 : 0 < S
  · have : SecondCountableTopology R.flow.regularPart :=
      secondCountableTopology_regularPart_of_ordConnected (by rw [hR]; exact ordConnected_Ioc)
        (by
          rw [hR]
          exact ⟨-S / 2, ⟨by linarith, by linarith⟩, 0, ⟨by linarith, le_rfl⟩,
            (by linarith : -S / 2 < 0).ne⟩)
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense R.flow.regularPart
    have hQd : R.flow.regularPart ⊆ closure (Subtype.val '' D) := fun x hx =>
      image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hDd ⟨x, hx⟩, rfl⟩
    refine ⟨Subtype.val '' D, hDc.image _, fun κ hκ hQ z hz => ?_⟩
    obtain ⟨a, hSa, hsw, X, hX, hconv⟩ := limitRowSlabLimitOn_exists_window_family hS hZ hκ hz
    exact ⟨a, hSa, hsw, X, hX, hconv, htd Z S hS φ R C hZ _ hQd κ hκ hQ a hSa X hconv⟩
  · refine ⟨∅, countable_empty, fun κ _ _ z hz => ?_⟩
    have h1 : -S < (z.time : ℝ) := (R.subset z.time.2).1
    exact absurd (by linarith : 0 < S) hS0

end RicciFlow.Bamler.Structure
