/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling

/-! # Children of the base-change bridge `CentredLimitBaseChangeRicciStatement` (T2c)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 and 7136 (`SYNChangeBaseConv`, i.e. Bamler II, arXiv:2008.09298v2,
`synthflow31-arxiv-2.tex`, Theorem 6.40 = `Thm_change_basepoints`, l.3925–3949). Units as in
`CentredLimitFlatComponentChildren.lean`: forward rows pointed at `(pᵢ, zᵢ + 1/2)`, base rows at
`(pᵢ, zᵢ)`, so forward shifted time `σ` is base shifted time `σ + 1/2`.

The frozen `CentredLimitBaseChangeRicciStatement` is closed here by
`centredLimitBaseChangeRicci_of_children` over three children:

* `CentredBaseChangeFlowIsometryStatement` (the base change): `R_{< -1/2}` is flow isometric,
  with the time shift `+1/2`, to `R'_{< 0}`;
* `CentredRegularRicciTransportStatement` (generic transport): through such an isometry,
  Ricci flatness of `R'` at regular points of negative time gives Ricci flatness of `R` at
  regular points of time `< -1/2`;
* `LimitRowChartTimesNontrivialStatement` (generic): a nonempty regular chart of a limit-row
  limit at a time `s < 0` has a second chart time.

and one child proved here, `regularChart_ricci_eq_zero_of_interior` (closed chart ends): in a
regular chart, `Ric = 0` at all interior chart times `< b` gives `Ric = 0` at every chart time
`s < b`, provided the chart has a time other than `s`. Proof: `∂_t g = -2 Ric = 0` on the
interior times next to `s`, so `t ↦ g_t(v, w)` is constant there; it is continuous at `s`
within the chart times, and the one-sided derivative at `s` is unique on a nontrivial interval.

## Recon (what exists, what does not)

* Flow isometries over a common time set: `MetricFlow.FlowIsometry` (`FlowIsometry.lean`),
  their restrictions, and transport of correspondences along them
  (`CorrespondenceFlowIsometry*.lean`, `CorrespondenceAEIsometry*.lean`). These transport the
  *sequence* side of a correspondence; none identifies two limits.
* Time shift: `MetricFlow.parabolicRescale F 1 t₀` (`ParabolicRescaling.lean`) over
  `parabolicTimes I 1 t₀`.
* No change-of-basepoint theorem (Bamler II Theorem 6.40), no uniqueness of `𝔽`-limits up to
  flow isometry, and no transport of regular charts along flow isometries exist in the
  repository (grep `ChangeBase`, `change_basepoints`, `limit.*unique`: docstrings only).
* `IsLimitRowSlabLimit.exists_setting_restrict` and the proved Theorem 15.60 producer act on one
  limit at a time; they are used by the consumer
  `centredLimitPastRicciFlat_of_children` to produce the hypothesis on `R'`, not here.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, Box210 nullity, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, a radius floor, a window curvature bound, an
`Enlarged*` or curvature-decay hypothesis, or an all-`φ`/all-`Δ` hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The base-change isometry type -/

/-- The forward shifted times `{t | t + 1/2 < 0}` of `R_{< -1/2}`, as the time-shifted copy
of `(-∞, 0)` under `t' ↦ t' - 1/2`. -/
abbrev baseChangeTimes : Set ℝ := MetricFlow.parabolicTimes (Iio (0 : ℝ)) 1 (-1 / 2)

theorem baseChangeTimes_subset : baseChangeTimes ⊆ Iic (0 : ℝ) := by
  intro t ht
  have ht' : (t - -1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 < 0 := ht
  simp only [NNReal.coe_one, one_pow, div_one] at ht'
  exact mem_Iic.2 (by linarith)

/-- **A base-change isometry** `R_{< -1/2} ≅ R'_{< 0}`: a flow isometry from the restriction
of `R` to forward times `t < -1/2` onto the restriction of `R'` to base times `t' < 0`, shifted
by `t = t' - 1/2` (`parabolicRescale` with factor `1`, so distances are unchanged). The slice
of `R` at `t` goes to the slice of `R'` at `t + 1/2`, and conjugate heat kernels correspond. -/
abbrev BaseChangeIso (R R' : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    (hR' : R'.times = Iic 0) :=
  MetricFlow.FlowIsometry (R.flow.restrict (baseChangeTimes_subset.trans hR.symm.subset))
    ((R'.flow.restrict ((Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0).trans
      hR'.symm.subset)).parabolicRescale 1 (-1 / 2))

/-! ## The children -/

/-- **Child K1: the base change** (Bamler III lines 7123–7125, `SYNChangeBaseConv`; Bamler II
Theorem 6.40 (`Thm_change_basepoints`, l.3925–3949) case (ii), with uniqueness of `𝔽`-limits).
With the binders of the frozen bridge (without its Ricci hypothesis): an `𝔽`-limit `(φ, R, C)`
of the forward rows, the Claim's convergence `(pᵢ, zᵢ) → x∞ = c₀(q₀, -1/2)` along `κ`, and an
`𝔽`-limit `((φ ∘ κ) ∘ κ', R', C')` of the base rows. Then `R_{< -1/2}` and `R'_{< 0}` are flow
isometric with the time shift `+1/2` (`BaseChangeIso R R'`).

*Why true (route).* (a) The base rows' slab pairs are the forward rows' slab pairs restricted
to times `≤ zᵢ`, with the conjugate kernel based at `(pᵢ, zᵢ)`: the regular-slab kernels agree
on `[zᵢ - δᵢ⁻¹, zᵢ]` (`atRegularPole_conjugateKernelMeasure_eq`). (b) Change of basepoint: the
kernels `ν_{pᵢ,zᵢ}` converge within `C` to `ν_{x∞}` (the Claim's point convergence); Theorem
6.40 (ii) gives `(𝒳ⁱ_{< zᵢ}, ν_{pᵢ,zᵢ}) → (R_{< -1/2}, ν_{x∞})` within `C` on compact time
intervals. `ν_{x∞;t}` has full support on `R_t` for `t < -1/2` (Bamler II Proposition
`Prop_supp_XX`: conjugate heat flows on one flow share supports before their final time, and
`R` has full support). (c) Uniqueness of `𝔽`-limits: `R'_{< 0}` is a limit of the same pairs
along a subsequence, within `C'`, so the two limits are isometric almost everywhere in time;
both are future continuous (`IsLimitRowSlabLimit`), which upgrades the isometry to every time
of the open window. Size: beyond 400. Next split: (a) slab-pair identification (≤ 250);
(b) Theorem 6.40 for these rows (beyond 400; its own split: `Lem_mu_T_conv_mf_conv`, then
time-wise selection); (c) uniqueness up to isometry of future-continuous `𝔽`-limits
(beyond 400; no repository support).

*Refute verdict (adversarial).* Not vacuous: for static flat rows both limits are the constant
flat flow with Gaussian measures, and the shift is an isometry. Quantifiers: `R'` is any limit
along `(φ ∘ κ) ∘ κ'`; the conclusion is existential in the isometry only. Time sets: the open
windows `t < -1/2` and `t' < 0` exclude the singleton slice `R'_0` and the slice `R_{-1/2}`,
where the two pairs genuinely differ. Junk: `parabolicRescale` with `c = 1` keeps distances,
and `baseChangeTimes` is exactly `{t | t + 1/2 < 0}`. Risk: (c) needs the full-support and
future-continuity upgrade from a.e. isometry to isometry at every time `< -1/2`; if only an a.e.
isometry were available, K2 would have to be restated over the a.e. time set. -/
def CentredBaseChangeFlowIsometryStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (Y' : ℝ) (hent' : h.BaseEntropy Y')
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    ∀ hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C,
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C' : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).flow)
        (Iic (0 : ℝ))),
    ∀ hlim' : IsLimitRowSlabLimit (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' C',
    Nonempty (BaseChangeIso R R' hlim.2.1 hlim'.2.1)

/-- **Child K2: Ricci flatness on regular parts moves through a base-change isometry**
(Bamler II Definition 9.11 and Theorem 9.12: the regular part and its charts are intrinsic).
For metric-flow pairs `R, R'` with times `(-∞, 0]` and a base-change isometry
`R_{< -1/2} ≅ R'_{< 0}`: if `Ric = 0` at every regular chart point of `R'` at negative time,
then `Ric = 0` at every regular chart point of `R` at time `< -1/2`.

*Why true (route).* Let `x = c(q, s)` be regular, `s < -1/2`. Then `s` is an interior chart time
(`mem_interior_times_of_regularPart`). Restrict `c` to the relatively open chart times
`c.times ∩ (-∞, -1/2)`, still a regular chart. Compose its slice maps with the slice
isometries: the result is a regular chart of `R'` with the same carrier, times shifted by
`+1/2` and metric `σ ↦ c.metric (σ - 1/2)`. Conditions (2)–(5) transfer: the isometry preserves
distances and kernels, hence parabolic balls and the natural topology; restriction to an open
time window does not change small parabolic balls; heat and conjugate heat flows correspond.
The image of `(q, s + 1/2)` is at an interior chart time, hence regular, and the hypothesis
gives `Ric(c.metric s) q = 0`. Size: 400–600. Next split: (a) restriction of a regular chart
to a relatively open sub-interval of its times (≤ 150); (b) transport of a regular chart along a
`FlowIsometry` over a common time set (≤ 300); (c) charts through `parabolicRescale 1 t₀` and
from `F.restrict` (open window) to `F` (≤ 250).

*Refute verdict (adversarial).* Not vacuous (static flat pairs). No hypothesis on `R, R'`
beyond the isometry is needed, so the statement is generic. Junk: the hypothesis on `R'` is read
only at regular points, exactly where the transported chart lands (interior chart time). The
conclusion is only at regular points of `R`; closed chart ends are left to the proved
`regularChart_ricci_eq_zero_of_interior`. Quantifiers: for every chart and point of `R`. -/
def CentredRegularRicciTransportStatement : Prop :=
  ∀ (R R' : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    (hR' : R'.times = Iic 0), BaseChangeIso R R' hR hR' →
    (∀ (c' : R'.flow.RegularChart) (s' : ℝ) (hs' : s' ∈ c'.times) (q' : c'.Carrier), s' < 0 →
      c'.toSpaceTime (q', ⟨s', hs'⟩) ∈ R'.flow.regularPart →
      metricRicciAt (c'.metric s') q' = 0) →
    ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times) (q : c.Carrier), s < -1 / 2 →
      c.toSpaceTime (q, ⟨s, hs⟩) ∈ R.flow.regularPart → metricRicciAt (c.metric s) q = 0

/-- **Child K3: nonempty regular charts of a limit have a second time** (Bamler II Definition
3.32, natural topology; H-concentration). For an `𝔽`-limit `(φ, R, C)` of limit rows, a regular
chart `c` with nonempty carrier and a chart time `s < 0` has a chart time `t ≠ s`.

*Why true (route).* Otherwise `c.times = {s}` and the image of `c` is an open subset `U` of
space-time inside the slice `R_s`. Take `x ∈ U` and small `r > 0`. `R` is `Hₙ`-concentrated
(`CompactnessBounds.concentrated`) and `R_{s - εr²}` is nonempty (`R.times = Iic 0`). An
`Hₙ`-centre `y ∈ R_{s - εr²}` of `x` has `d_{W₁}(ν_{x; s-εr²}, δ_y) ≤ (Hₙ ε)^{1/2} r`, and by
`W₁`-monotonicity along the kernels `d_{W₁}(ν_{x; s-r²}, ν_{y; s-r²}) < r` once `ε < 1/Hₙ`. So
`y ∈ P(x; r) ⊆ U`, yet `𝔱(y) ≠ s`. Size: 200–300, given the `H`-centre and `W₁`-monotonicity
API.

*Refute verdict (adversarial).* Not vacuous; true trivially for charts with open times. The
nonempty-carrier hypothesis is needed: an empty chart over `{s}` is a regular chart. Times
`s < 0` lie in `R.times`, so earlier slices exist. Quantifiers: pointwise in the chart. -/
def LimitRowChartTimesNontrivialStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 → Nonempty c.Carrier →
      ∃ t ∈ c.times, t ≠ s

/-! ## The proved child: closed chart ends -/

/-- A real function with zero derivative on `(a, d)`, continuous on `[a, d]`, has zero
one-sided derivative at an end, within any set containing `[a, d]`. -/
theorem hasDerivWithinAt_eq_zero_of_flat {f : ℝ → ℝ} {J : Set ℝ} {L a d s : ℝ} (had : a < d)
    (hsub : Icc a d ⊆ J) (h : ∀ x ∈ Ioo a d, HasDerivAt f 0 x)
    (hca : ContinuousWithinAt f (Icc a d) a) (hcd : ContinuousWithinAt f (Icc a d) d)
    (hs : s = a ∨ s = d) (hd : HasDerivWithinAt f L J s) : L = 0 := by
  have hc : ContinuousOn f (Icc a d) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · rw [← hax]
      exact hca
    rcases eq_or_lt_of_le hx.2 with hxd | hxd
    · rw [hxd]
      exact hcd
    exact (h x ⟨hax, hxd⟩).continuousAt.continuousWithinAt
  have hconst : ∀ x ∈ Icc a d, f x = f a := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · rw [hax]
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hax
      (hc.mono (Icc_subset_Icc le_rfl hx.2))
      (fun y hy => h y ⟨hy.1, hy.2.trans_le hx.2⟩)
    have hξ' : (f x - f a) / (x - a) = 0 := hξ.symm
    rcases div_eq_zero_iff.1 hξ' with h0 | h0
    · linarith
    · exact absurd h0 (sub_ne_zero.2 hax.ne')
  have hsmem : s ∈ Icc a d := by
    rcases hs with rfl | rfl
    · exact left_mem_Icc.2 had.le
    · exact right_mem_Icc.2 had.le
  have h0 : HasDerivWithinAt f 0 (Icc a d) s :=
    (hasDerivWithinAt_const s (Icc a d) (f a)).congr (fun x hx => hconst x hx) (hconst s hsmem)
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc had s hsmem) (hd.mono hsub) h0

/-- **Closed chart ends (proved child).** In a regular chart of any metric flow, if `Ric = 0`
at every interior chart time `< b`, then `Ric = 0` at every chart time `s < b`, provided the
chart has a time `t ≠ s`. The Ricci flow equation `∂_t g = -2 Ric` (derivative within the chart
times) makes `t ↦ g_t(v, w)` constant on the interior times next to `s`; its one-sided
derivative at `s`, `-2 Ric_s(v, w)`, is therefore `0`. -/
theorem regularChart_ricci_eq_zero_of_interior {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {b s t : ℝ} (hs : s ∈ c.times) (ht : t ∈ c.times) (hts : t ≠ s)
    (hsb : s < b)
    (h0 : ∀ σ ∈ interior c.times, σ < b → ∀ q, metricRicciAt (c.metric σ) q = 0)
    (q : c.Carrier) : metricRicciAt (c.metric s) q = 0 := by
  have hJ := c.ordConnected_times
  have hder : ∀ σ ∈ interior c.times, σ < b → ∀ v w : TangentSpace (𝓡 c.dim) q,
      HasDerivAt (fun r => (c.metric r).inner q v w) 0 σ := by
    intro σ hσ hσb v w
    have h1 := (c.isRicciFlowOn.equation σ (interior_subset hσ) q v w).hasDerivAt
      (mem_interior_iff_mem_nhds.1 hσ)
    rw [← metricRicciAt_apply_eq_ricciTensor, h0 σ hσ hσb q] at h1
    simpa using h1
  suffices hR : ∀ v w : TangentSpace (𝓡 c.dim) q, ricciTensor (c.metric s) q v w = 0 by
    ext v
    have hv : v = vec2 (I := 𝓡 c.dim) (x := q) (v 0) (v 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, metricRicciAt_apply_eq_ricciTensor]
    exact hR (v 0) (v 1)
  intro v w
  have hd := c.isRicciFlowOn.equation s hs q v w
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · -- `t < s`: the interior times `(t, s)` lie below `s < b`.
    have hint : Ioo t s ⊆ interior c.times := by
      rw [← interior_Icc]
      exact interior_mono (hJ.out ht hs)
    set m := (t + s) / 2 with hm
    have hm1 : t < m := by linarith
    have hm2 : m < s := by linarith
    have hL := hasDerivWithinAt_eq_zero_of_flat (f := fun r => (c.metric r).inner q v w)
      hm2 ((Icc_subset_Icc hm1.le le_rfl).trans (hJ.out ht hs))
      (fun x hx => hder x (hint ⟨hm1.trans hx.1, hx.2⟩) (hx.2.trans hsb) v w)
      (hder m (hint ⟨hm1, hm2⟩) (hm2.trans hsb) v w).continuousAt.continuousWithinAt
      (hd.continuousWithinAt.mono ((Icc_subset_Icc hm1.le le_rfl).trans (hJ.out ht hs)))
      (Or.inr rfl) hd
    linarith
  · -- `s < t`: the interior times `(s, min t b)` lie below `b`.
    have hint : Ioo s t ⊆ interior c.times := by
      rw [← interior_Icc]
      exact interior_mono (hJ.out hs ht)
    set d := min t b with hdm
    have hd1 : s < d := lt_min hgt hsb
    set m := (s + d) / 2 with hm
    have hm1 : s < m := by linarith
    have hm2 : m < d := by linarith
    have hmt : m < t := hm2.trans_le (min_le_left _ _)
    have hmb : m < b := hm2.trans_le (min_le_right _ _)
    have hsub : Icc s m ⊆ c.times := (Icc_subset_Icc le_rfl hmt.le).trans (hJ.out hs ht)
    have hL := hasDerivWithinAt_eq_zero_of_flat (f := fun r => (c.metric r).inner q v w)
      hm1 hsub
      (fun x hx => hder x (hint ⟨hx.1, hx.2.trans hmt⟩) (hx.2.trans hmb) v w)
      (hd.continuousWithinAt.mono hsub)
      (hder m (hint ⟨hm1, hmt⟩) hmb v w).continuousAt.continuousWithinAt
      (Or.inl rfl) hd
    linarith

/-! ## The assembly -/

/-- A chart point at an interior chart time is regular (Definition 9.11). -/
theorem regularChart_toSpaceTime_mem_regularPart_of_interior {I : Set ℝ}
    {F : MetricFlow.{u} I} (c : F.RegularChart) (q : c.Carrier) {s : ℝ}
    (hint : s ∈ interior c.times) (hs : s ∈ c.times) :
    c.toSpaceTime (q, ⟨s, hs⟩) ∈ F.regularPart :=
  ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint), ⟨(q, ⟨s, hs⟩), rfl⟩⟩

/-- **`CentredLimitBaseChangeRicciStatement` over K1, K2, K3** and the proved closed-end child.
K1 gives the base-change isometry once; K2 moves Ricci flatness from `R'` to the regular points
of `R` before `-1/2`. Interior chart times are regular, so `Ric = 0` there; K3 supplies a second
chart time, and `regularChart_ricci_eq_zero_of_interior` closes every chart time `s < -1/2`. -/
theorem centredLimitBaseChangeRicci_of_children
    (hiso : CentredBaseChangeFlowIsometryStatement.{u} E)
    (htr : CentredRegularRicciTransportStatement.{u})
    (hnt : LimitRowChartTimesNontrivialStatement.{u} E) :
    CentredLimitBaseChangeRicciStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent Y' hent' φ R C hlim κ hκ c₀ q₀ hq₀ hconv κ'
    hκ' R' C' hlim' hR' c s hs hs' q
  obtain ⟨Ψ⟩ := hiso hdim A X e y w T₀ L z p B δ D h Y hent Y' hent' φ R C hlim κ hκ c₀ q₀ hq₀
    hconv κ' hκ' R' C' hlim'
  have hreg := htr R R' hlim.2.1 hlim'.2.1 Ψ hR'
  obtain ⟨t, ht, hts⟩ := hnt Y (h.limitRow Y hent) φ R C hlim c s hs (by linarith) ⟨q⟩
  exact regularChart_ricci_eq_zero_of_interior c hs ht hts hs'
    (fun σ hσ hσb q' => hreg c σ (interior_subset hσ) q' hσb
      (regularChart_toSpaceTime_mem_regularPart_of_interior c q' hσ (interior_subset hσ))) q

end RicciFlow.Bamler.Structure
