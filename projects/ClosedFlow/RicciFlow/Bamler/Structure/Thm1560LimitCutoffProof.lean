/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560BackwardNonSurvivorProof
import RicciFlow.Bamler.Structure.RegularPartSliceEngine

/-! # Lemma 15.27 on the limit `R.flow` (`Thm1560LimitCutoffStatement`), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm`, l.4741),
Lemma 15.27 (`Lem_eta_r_on_RR`, l.4952), `Cor_RRstar_RR` (l.5264), used in the proof of
Claim 15.65 (l.5549–5559). This file proves `Thm1560LimitCutoffStatement`
(`Thm1560BackwardNonSurvivorProof.lean`) over the named children below. The assembly follows
the proved parent `CanonicalSplittingRegularity.lem1527_eta_r_on_RR` (`Lem1527EtaCutoff.lean`):
(b5) is the closure of a compact superlevel set, (b6) is the proved worldline entry
`lem1527_worldline_entry`, and `Rad > 0` on `ℛ_{<0}` is `ℛ ⊆ ℛ*` (the existing frozen node
`LimitRowRegularStarStatement`) together with `Rad > 0` on `ℛ*`.

## The children

* `Thm1560LimitRadiusStatement` — Lemma 15.16 and Lemma 15.27(a) on the limit `R.flow`: a radius
  `Rad` with the properties `Thm1560IsLimitRadius` (positive at window points of `ℛ*`,
  continuous before `0`, `1`-Lipschitz on slices, `|∂_𝔱 Rad²| ≤ Cn` along worldlines, unscathed
  backward neighbourhoods of size `Rad`, compact superlevel sets in `P*`, the volume bounds (a)).
* `Thm1560CutoffSmoothingStatement` — the smoothing step of Lemma 15.27(b) (l.4980) on an
  arbitrary metric flow whose regular points lie before a time `T`.
* `Thm1560RegularBeforePoleStatement` — no regular point of the limit sits at the pole time `0`.
* `LimitRowRegularStarStatement` — `ℛ ⊆ ℛ*` on windows (existing frozen node).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The radius on the limit -/

/-- **The radius of Lemma 15.16 on the limit `R.flow`** (Bamler III, `Lem_tdrrm`, l.4741, and
Lemma 15.27(a), l.4952), as a predicate on `Rad`, with `𝓢 = ℛ` the regular part:
(i) `Rad > 0` at every window point of `ℛ*` (every window `(a, 0)` and tail `M` with `Setting`);
(ii) `Rad` is continuous before `0`; (iii) `Rad` is `1`-Lipschitz on every slice before `0`;
(iv) `Rad² ≤ Rad² + Cn |s - t|` along worldlines before `0`; (v) points of `ℛ_{<0}` with
`Rad > 0` have an extended open unscathed backward neighbourhood of size `Rad`; (vi) for `θ > 0`
the set `{Rad > θ} ∩ P*(x₀; A, -m) ∩ ℛ_t`, `-m ≤ t < 0`, has compact closure in `ℛ_t`;
(vii) the volume bounds (a) of `Thm1560IsLimitCutoff`. -/
def Thm1560IsLimitRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (Δ : ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞) : Prop :=
  (∀ (a : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < a) →
    ∀ hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)),
    ∀ hIn' : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial,
    ∀ {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0) (y : R.flow.Slice ⟨s, hs⟩),
      limitRowWindowPoint Z φ R M a hs hsw y ∈
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
          hS.ordConnected_times hIn' hS.regularPartsCompatible' →
      0 < Rad ⟨⟨s, hs⟩, y⟩) ∧
  ContinuousOn Rad {z | (z.time : ℝ) < 0} ∧
  (∀ t : R.times, (t : ℝ) < 0 → ∀ x y : R.flow.Slice t,
    Rad (⟨t, x⟩ : R.flow.SpaceTime) ≤ Rad (⟨t, y⟩ : R.flow.SpaceTime) + edist x y) ∧
  (∃ Cn : ℝ≥0, ∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio 0 →
    ∀ γ : ℝ → R.flow.regularPart, (thm1560Spacetime R.flow hI hIn hcompat).IsWorldlineOn γ W →
      ∀ s t : W, Rad (γ s).val ^ (2 : ℕ) ≤ Rad (γ t).val ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t) ∧
  (∀ x : R.flow.regularPart, (thm1560Spacetime R.flow hI hIn hcompat).time x < 0 →
    0 < Rad x.val → ∃ Tstar : ℝ, 0 < Tstar ∧
      (thm1560Spacetime R.flow hI hIn hcompat).IsExtendedOpenUnscathed x (Rad x.val) Tstar) ∧
  (∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A m θ : ℝ≥0), 0 < θ →
    ∀ (hb : (x₀.time : ℝ) - (m : ℝ) ∈ R.times) (t : ℝ), (x₀.time : ℝ) - (m : ℝ) ≤ t → t < 0 →
      IsCompact (closure (((↑) : (thm1560Spacetime R.flow hI hIn hcompat).slice t →
        R.flow.regularPart) ⁻¹' {q | ENNReal.ofReal (θ : ℝ) < Rad q.val ∧
          q.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb}))) ∧
  (∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0) (ε : ℝ), 0 < ε →
    ∀ hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times, ∃ rbar Cv : ℝ, 0 < rbar ∧ 0 ≤ Cv ∧
      ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ rbar →
        (∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
          {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
            Rad x ≤ (r : ℝ≥0∞) ∧
            (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}) ≤
          ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - ε)) ∧
        ∀ t : ℝ, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
          {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
            Rad x ≤ (r : ℝ≥0∞) ∧
            (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} ≤
          ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - 2 - ε)))

/-! ## The children -/

variable (E) in
/-- **Child (radius): Lemma 15.16 and Lemma 15.27(a) on the limit `R.flow`** (Bamler III,
`Lem_tdrrm`, l.4741–4760, `Lem_eta_r_on_RR`(a), l.4952). For an `𝔽`-limit `R` of limit rows
under Assumption 15.6 there is a radius `Rad` with `Thm1560IsLimitRadius`.

*Why true.* Read the rows on their slabs ending at the pole (`LimitRow.poleFlow`, as in
`thm1528FullSublevelCoverPole`; the radius here is free, so the pole obstruction of
`Thm1528FullSublevelCoverProof.lean` does not arise). The canonical source-cover atlas
(`CanonicalSplittingRegularity.exists_canonical_original_radius_source_cover_atlas`) and
Lemma 15.27(a) (`Lem1527Statement`) give, on the support pair of `R.conjugate` (full support:
`thm1528_poleKernel_support`) and along a further subsequence, `r̃` with (ii)–(vii) and
`r̃ > 0` exactly on `ℛ*` of that subsequence. The support pair is flow isometric to `R`
(`ofConjugateHeatFlowSupportFlowIsometry`), and the isometry carries the radius, slices,
slice volumes, `P*`-neighbourhoods and worldlines. A window point of `ℛ*` for `φ` is a point of
`ℛ*` for every further subsequence (smooth convergence passes to subsequences), so (i). -/
def Thm1560LimitRadiusStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
        ∃ Rad : R.flow.SpaceTime → ℝ≥0∞, Thm1560IsLimitRadius Z φ R C hI hIn hcompat Δ Rad

/-- **Child (smoothing): the smoothing step of Lemma 15.27(b)** (Bamler III, proof of
`Lem_eta_r_on_RR`(b), l.4980), on any metric flow whose regular points lie before `T`. Fix
`η̄` with `η̄ = 0` on `[0, 1.1]`, `η̄ = 1` on `[1.9, ∞]`, `|η̄'| ≤ 10`. For a radius `Rad`
continuous before `T`, `1`-Lipschitz on slices and with `|∂_𝔱 Rad²| ≤ Cn` along worldlines, a
smoothing of `η̄(Rad / r)` is a smooth `η : ℛ → [0, 1]` with `Rad ≥ r` on `{η > 0}`, `η = 1` on
`{Rad ≥ 2r}`, `|∇η| ≤ C₀ / r`, `|∂_𝔱 η| ≤ C₀ / r²`, `C₀ = C₀(Cn)`.

*Why true.* As for `Lem1527CutoffSmoothingStatement`: `|∇ η̄(Rad/r)| ≤ 10 / r` (slice distance
`≤` chart distance) and `|∂_𝔱 η̄(Rad/r)| ≤ 10 Cn / (2.2 r²)` on `{Rad ≥ 1.1 r}`; mollify in
charts and glue with a partition of unity on the second countable regular part. The hypothesis
that `ℛ` lies before `T` excludes a regular point at time `T`, where `η` would have to vanish
while `η = 1` just before it. -/
def Thm1560CutoffSmoothingStatement : Prop :=
  ∀ Cn : ℝ≥0, ∃ C₀ : ℝ, 0 < C₀ ∧
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (T : ℝ), (∀ x : F.regularPart, ((x : F.SpaceTime).time : ℝ) < T) →
    ∀ Rad : F.SpaceTime → ℝ≥0∞, ContinuousOn Rad {z | (z.time : ℝ) < T} →
    (∀ t : I, (t : ℝ) < T → ∀ x y : F.Slice t,
      Rad (⟨t, x⟩ : F.SpaceTime) ≤ Rad (⟨t, y⟩ : F.SpaceTime) + edist x y) →
    (∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio T →
      ∀ γ : ℝ → F.regularPart, (F.regularPartSpacetime hI hIn hcompat).IsWorldlineOn γ W →
        ∀ s t : W, Rad (γ s).val ^ (2 : ℕ) ≤ Rad (γ t).val ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t) →
    ∀ r : ℝ, 0 < r → ∃ η : F.regularPart → ℝ,
      (∀ z, η z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < η z → (z.val.time : ℝ) < T ∧ ENNReal.ofReal r ≤ Rad z.val) ∧
      (∀ z, (z.val.time : ℝ) < T → ENNReal.ofReal (2 * r) ≤ Rad z.val → η z = 1) ∧
      IsSmoothWithGradientTimeBounds (F.regularPartSpacetime hI hIn hcompat) η (C₀ / r)
        (C₀ / r ^ 2)

variable (E) in
/-- **Child (pole): the limit has no regular point at the pole time `0`.**

*Why true.* The slice of `R` at `0` is a single point (`IsLimitRowSlabLimit`). A regular chart
through a point at time `0` is an open embedding of `M' × I'` whose slice map at `0` is
injective, so `M'` is a point and the chart has dimension `0`. Its slices at window times
`s < 0` lie in `ℛ ⊆ ℛ*` (`LimitRowRegularStarStatement`), so by Bamler II, Theorem 9.21 at one
slice (`RegularPartSliceEngine`, child 3) the chart has dimension `dim E ≠ 0`. -/
def Thm1560RegularBeforePoleStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) < 0

/-! ## The assembly -/

/-- **`Rad > 0` on `ℛ_{<0}`**, from `Rad > 0` at window points of `ℛ*` and `ℛ ⊆ ℛ*`
(`LimitRowRegularStarStatement`): a regular point `x` at time `s < 0` is a regular window point
of the window `(s - 1, 0)` of a far tail, hence a point of `ℛ*` there. -/
theorem thm1560LimitRadius_pos [NeZero (Module.finrank ℝ E)]
    (hstar : LimitRowRegularStarStatement.{u} E) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {Rad : R.flow.SpaceTime → ℝ≥0∞}
    (hpos : ∀ (a : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < a) →
      ∀ hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)),
      ∀ hIn' : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial,
      ∀ {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0) (y : R.flow.Slice ⟨s, hs⟩),
        limitRowWindowPoint Z φ R M a hs hsw y ∈
          smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
            hS.ordConnected_times hIn' hS.regularPartsCompatible' →
        0 < Rad ⟨⟨s, hs⟩, y⟩)
    (x : R.flow.regularPart) (hx : ((x : R.flow.SpaceTime).time : ℝ) < 0) : 0 < Rad x := by
  obtain ⟨⟨⟨s, hs⟩, y⟩, hreg⟩ := x
  change s < 0 at hx
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim (s - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hIn' := limitRowWindow_nontrivial (by linarith) hlt hS
  have hsw : s ∈ Ioo (s - 1) 0 := ⟨by linarith, hx⟩
  have hw := limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 N (s - 1) hs hsw y hreg
  exact hpos (s - 1) N hlt hS hIn' hs hsw y
    (hstar Y Z hlim φ R C hZ (s - 1) N hS hS.ordConnected_times hIn'
      hS.regularPartsCompatible' hw)

/-- **Lemma 15.27 on the limit `R.flow` (`Thm1560LimitCutoffStatement`), over its children.**
Take `Rad` from the radius child and `η_r` from the smoothing child (all regular points lie
before `0` by the pole child). `Rad > 0` on `ℛ_{<0}` is `thm1560LimitRadius_pos`; (a) is the
radius child; (b1)–(b3) are the smoothing child; (b5) is the closure of the compact superlevel
set `{Rad > r/2} ∩ P*`; (b6) is the worldline entry `lem1527_worldline_entry` with (b1). -/
theorem thm1560LimitCutoff_of_children {n Δ : ℕ}
    (hrad : Thm1560LimitRadiusStatement.{u} E n Δ)
    (hsm : Thm1560CutoffSmoothingStatement.{u})
    (htop : Thm1560RegularBeforePoleStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) :
    Thm1560LimitCutoffStatement.{u} E n Δ := by
  intro _ hn _ hL hCS Y Z hlim φ R C hZ hI hIn hcompat
  obtain ⟨Rad, hpos, hcont, hlip, ⟨Cn, hwl⟩, hunsc, hcpt, hvol⟩ :=
    hrad hn hL hCS Y Z hlim φ R C hZ hI hIn hcompat
  obtain ⟨C₀, hC₀, hsm'⟩ := hsm Cn
  have hη := hsm' R.flow hI hIn hcompat 0 (htop Y Z hlim φ R C hZ) Rad hcont hlip hwl
  choose! η hη using hη
  refine ⟨C₀, Rad, η, hC₀, thm1560LimitRadius_pos hstar hlim hZ hpos, hvol, fun r hr => ?_⟩
  obtain ⟨h01, hb1, hb2, hb3⟩ := hη r hr
  refine ⟨h01, hb1, hb2, hb3, ?_, ?_⟩
  · intro x₀ hx₀ A m hb t ht1 ht2
    let θ : ℝ≥0 := ⟨r / 2, by positivity⟩
    have hθ : 0 < θ := by
      change (0 : ℝ) < r / 2
      positivity
    have hK := hcpt x₀ hx₀ A m θ hθ hb t ht1 ht2
    have hRc : Continuous (fun z : (thm1560Spacetime R.flow hI hIn hcompat).slice t =>
        Rad z.val.val) := by
      refine hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) ?_
      intro z
      have hz : ((z.val.val.time : ℝ)) = t := z.2
      change ((z.val.val.time : ℝ)) < 0
      rw [hz]
      exact ht2
    refine ⟨closure {w : (thm1560Spacetime R.flow hI hIn hcompat).slice t | 0 < η r w.val ∧
      w.val.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb}, ?_, ?_, subset_closure⟩
    · refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
      intro z hz
      refine ⟨?_, hz.2⟩
      have hlt : ENNReal.ofReal (θ : ℝ) < ENNReal.ofReal r :=
        (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by change r / 2 < r; linarith)
      exact hlt.trans_le (hb1 _ hz.1).2
    · intro z hz
      exact closure_minimal (fun w hw => (hb1 _ hw.1).2)
        (isClosed_le continuous_const hRc) hz
  · intro γ W hmax hbelow
    obtain ⟨δ, hδ, hR⟩ := lem1527_worldline_entry (thm1560Spacetime R.flow hI hIn hcompat) 0
      (fun x => Rad x.val) hunsc γ W hmax hbelow r hr
    refine ⟨δ, hδ, fun t ht hlt => ?_⟩
    by_contra hne
    have hpos' : 0 < η r (γ t) := lt_of_le_of_ne (h01 _).1 (Ne.symm hne)
    obtain ⟨hT', hRr⟩ := hb1 _ hpos'
    exact absurd (hR t ht hlt hT') (not_lt.mpr hRr)

end RicciFlow.Bamler.Structure
