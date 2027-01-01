/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528ClaimWindowTransfer
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # Theorem 15.28(c): the time-wise leaf (C-tr-a) (job J755)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.28(c), l.5039–5041:
"after passing to a subsequence, we may assume that the convergence is time-wise at almost
every time". This is Bamler II (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`), Lemma 6.3
`Lem_pass_to_timewise` (l.3514), proved in Lean as
`Bamler.MetricFlowPair.ConvergesWithinOnCompacts.exists_subsequence_timewise`.

* `thm1528TimewiseAeSubseq`: (C-tr-a) `Thm1528TimewiseAeSubseqStatement` (J747), from that
  lemma applied to the slab convergence of `IsLimitRowSlabLimit` (retained set `∅`), with the
  subsequence correspondence `thm1528SubseqCorrespondence` and `isLimitRowSlabLimit_subseq`.
* (C-approx-w) `Thm1528SmoothLipschitzApproxWindowStatement` (l.5023–5027), split:
  (CA-cut) `Thm1528LipschitzCutoffWindowStatement` (multiply by `h_k(d_t(x', ·))`) and
  (CA-GW) `Thm1528SliceSmoothingWindowStatement` (Greene–Wu smoothing on `(ℛ_t, g_t)`); glue
  `thm1528SmoothLipschitzApproxWindow_of_children`. (CA-cut) is proved here
  (`thm1528LipschitzCutoffWindow`, using `d_t ≤ d_{g_t}`), so (C-approx-w) rests on (CA-GW) alone
  (`thm1528SmoothLipschitzApproxWindow_of_smoothing`). No Lipschitz-approximation module on
  Riemannian manifolds is committed in this checkout, so (CA-GW) is left as a named child.

No proof here uses `hstar`, `NashRowOriginalRadius*`, `hDevWA`, a spine box, SC / SC-a / FX /
WC1 / WC2 / PW-* / K′ / D / D-K / K1 / K1-a, `LemWeakBckwdsPseudo` or CurvBall lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(C-tr-a) (Bamler II, Lemma 6.3).** After passing to a subsequence of a limit-row slab
limit, the convergence (in the reindexed correspondence) is time-wise at almost every time
`σ < 0`. -/
theorem thm1528TimewiseAeSubseq : Thm1528TimewiseAeSubseqStatement.{u} E := by
  intro _ Y Z _ φ R C hZ
  obtain ⟨κ, hκ, N, -, -, -, hNnull, -, -, htw⟩ :=
    hZ.2.2.2.2.2.2.2.exists_subsequence_timewise ordConnected_Iic
  refine ⟨κ, hκ, thm1528SubseqCorrespondence Z φ R C κ, isLimitRowSlabLimit_subseq hZ hκ, ?_⟩
  have hae : ∀ᵐ σ : ℝ ∂volume, σ ∉ ⋂ m, N m := measure_eq_zero_iff_ae_notMem.mp hNnull
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Iio] with σ hσN hσ
  have h0 := htw σ ⟨mem_Iic.2 (le_of_lt hσ), hσN⟩
  rw [empty_union] at h0
  exact thm1528_heq_transport (thm1528_subseq_domains_eq Z φ κ)
    (thm1528_subseq_family_heq Z φ κ R) (thm1528SubseqCorrespondence_heq Z φ R C κ)
    (fun _ P C => ConvergesWithinOnCompacts P C {σ}) h0

/-! ## (C-approx-w), split: cutoff by `d_t`, then smoothing on `(ℛ_t, g_t)` -/

variable (E) in
/-- **Child (CA-cut): cutting off by `d_t`** (l.5024–5025: "multiply `u` with `h_i(d(x', ·))`";
`d_t`-cutoff per J734's correction; about 80–120 lines). In the window setting of
`Thm1528SmoothLipschitzApproxWindowStatement`, `f` bounded by `K` and `d_{g_t}`-`1`-Lipschitz
on `ℛ_t` is the pointwise limit on `ℛ_t` of functions `g_k` bounded by `K`, `Λ_k`-Lipschitz for
`d_{g_t}` with `Λ_k → 1`, whose support in `ℛ_t` is `d_t`-bounded.
*Why true:* if `ℛ_t = ∅` take `g_k = 0`, `Λ_k = 1`. Otherwise fix `x' ∈ ℛ_t`, let
`h_k(s) = min 1 (max 0 (2 - s / (k + 1)))` (`1/(k+1)`-Lipschitz, `1` on `[0, k+1]`, `0` on
`[2(k+1), ∞)`) and `g_k = f · h_k(d_t(x', ·))`. Then `|g_k| ≤ |f| ≤ K`, and
`g_k(p) - g_k(q) = (f p - f q) h_k(p) + f q (h_k(p) - h_k(q)) ≤ d_{g_t}(p, q) + K₊/(k+1) d_t(p, q)`
`≤ (1 + K₊/(k+1)) d_{g_t}(p, q)` by `d_t ≤ d_{g_t}` (`edist_le_sliceEDist_regularPartSpacetime`);
`g_k ≠ 0` forces `d_t(x', ·) < 2(k+1)`; and `g_k(z) = f(z)` once `d_t(x', z) ≤ k + 1`. -/
def Thm1528LipschitzCutoffWindowStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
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
        (t : R.times), (t : ℝ) ∈ Ioo a 0 → ∀ (f : R.flow.Slice t → ℝ) (K : ℝ),
        (∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → |f p| ≤ K) →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∃ (g : ℕ → R.flow.Slice t → ℝ) (Λ : ℕ → ℝ), Tendsto Λ atTop (𝓝 1) ∧
          (∀ k, 0 < Λ k) ∧
          (∀ k (z : R.flow.Slice t), (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            |g k z| ≤ K) ∧
          (∀ k (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
            (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            ENNReal.ofReal (g k p - g k q) ≤ ENNReal.ofReal (Λ k) *
              (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩
                ⟨⟨t, q⟩, hq⟩) ∧
          (∀ k, ∃ ρ : ℝ, ∀ (z z' : R.flow.Slice t),
            (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            (⟨t, z'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            g k z ≠ 0 → g k z' ≠ 0 → dist z z' ≤ ρ) ∧
          ∀ (z : R.flow.Slice t), (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            Tendsto (fun k => g k z) atTop (𝓝 (f z))

variable (E) in
/-- **Child (CA-GW): smoothing a Lipschitz function on `(ℛ_t, g_t)`** (l.5025 "apply a smoothing
procedure"; Greene–Wu; about 150–250 lines over a chart-local mollification and a partition of
unity of `ℛ_t`). In the window setting, a function `g` on `X_t` that is `Λ`-Lipschitz for
`d_{g_t}` on `ℛ_t` (`0 < Λ`) and whose support in `ℛ_t` is `d_t`-bounded is, for every `δ > 0`,
uniformly `δ`-close on `ℛ_t` to a function `u` of the regular part that is smooth on the slice
`ℛ_t` with `|∇u|_{g_t} ≤ Λ + δ` and has `d_t`-bounded support in `ℛ_t`.
*Why true:* `d_{g_t}` (`sliceEDist`, the chain distance of chart-slice distances) is at most the
chart distance on each chart, so in every chart `g` is locally `Λ`-Lipschitz for the chart
metric and `|∇g| ≤ Λ` a.e.; mollify in a locally finite cover of the paracompact `ℛ_t`
(metrizable by `d_t`) by small chart balls, with radii so small that the metric varies by a
factor `≤ 1 + δ/(4Λ)`, the partition-of-unity error terms are `≤ δ/2`, and each mollified piece
moves supports by chart distance `≤ 1` (Greene–Wu 1979; Azagra–Ferrera–López-Mesas–Rangel 2007,
Thm 1). Then `supp u` lies within `d_{g_t}`-distance `1` of `supp g`, hence `d_t`-bounded by
`d_t ≤ d_{g_t}` (`edist_le_sliceEDist_regularPartSpacetime`). -/
def Thm1528SliceSmoothingWindowStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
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
        (t : R.times), (t : ℝ) ∈ Ioo a 0 → ∀ (g : R.flow.Slice t → ℝ) (Λ : ℝ), 0 < Λ →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (g p - g q) ≤ ENNReal.ofReal Λ *
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩
              ⟨⟨t, q⟩, hq⟩) →
        (∃ ρ : ℝ, ∀ (z z' : R.flow.Slice t),
          (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          (⟨t, z'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          g z ≠ 0 → g z' ≠ 0 → dist z z' ≤ ρ) →
        ∀ δ : ℝ, 0 < δ → ∃ u : R.flow.regularPart → ℝ,
          IsSliceSmoothWithGradientBound (R.flow.regularPartSpacetime hI hIn hc) t u
            (fun _ => Λ + δ) ∧
          (∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            |u ⟨⟨t, z⟩, hz⟩ - g z| ≤ δ) ∧
          ∃ ρ : ℝ, ∀ (z z' : R.flow.Slice t)
            (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
            (hz' : (⟨t, z'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            u ⟨⟨t, z⟩, hz⟩ ≠ 0 → u ⟨⟨t, z'⟩, hz'⟩ ≠ 0 → dist z z' ≤ ρ

/-- **(C-approx-w) over (CA-cut) and (CA-GW):** cut off to `g_k` (`Λ_k`-Lipschitz, `Λ_k → 1`),
smooth `g_k` with `δ_k = 1/(k+1)` to `u_k`; then `L_k = Λ_k + δ_k → 1`,
`|u_k| ≤ |g_k| + δ_k ≤ K + 1` and `|u_k - f| ≤ δ_k + |g_k - f| → 0` on `ℛ_t`. -/
theorem thm1528SmoothLipschitzApproxWindow_of_children {n Δ : ℕ}
    (hcut : Thm1528LipschitzCutoffWindowStatement.{u} E n Δ)
    (hsm : Thm1528SliceSmoothingWindowStatement.{u} E n Δ) :
    Thm1528SmoothLipschitzApproxWindowStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f K hfK hflip
  obtain ⟨g, Λ, hΛ, hΛpos, hgK, hglip, hgsupp, hgf⟩ :=
    hcut hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f K hfK hflip
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose u hu_smooth hu_close hu_supp using fun k =>
    hsm hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht (g k) (Λ k) (hΛpos k)
      (hglip k) (hgsupp k) (1 / ((k : ℝ) + 1)) (hδ k)
  refine ⟨u, fun k => Λ k + 1 / ((k : ℝ) + 1), ?_, fun k => add_pos (hΛpos k) (hδ k),
    hu_smooth, ?_, hu_supp, ?_⟩
  · simpa using hΛ.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro k z hz
    have h1 := hu_close k z hz
    have h2 := hgK k z hz
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc |u k ⟨⟨t, z⟩, hz⟩| = |(u k ⟨⟨t, z⟩, hz⟩ - g k z) + g k z| := by ring_nf
      _ ≤ |u k ⟨⟨t, z⟩, hz⟩ - g k z| + |g k z| := abs_add_le _ _
      _ ≤ K + 1 := by linarith
  · intro z hz
    have hdiff : Tendsto (fun k => u k ⟨⟨t, z⟩, hz⟩ - g k z) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => hu_close k z hz)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using hdiff.add (hgf z hz)

/-- The cutoff profile `h_k(s) = min 1 (max 0 (2 - s/(k+1)))`. -/
def thm1528CutoffProfile (k : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 (2 - s * (1 / ((k : ℝ) + 1))))

theorem thm1528CutoffProfile_nonneg (k : ℕ) (s : ℝ) : 0 ≤ thm1528CutoffProfile k s :=
  le_min zero_le_one (le_max_left _ _)

theorem thm1528CutoffProfile_le_one (k : ℕ) (s : ℝ) : thm1528CutoffProfile k s ≤ 1 :=
  min_le_left _ _

theorem thm1528CutoffProfile_lip (k : ℕ) (s s' : ℝ) :
    |thm1528CutoffProfile k s - thm1528CutoffProfile k s'| ≤ |s - s'| * (1 / ((k : ℝ) + 1)) := by
  have hc : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 (2 - s * (1 / ((k : ℝ) + 1)))) 1
    (max 0 (2 - s' * (1 / ((k : ℝ) + 1))))
  have h2 := abs_max_sub_max_le_max (0 : ℝ) (2 - s * (1 / ((k : ℝ) + 1))) 0
    (2 - s' * (1 / ((k : ℝ) + 1)))
  have h3 : |(2 - s * (1 / ((k : ℝ) + 1))) - (2 - s' * (1 / ((k : ℝ) + 1)))| =
      |s - s'| * (1 / ((k : ℝ) + 1)) := by
    rw [show (2 - s * (1 / ((k : ℝ) + 1))) - (2 - s' * (1 / ((k : ℝ) + 1))) =
      (s' - s) * (1 / ((k : ℝ) + 1)) by ring, abs_mul, abs_of_pos hc, abs_sub_comm]
  simp only [sub_self, abs_zero] at h1 h2
  unfold thm1528CutoffProfile
  refine h1.trans (max_le (by positivity) (h2.trans (max_le (by positivity) h3.le)))

theorem thm1528CutoffProfile_eq_zero {k : ℕ} {s : ℝ} (hs : 2 * ((k : ℝ) + 1) ≤ s) :
    thm1528CutoffProfile k s = 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have : 2 ≤ s * (1 / ((k : ℝ) + 1)) := by
    rw [mul_one_div, le_div_iff₀ hk]
    linarith
  unfold thm1528CutoffProfile
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem thm1528CutoffProfile_eq_one {k : ℕ} {s : ℝ} (hs : s ≤ (k : ℝ) + 1) :
    thm1528CutoffProfile k s = 1 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have : s * (1 / ((k : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one hk]
    exact hs
  unfold thm1528CutoffProfile
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- **(CA-cut), proved:** `g_k = f · h_k(d_t(x', ·))`, `Λ_k = 1 + K/(k+1)`. -/
theorem thm1528LipschitzCutoffWindow {n Δ : ℕ} :
    Thm1528LipschitzCutoffWindowStatement.{u} E n Δ := by
  intro _ _ _ _ _ Y Z _ φ R C _ a M _ _ hI hIn hc t _ f K hfK hflip
  classical
  by_cases hne : ∃ x : R.flow.Slice t, (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart
  swap
  · push Not at hne
    refine ⟨fun _ _ => 0, fun _ => 1, tendsto_const_nhds, fun _ => one_pos, ?_, ?_, ?_, ?_⟩
    · intro k z hz
      exact absurd hz (hne z)
    · intro k p q hp
      exact absurd hp (hne p)
    · intro k
      exact ⟨0, fun z _ hz => absurd hz (hne z)⟩
    · intro z hz
      exact absurd hz (hne z)
  obtain ⟨x', hx'⟩ := hne
  have hK : 0 ≤ K := (abs_nonneg _).trans (hfK x' hx')
  let c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  let g : ℕ → R.flow.Slice t → ℝ := fun k z => f z * thm1528CutoffProfile k (dist x' z)
  refine ⟨g, fun k => 1 + K * c k, ?_, fun k => by have := hc0 k; positivity, ?_, ?_, ?_, ?_⟩
  · have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K).const_add 1
    rw [mul_zero, add_zero] at h
    exact h
  · intro k z hz
    change |f z * thm1528CutoffProfile k (dist x' z)| ≤ K
    rw [abs_mul, abs_of_nonneg (thm1528CutoffProfile_nonneg _ _)]
    calc |f z| * thm1528CutoffProfile k (dist x' z) ≤ |f z| * 1 :=
          mul_le_mul_of_nonneg_left (thm1528CutoffProfile_le_one _ _) (abs_nonneg _)
      _ ≤ K := by rw [mul_one]; exact hfK z hz
  · intro k p q hp hq
    set D := (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩
      ⟨⟨t, q⟩, hq⟩ with hD
    have hΛ : 0 < 1 + K * c k := by have := hc0 k; positivity
    rcases eq_or_ne D ⊤ with htop | htop
    · rw [htop, ENNReal.mul_top (by simpa using hΛ)]
      exact le_top
    have hfd : f p - f q ≤ D.toReal := by
      have h := hflip p q hp hq
      rw [← hD, ← ENNReal.ofReal_toReal htop] at h
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
    have hdd : dist p q ≤ D.toReal := by
      have h := edist_le_sliceEDist_regularPartSpacetime hI hIn hc p q hp hq
      rw [← hD, ← ENNReal.ofReal_toReal htop, edist_dist] at h
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
    have hd0 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
    set hp' := thm1528CutoffProfile k (dist x' p)
    set hq' := thm1528CutoffProfile k (dist x' q)
    have h0p : 0 ≤ hp' := thm1528CutoffProfile_nonneg _ _
    have h1p : hp' ≤ 1 := thm1528CutoffProfile_le_one _ _
    have hlip : |hp' - hq'| ≤ D.toReal * c k := by
      refine (thm1528CutoffProfile_lip k _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hc0 k).le
      have h := abs_dist_sub_le p q x'
      rw [dist_comm p x', dist_comm q x'] at h
      exact h.trans hdd
    have hA : (f p - f q) * hp' ≤ D.toReal := by
      rcases le_total 0 (f p - f q) with h | h
      · nlinarith
      · nlinarith
    have hB : f q * (hp' - hq') ≤ K * (D.toReal * c k) := by
      calc f q * (hp' - hq') ≤ |f q * (hp' - hq')| := le_abs_self _
        _ = |f q| * |hp' - hq'| := abs_mul _ _
        _ ≤ K * (D.toReal * c k) :=
          mul_le_mul (hfK q hq) hlip (abs_nonneg _) hK
    have hreal : g k p - g k q ≤ (1 + K * c k) * D.toReal := by
      change f p * hp' - f q * hq' ≤ _
      nlinarith
    calc ENNReal.ofReal (g k p - g k q) ≤ ENNReal.ofReal ((1 + K * c k) * D.toReal) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (1 + K * c k) * D := by
          rw [ENNReal.ofReal_mul hΛ.le, ENNReal.ofReal_toReal htop]
  · intro k
    refine ⟨4 * ((k : ℝ) + 1), fun z z' _ _ hz hz' => ?_⟩
    have hlt : ∀ w : R.flow.Slice t, g k w ≠ 0 → dist x' w < 2 * ((k : ℝ) + 1) := by
      intro w hw
      by_contra hge
      push Not at hge
      exact hw (by change f w * _ = 0; rw [thm1528CutoffProfile_eq_zero hge, mul_zero])
    have h1 := hlt z hz
    have h2 := hlt z' hz'
    calc dist z z' ≤ dist z x' + dist x' z' := dist_triangle _ _ _
      _ = dist x' z + dist x' z' := by rw [dist_comm z x']
      _ ≤ 4 * ((k : ℝ) + 1) := by linarith
  · intro z _
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x' z)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk' : dist x' z ≤ (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    change f z = f z * thm1528CutoffProfile k (dist x' z)
    rw [thm1528CutoffProfile_eq_one hk', mul_one]

/-- **(C-approx-w) over (CA-GW) alone**, (CA-cut) being proved. -/
theorem thm1528SmoothLipschitzApproxWindow_of_smoothing {n Δ : ℕ}
    (hsm : Thm1528SliceSmoothingWindowStatement.{u} E n Δ) :
    Thm1528SmoothLipschitzApproxWindowStatement.{u} E n Δ :=
  thm1528SmoothLipschitzApproxWindow_of_children thm1528LipschitzCutoffWindow hsm

end RicciFlow.Bamler.Structure
