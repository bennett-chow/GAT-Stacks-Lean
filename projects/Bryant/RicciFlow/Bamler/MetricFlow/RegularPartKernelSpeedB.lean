/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBMass

/-!
# Lemma 9.19(b): an `H`-center of `x(t₁)` lies in the regular neighbourhood of `x`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`, TeX l.5193–5332), assertion (b): Proposition 9.16(b) with the constants
also depending on `n = dim x`, under the extra hypothesis "`𝒳` is intrinsic at time `t₁` or
Proposition 9.17(c) holds". Blueprint bp919, checkpoint CP4, nodes BB5 and H1 (and Z0 for
`n = 0`).

## Statement (chart form, corrections C2 and F2)

Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over a left-open interval
`I`, `r > 0`, `t₁ ≤ t₂` in `I`, and `x = φ_{t₂}(p) ∈ R_{t₂}` for a regular chart `φ` of
dimension `n` (C2), with `x(t₁) = φ_{t₁}(p)`, the closure of `B_{g'_{t₂}}(p, r)` compact and
`|Rm| ≤ r⁻²` on `P(p; r, -(t₂ - t₁))` (the chart form of "`P` is unscathed and `|Rm| ≤ r⁻²` on
`P`", blueprint §1.5). There are `c = c(H, n) > 0` and `C = C(H, n)` (finding F2: the small
constant depends on `n` too) such that, if `t₂ - t₁ ≤ c r²` and `x(t₁)` is an `H`-center of
`y ∈ X_{t₂}`, then `y = φ_{t₂}(q)` with `d_{g'_{t₂}}(p, q) < 0.99 r` (so `y ∈ P`) and
`d_{g'_{t₂}}(p, q) ≤ C √(t₂ - t₁)`, hence `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`.

## Main results

* `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_chartBallsAgreeAt` (core): under the extra
  hypothesis in chart form, chart balls agree at `t₁` around `p` up to radius `r/2`
  (`RegularChart.ChartBallsAgreeAt`; the proof uses it only at `t₁`, at radii `≤ r/4`).
* `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt` (alternative (i)): `𝒳`
  intrinsic at `t₁`.

The Proposition 9.17(c) alternative and the forms without any extra hypothesis are in
`RegularPartKernelSpeedBHeadline`.

## Proof

* `t₁ = t₂`: an `H`-center at the same time is the point itself.
* `n = 0` (node Z0, `RegularChart.slice_eq_of_dim_eq_zero`): at intrinsic times `s` of the chart
  the slice `X_s` is the single point `φ_s(p)` (a length space with an isolated point), so the
  `H`-centers of `y` at `s ↗ t₂` are `φ_s(p)`; they converge both to `(t₂, y)` and to `(t₂, x)`,
  so `y = x` (compact chart images are closed; `R₁` natural topology).
* `n ≥ 1`: `RegularChart.exists_riemannianEDistOf_lt_slice_eq_of_isHCenter` (BB1–BB4, module
  `RegularPartKernelSpeedBMass`) gives `y = φ_{t₂}(q)` with `d_{g'_{t₂}}(p, q) < r/16`. Then
  (BB5) Lemma 9.19(a) at `q` (radius `r/2`, `A = 1`) and the `H`-center bound give
  `d_{t₁}(x(t₁), φ_{t₁}(q)) ≤ (√H + C_a) √(t₂ - t₁) < r/4`; the agreement of chart balls at `t₁`
  turns this into `d_{g'_{t₁}}(p, q)`, and the distance distortion
  `B_{g'_{t₁}}(p, R/2) ⊆ B_{g'_{t₂}}(p, R)` (`2 n² r⁻² (t₂ - t₁) ≤ 1`) gives
  `d_{g'_{t₂}}(p, q) < 4 (√H + C_a) √(t₂ - t₁)`. This is the paper's final step with the repair
  F3(a): the agreement is used only on a ball of radius `r/4` around `x(t₁)` that is relatively
  compact in the chart.

**Unconditional.** Claim 9.19.1 has no unproved input: its pairing is the integration lead's
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47), fed by the chart-Lipschitz
barrier (IC-44). So the results here have no unproved hypothesis.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Dimension `0` (node Z0 for Lemma 9.19(b)).** Along a regular chart of dimension `0` of an
`H`-concentrated, almost always intrinsic metric flow over a left-open interval, every point of
`X_{t₂}` is `φ_{t₂}(p)`, if the chart contains an earlier time `t₁ < t₂`. At intrinsic chart
times `s ∈ (t₁, t₂)` the slice is the single point `φ_s(p)`, so the `H`-centers of `y` there are
`φ_s(p)`; as `s ↗ t₂` they converge to `(t₂, y)`, and they stay in the compact chart set
`φ({p} × [t₁, t₂])`, whose image is closed. -/
theorem RegularChart.slice_eq_of_dim_eq_zero (φ : F.RegularChart) (hdim : φ.dim = 0)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (p : φ.Carrier) {t₁ t₂ : I}
    (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times) (h₁₂ : t₁ < t₂) (y : F.Slice t₂) :
    φ.slice ⟨t₂, h₂⟩ p = y := by
  by_contra hne
  have hlt : (t₁ : ℝ) < t₂ := h₁₂
  obtain ⟨sq, hsq₂, hsqint, hsqlim⟩ :=
    hai.exists_seq_isIntrinsicAt_tendsto hI (t := t₂) ⟨t₁, t₁.2, hlt⟩
  have hsle : ∀ i, sq i ≤ t₂ := fun i => (hsq₂ i).le
  choose z hz using fun i => F.exists_isHCenter hH (sq i) t₂ (hsle i) y
  have hev₁ := φ.eventually_forall_slice_ne_of_isHCenter_of_subset_times (K := {p})
    isCompact_singleton (φ.ordConnected_times.out h₁ h₂)
    (fun _ q hq => by rw [mem_singleton_iff.1 hq]; exact hne) hsle hsqlim hz
  have hev₂ : ∀ᶠ i in atTop, (t₁ : ℝ) < sq i := hsqlim.eventually (lt_mem_nhds hlt)
  obtain ⟨i, hi₁, hi₂⟩ := (hev₁.and hev₂).exists
  have hsφ : (sq i : ℝ) ∈ φ.times := φ.ordConnected_times.out h₁ h₂ ⟨hi₂.le, (hsq₂ i).le⟩
  -- `X_s` is the single point `φ_s(p)`
  have hacc : IsLeftAccumulationTime I (sq i) := by
    obtain ⟨s', hs', hs's⟩ := hIl (sq i) (sq i).2
    exact isLeftAccumulationTime_of_ordConnected hI (sq i) ⟨⟨s', hs'⟩, hs's⟩
  have hopen : IsOpen ({φ.slice ⟨sq i, hsφ⟩ p} : Set (F.Slice (sq i))) := by
    have h := φ.isOpenMap_slice hsφ hacc {p}
      (RicciFlow.Geometry.isOpen_singleton_of_eq_zero hdim p)
    rwa [image_singleton] at h
  have hzx : z i = φ.slice ⟨sq i, hsφ⟩ p := by
    obtain ⟨γ, -⟩ := IsLengthSpace.exists_eLength_lt (hsqint i)
      (edist_lt_top (φ.slice ⟨sq i, hsφ⟩ p) (z i))
    have hsub := (isConnected_range γ.continuous).isPreconnected.subset_isClopen
      ⟨isClosed_singleton, hopen⟩ ⟨_, ⟨0, γ.source⟩, rfl⟩
    exact hsub ⟨1, γ.target⟩
  exact hi₁ ⟨hi₂.le, (hsq₂ i).le⟩ p rfl hzx.symm

/-- The metric-comparison smallness: if `t₂ - t₁ ≤ c r²` with `c ≤ 1 / (2 n²)`, `n ≥ 1`, then
`2 n² r⁻² (t₂ - t₁) ≤ 1`. -/
private theorem two_mul_sq_mul_inv_sq_mul_le_one {n T c r : ℝ} (hn : 1 ≤ n)
    (hr : 0 < r) (hT : T ≤ c * r ^ 2) (hc : c ≤ 1 / (2 * n ^ 2)) :
    2 * (n ^ 2 * (r ^ 2)⁻¹) * T ≤ 1 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have h2 : T ≤ r ^ 2 / (2 * n ^ 2) := by
    calc T ≤ c * r ^ 2 := hT
      _ ≤ 1 / (2 * n ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hc hr2.le
      _ = r ^ 2 / (2 * n ^ 2) := by ring
  rw [le_div_iff₀ (by positivity)] at h2
  rw [show 2 * (n ^ 2 * (r ^ 2)⁻¹) * T = 2 * (T * n ^ 2) / r ^ 2 by field_simp,
    div_le_one hr2]
  linarith

/-- **Lemma 9.19(b), core form** (Bamler, Inventiones 2023, `Lem_HK_regular_weak`, assertion (b),
TeX l.5193–5332; corrections C2 and F2), in the chart form of blueprint bp919, with the extra
hypothesis in chart form: chart balls agree at `t₁` around `p` up to radius `r/2`.
Lemma 9.19(b); unconditional (as Claim 9.19.1 and Lemma 9.19(a) are).

For `n` and `H` there are `c = c(H, n) > 0` and `C = C(H, n) > 0` with the following property.
Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over a left-open interval `I`
and `φ` a regular chart of dimension `n`. Let `t₁ ≤ t₂` be times of `I` in the chart interval,
`r > 0` with `t₂ - t₁ ≤ c r²`, the closure of `B_{g'_{t₂}}(p, r)` compact, `|Rm| ≤ r⁻²` on
`P(p; r, -(t₂ - t₁))`, and let chart balls agree at `t₁` around `p` up to radius `r/2`. If
`x(t₁) = φ_{t₁}(p)` is an `H`-center of `y ∈ X_{t₂}`, then `y = φ_{t₂}(q)` with
`d_{g'_{t₂}}(p, q) < 0.99 r` and `d_{t₂}(φ_{t₂}(p), y) ≤ d_{g'_{t₂}}(p, q) ≤ C √(t₂ - t₁)`. -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_chartBallsAgreeAt (n : ℕ)
    (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        φ.ChartBallsAgreeAt p t₁ (r / 2) →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  -- the degenerate cases `t₁ = t₂` and `q = p`
  have hpq : ∀ {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) (p : φ.Carrier)
      (t₂ : I) (h₂ : (t₂ : ℝ) ∈ φ.times) (r C T : ℝ), 0 < r → 0 ≤ C * Real.sqrt T →
      riemannianEDistOf (φ.metric t₂) p p < ENNReal.ofReal (99 / 100 * r) ∧
        riemannianEDistOf (φ.metric t₂) p p ≤ ENNReal.ofReal (C * Real.sqrt T) ∧
        edist (φ.slice ⟨t₂, h₂⟩ p) (φ.slice ⟨t₂, h₂⟩ p) ≤ ENNReal.ofReal (C * Real.sqrt T) := by
    intro I F φ p t₂ h₂ r C T hr _
    rw [riemannianEDistOf_self, edist_self]
    exact ⟨ENNReal.ofReal_pos.2 (by positivity), zero_le, zero_le⟩
  by_cases hn : n = 0
  · -- `n = 0` (Z0)
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro I F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ r hr _ _ _ _ y hy
    rcases eq_or_lt_of_le h₁₂ with h | hlt
    · subst h
      obtain rfl := (F.isHCenter_same_time_iff H t₁ y _).1 hy
      exact ⟨p, rfl, hpq φ p t₁ h₂ r 1 ((t₁ : ℝ) - t₁) hr (by positivity)⟩
    · have hyx := φ.slice_eq_of_dim_eq_zero (hdim.trans hn) hI hIl hH hai p h₁ h₂ hlt y
      exact ⟨p, hyx, by rw [← hyx]; exact hpq φ p t₂ h₂ r 1 _ hr (by positivity)⟩
  -- `n ≥ 1`: the constants
  obtain ⟨cB, hcB, hBB⟩ :=
    RegularChart.exists_riemannianEDistOf_lt_slice_eq_of_isHCenter.{u} n hn H
  obtain ⟨Ca, hCa, hW⟩ := RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt.{u}
    n H 1
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt H + Ca := ⟨_, rfl⟩
  have hC₁ : 0 < C₁ := hC₁def ▸ by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (min cB (1 / (2 * (n : ℝ) ^ 2)))
      (1 / (64 * (C₁ + 1) ^ 2)) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcdef]
    exact lt_min (lt_min hcB (by positivity)) (by positivity)
  have hc_B : c ≤ cB := hcdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc_n : c ≤ 1 / (2 * (n : ℝ) ^ 2) := hcdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc_C : c ≤ 1 / (64 * (C₁ + 1) ^ 2) := hcdef ▸ min_le_right _ _
  refine ⟨c, 4 * C₁, hcpos, by positivity, ?_⟩
  intro I F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv hagree y hy
  rcases eq_or_lt_of_le h₁₂ with h | hlt
  · subst h
    obtain rfl := (F.isHCenter_same_time_iff H t₁ y _).1 hy
    exact ⟨p, rfl, hpq φ p t₁ h₂ r (4 * C₁) ((t₁ : ℝ) - t₁) hr (by positivity)⟩
  subst hdim
  have : LocallyCompactSpace φ.Carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡 φ.dim)
  have hlt' : (t₁ : ℝ) < t₂ := hlt
  have hTpos : 0 < (t₂ : ℝ) - t₁ := sub_pos.2 hlt'
  -- BB1–BB4: `y = φ_{t₂}(q)` with `d_{g'_{t₂}}(p, q) < r/16`
  obtain ⟨q, hpq16, rfl⟩ := hBB F hI hH hai φ rfl p t₁ t₂ h₁ h₂ hlt hr (hT.trans
    (mul_le_mul_of_nonneg_right hc_B (by positivity))) hcpt hcurv hagree y hy
  -- the smallness of `√(t₂ - t₁)`
  have hsq : C₁ * Real.sqrt ((t₂ : ℝ) - t₁) ≤ r / 8 := by
    have h1 : Real.sqrt ((t₂ : ℝ) - t₁) ≤ r / (8 * (C₁ + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc (t₂ : ℝ) - t₁ ≤ c * r ^ 2 := hT
        _ ≤ 1 / (64 * (C₁ + 1) ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hc_C (by positivity)
        _ = (r / (8 * (C₁ + 1))) ^ 2 := by field_simp; ring
    calc C₁ * Real.sqrt ((t₂ : ℝ) - t₁) ≤ C₁ * (r / (8 * (C₁ + 1))) :=
          mul_le_mul_of_nonneg_left h1 hC₁.le
      _ ≤ r / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hsqpos : 0 < C₁ * Real.sqrt ((t₂ : ℝ) - t₁) := mul_pos hC₁ (Real.sqrt_pos.2 hTpos)
  -- the curvature bound on `[t₁, t₂] × B_{g'_{t₂}}(p, r)`
  have hcurv' : ∀ σ ∈ Icc (t₁ : ℝ) t₂, ∀ z ∈ riemannianBallOf (φ.metric t₂) p r,
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric σ) z ≤ (r ^ 2)⁻¹ := by
    intro σ hσ z hz
    refine hcurv (σ, z) ⟨?_, hz⟩
    rw [show (t₂ : ℝ) + -((t₂ : ℝ) - t₁) = t₁ by ring, uIcc_of_ge hlt'.le]
    exact hσ
  have hQ : 2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) : ℝ) ^ 2 * (r ^ 2)⁻¹) *
      ((t₂ : ℝ) - t₁) ≤ 1 := by
    rw [finrank_euclideanSpace_fin]
    exact two_mul_sq_mul_inv_sq_mul_le_one hn1 hr hT hc_n
  have hdist : ∀ R, 0 ≤ R → R ≤ r → riemannianBallOf (φ.metric t₁) p (R / 2) ⊆
      riemannianBallOf (φ.metric t₂) p R := fun R hR0 hRr =>
    RicciFlow.Geometry.ChartCutoff.riemannianBallOf_half_subset_of_curvDerivNorm_le φ.metric
      φ.isRicciFlowOn hlt' (φ.ordConnected_times.out h₁ h₂) (right_mem_Icc.2 hlt'.le)
      (left_mem_Icc.2 hlt'.le) p hR0 hQ fun z hz σ hσ => hcurv' σ hσ z
        ((riemannianBallOf_mono _ _ hRr) hz)
  -- Lemma 9.19(a) at `q` and the `H`-center bound: `d_{t₁}(x(t₁), φ_{t₁}(q)) ≤ C₁ √(t₂ - t₁)`
  have hqball : ∀ z, riemannianEDistOf (φ.metric t₂) q z < ENNReal.ofReal (r / 2) →
      riemannianEDistOf (φ.metric t₂) p z < ENNReal.ofReal r := by
    intro z hz
    calc riemannianEDistOf (φ.metric t₂) p z
        ≤ riemannianEDistOf (φ.metric t₂) p q + riemannianEDistOf (φ.metric t₂) q z :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (r / 16) + ENNReal.ofReal (r / 2) := ENNReal.add_lt_add hpq16 hz
      _ = ENNReal.ofReal (r / 16 + r / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
  have hWq := hW F hI hIl hH hai φ rfl q t₁ t₂ h₁ h₂ h₁₂ (r := r / 2) (by positivity)
    (by nlinarith [hT, mul_le_mul_of_nonneg_right (hc_C.trans (show 1 / (64 * (C₁ + 1) ^ 2) ≤
      1 / 4 by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)) (sq_nonneg r)])
    (hcpt.of_isClosed_subset isClosed_closure (closure_mono fun z hz => hqball z hz))
    (fun z hz => (hcurv z ⟨hz.1, hqball _ hz.2⟩).trans
      (inv_anti₀ (by positivity) (by nlinarith)))
  have hWp := F.wassersteinOnePrimal_le_of_isHCenter t₁ t₂ h₁₂ hy
  have hd₁ : edist (φ.slice ⟨t₁, h₁⟩ p) (φ.slice ⟨t₁, h₁⟩ q) ≤
      ENNReal.ofReal (C₁ * Real.sqrt ((t₂ : ℝ) - t₁)) := by
    rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
    refine (wassersteinOnePrimal_triangle _
      (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ q)) _).trans ?_
    rw [wassersteinOnePrimal_comm (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ q))]
    refine (add_le_add hWp hWq).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity), hC₁def,
      Real.sqrt_mul (NNReal.coe_nonneg H), add_mul]
  -- the agreement of chart balls at `t₁` (radius `r/4`): `d_{g'_{t₁}}(p, q) ≤ C₁ √(t₂ - t₁)`
  have hball₁ : riemannianBallOf (φ.metric t₁) p (r / 4) ⊆
      closure {z | riemannianEDistOf (φ.metric t₂) p z < ENNReal.ofReal r} := fun z hz =>
    subset_closure (riemannianBallOf_mono _ _ (by linarith)
      (hdist (r / 2) (by positivity) (by linarith) (by rwa [show r / 2 / 2 = r / 4 by ring])))
  obtain ⟨q', hq'q, hdq'⟩ := hagree h₁ (r / 4) (by linarith) ⟨_, hcpt, hball₁⟩
    (φ.slice ⟨t₁, h₁⟩ q) (hd₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by linarith)))
  obtain rfl := φ.injective_slice _ hq'q
  -- the distance distortion `t₁ → t₂`: `d_{g'_{t₂}}(p, q) < 4 C₁ √(t₂ - t₁)`
  have hq₂ : riemannianEDistOf (φ.metric t₂) p q' <
      ENNReal.ofReal (4 * C₁ * Real.sqrt ((t₂ : ℝ) - t₁)) := by
    refine hdist (4 * C₁ * Real.sqrt ((t₂ : ℝ) - t₁)) (by positivity) (by linarith) ?_
    change riemannianEDistOf (φ.metric t₁) p q' <
      ENNReal.ofReal (4 * C₁ * Real.sqrt ((t₂ : ℝ) - t₁) / 2)
    rw [hdq']
    exact hd₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  refine ⟨q', rfl, hq₂.trans_le (ENNReal.ofReal_le_ofReal (by linarith)), hq₂.le,
    (φ.edist_slice_le_riemannianEDistOf _ p q').trans hq₂.le⟩

/-- **Lemma 9.19(b), alternative (i): `𝒳` intrinsic at `t₁`** (Bamler, Inventiones 2023,
`Lem_HK_regular_weak`, assertion (b), TeX l.5193–5332; corrections C2 and F2), in chart form.
Lemma 9.19(b); unconditional (as Claim 9.19.1 and Lemma 9.19(a) are).

The constants are those of `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_chartBallsAgreeAt`:
`c = c(H, n) > 0`, `C = C(H, n) > 0`. If `𝒳` is intrinsic at `t₁`, chart balls agree at `t₁`
around every point (`RegularChart.chartBallsAgreeAt_of_isIntrinsicAt`; `t₁` is a
left-accumulation time of the left-open interval `I`). -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt (n : ℕ) (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        F.IsIntrinsicAt t₁ →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hcore⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_chartBallsAgreeAt.{u} n H
  refine ⟨c, C, hc, hC, ?_⟩
  intro I F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv hint
  have hacc : IsLeftAccumulationTime I t₁ := by
    obtain ⟨s, hs, hst⟩ := hIl t₁ t₁.2
    exact isLeftAccumulationTime_of_ordConnected hI t₁ ⟨⟨s, hs⟩, hst⟩
  exact hcore F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ hr hT hcpt hcurv
    (φ.chartBallsAgreeAt_of_isIntrinsicAt hacc hint p (r / 2))

end Bamler.MetricFlow

end
