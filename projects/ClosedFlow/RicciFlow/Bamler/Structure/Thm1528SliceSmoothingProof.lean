/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528TimewiseApproxLeaves

/-! # Theorem 15.28(c): (CA-GW) smoothing on `(ℛ_t, g_t)`, split (job J765)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.28(c), l.5025
("apply a smoothing procedure"). The node is `Thm1528SliceSmoothingWindowStatement`
(`Thm1528TimewiseApproxLeaves.lean`). It is closed here over three children:

* (GW-core) `Thm1528SliceSmoothingCoreStatement`: Greene–Wu smoothing on `(ℛ_t, g_t)` without
  support control (`|u - g| ≤ δ`, `|∇u| ≤ Λ + δ`).
* (GW-comp) `SliceSmoothPostCompStatement`: post-composition with a smooth `ψ : ℝ → ℝ` with
  `|ψ'| ≤ 1` keeps slice smoothness and the gradient bound (chain rule).
* (GW-ψ) `RealFlatteningStatement`, proved here (`realFlattening`): for `a > 0` a smooth `ψ`
  with `|ψ'| ≤ 1`, `ψ = 0` on `[-a, a]` and `|ψ(s) - s| ≤ 2a`. So the node rests on (GW-core)
  and (GW-comp) only (`thm1528SliceSmoothingWindow_of_core`).

Glue `thm1528SliceSmoothingWindow_of_children`: smooth `g` to `u₀` with accuracy `δ/4`, then take
`u = ψ ∘ u₀` with `a = δ/4`. Where `u ≠ 0` we have `|u₀| > δ/4`, hence `g ≠ 0`; so the support
of `u` in `ℛ_t` lies in that of `g`, and is `d_t`-bounded with the same bound.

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

/-- **Child (GW-ψ): a smooth flattening of the identity near `0`** (about 40–60 lines). For
`a > 0` there is a smooth `ψ : ℝ → ℝ` with `|ψ'| ≤ 1`, `ψ = 0` on `[-a, a]` and
`|ψ(s) - s| ≤ 2a`.
*Why true:* take a smooth `χ` with `0 ≤ χ ≤ 1`, `χ = 0` on `[-a, a]` and `χ = 1` off
`(-2a, 2a)` (e.g. `Real.smoothTransition ((|s| - a) / a)`, smooth since it vanishes near `0`),
and `ψ(s) = ∫₀ˢ χ`. Then `ψ' = χ`, `ψ = 0` on `[-a, a]` and
`|ψ(s) - s| = |∫₀ˢ (χ - 1)| ≤ 2a`. -/
def RealFlatteningStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, |deriv ψ s| ≤ 1) ∧
    (∀ s, |s| ≤ a → ψ s = 0) ∧ ∀ s, |ψ s - s| ≤ 2 * a

/-- **Child (GW-comp): post-composition keeps slice smoothness and the gradient bound** (about
40–80 lines). If `w` is smooth on the time-`t` slice with `|∇w|_{g_t} ≤ G` and `ψ : ℝ → ℝ` is
smooth with `|ψ'| ≤ 1`, then so is `ψ ∘ w` with the same bound.
*Why true:* in each atlas chart `φ` at time `t`, `y ↦ ψ (w (φ (y, t)))` is smooth (composition
of smooth maps), and by the chain rule `d(ψ ∘ v) = ψ'(v) dv`, so
`|∇(ψ ∘ v)|² = ψ'(v)² |∇v|² ≤ |∇v|²` (`funDerivNorm_one`, `gradNormSq` quadratic in `dv`). -/
def SliceSmoothPostCompStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (t : ℝ)
    (w G : 𝓜 → ℝ) (ψ : ℝ → ℝ), IsSliceSmoothWithGradientBound 𝓢 t w G →
    ContDiff ℝ ∞ ψ → (∀ s, |deriv ψ s| ≤ 1) →
    IsSliceSmoothWithGradientBound 𝓢 t (fun z => ψ (w z)) G

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (GW-core): Greene–Wu smoothing on `(ℛ_t, g_t)`, without support control** (l.5025;
about 150–250 lines). In the window setting, a function `g` on `X_t` that is `Λ`-Lipschitz for
`d_{g_t}` on `ℛ_t` (`0 < Λ`) is, for every `δ > 0`, uniformly `δ`-close on `ℛ_t` to a function
`u` of the regular part that is smooth on the slice `ℛ_t` with `|∇u|_{g_t} ≤ Λ + δ`.
*Why true:* `d_{g_t}` (`sliceEDist`, the chain distance of chart-slice distances) is at most the
chart distance on each chart, so on every chart slice `g` is `Λ`-Lipschitz for the chart metric;
`ℛ_t ⊆ X_t` is metrizable by `d_t`, hence paracompact. Local mollifications in chart balls
(`exists_local_contMDiff_approximation_of_lipschitz`, `LocalLipschitzApproximation.lean`) glued by
a smooth partition of unity of `ℛ_t` with errors `≤ δ` (as in
`exists_contMDiff_approximation_of_lipschitz`, `LipschitzApproximation.lean`; Greene–Wu 1979,
Azagra–Ferrera–López-Mesas–Rangel 2007, Thm 1) give `u`; chart compatibility (isometric
transitions) makes the gradient bound chart-independent. -/
def Thm1528SliceSmoothingCoreStatement (n Δ : ℕ) : Prop :=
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
        ∀ δ : ℝ, 0 < δ → ∃ u : R.flow.regularPart → ℝ,
          IsSliceSmoothWithGradientBound (R.flow.regularPartSpacetime hI hIn hc) t u
            (fun _ => Λ + δ) ∧
          ∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            |u ⟨⟨t, z⟩, hz⟩ - g z| ≤ δ

/-- A slice gradient bound can be raised pointwise. -/
theorem IsSliceSmoothWithGradientBound.mono {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlowSpacetime I 𝓜} {t : ℝ} {w G G' : 𝓜 → ℝ}
    (h : IsSliceSmoothWithGradientBound 𝓢 t w G) (hG : ∀ z, G z ≤ G' z) :
    IsSliceSmoothWithGradientBound 𝓢 t w G' := fun φ hφ ht =>
  ⟨(h φ hφ ht).1, fun y => ((h φ hφ ht).2 y).trans (hG _)⟩

/-- **(CA-GW) over (GW-core), (GW-comp) and (GW-ψ).** Smooth `g` to `u₀` with accuracy `δ/4`
and take `u = ψ ∘ u₀` with `ψ = 0` on `[-δ/4, δ/4]`: then `|u - g| ≤ δ/2 + δ/4`,
`|∇u| ≤ Λ + δ/4`, and `u ≠ 0` forces `|u₀| > δ/4`, hence `g ≠ 0`. -/
theorem thm1528SliceSmoothingWindow_of_children {n Δ : ℕ}
    (hcore : Thm1528SliceSmoothingCoreStatement.{u} E n Δ)
    (hcomp : SliceSmoothPostCompStatement.{u}) (hflat : RealFlatteningStatement) :
    Thm1528SliceSmoothingWindowStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht g Λ hΛ hglip hgsupp δ hδ
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨u₀, hu₀s, hu₀c⟩ :=
    hcore hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht g Λ hΛ hglip (δ / 4) hδ4
  obtain ⟨ψ, hψs, hψd, hψ0, hψc⟩ := hflat (δ / 4) hδ4
  obtain ⟨ρ, hρ⟩ := hgsupp
  have hne : ∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
      ψ (u₀ ⟨⟨t, z⟩, hz⟩) ≠ 0 → g z ≠ 0 := by
    intro z hz hψne hg0
    apply hψne
    apply hψ0
    simpa [hg0] using hu₀c z hz
  refine ⟨fun z => ψ (u₀ z), ?_, ?_, ρ, ?_⟩
  · exact (hcomp _ _ _ _ ψ hu₀s hψs hψd).mono fun _ => by linarith
  · intro z hz
    have h1 := hψc (u₀ ⟨⟨t, z⟩, hz⟩)
    have h2 := hu₀c z hz
    calc |ψ (u₀ ⟨⟨t, z⟩, hz⟩) - g z|
        = |(ψ (u₀ ⟨⟨t, z⟩, hz⟩) - u₀ ⟨⟨t, z⟩, hz⟩) + (u₀ ⟨⟨t, z⟩, hz⟩ - g z)| := by ring_nf
      _ ≤ |ψ (u₀ ⟨⟨t, z⟩, hz⟩) - u₀ ⟨⟨t, z⟩, hz⟩| + |u₀ ⟨⟨t, z⟩, hz⟩ - g z| := abs_add_le _ _
      _ ≤ δ := by linarith
  · intro z z' hz hz' hu hu'
    exact hρ z z' hz hz' (hne z hz hu) (hne z' hz' hu')

/-- **(GW-ψ) proved:** `ψ(s) = s - ∫₀ˢ b` for the bump `b` (`1` on `[-a, a]`, `0` off
`(-2a, 2a)`, `0 ≤ b ≤ 1`). -/
theorem realFlattening : RealFlatteningStatement := by
  intro a ha
  let b : ContDiffBump (0 : ℝ) := ⟨a, 2 * a, ha, by linarith⟩
  have hbc : Continuous b := b.continuous
  have hb1 : ∀ x, ‖(b : ℝ → ℝ) x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  have hF : ∀ s, HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, b x) (b s) s := fun s =>
    (hbc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hFd : deriv (fun u => ∫ x in (0 : ℝ)..u, b x) = b := funext fun s => (hF s).deriv
  have hFs : ContDiff ℝ ∞ (fun u => ∫ x in (0 : ℝ)..u, b x) :=
    contDiff_infty_iff_deriv.2 ⟨fun s => (hF s).differentiableAt, by rw [hFd]; exact b.contDiff⟩
  have hint : ∀ c d : ℝ, IntervalIntegrable b volume c d := fun c d =>
    hbc.intervalIntegrable c d
  have hsmall : ∀ s, |s| ≤ 2 * a → |∫ x in (0 : ℝ)..s, b x| ≤ 2 * a := fun s hs => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := (b : ℝ → ℝ)) (C := 1) (fun x _ => hb1 x)
    rw [Real.norm_eq_abs, sub_zero, one_mul] at this
    linarith
  refine ⟨fun s => s - ∫ x in (0 : ℝ)..s, b x, contDiff_id.sub hFs, ?_, ?_, ?_⟩
  · intro s
    have hd : HasDerivAt (fun s => s - ∫ x in (0 : ℝ)..s, b x) (1 - b s) s :=
      (hasDerivAt_id s).sub (hF s)
    rw [hd.deriv, abs_le]
    constructor <;> linarith [b.nonneg (x := s), b.le_one (x := s)]
  · intro s hs
    have hEq : EqOn (b : ℝ → ℝ) (fun _ => (1 : ℝ)) (uIcc 0 s) := by
      intro x hx
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      rcases le_total 0 s with h | h
      · rw [uIcc_of_le h] at hx
        rw [abs_of_nonneg hx.1]
        exact hx.2.trans (le_abs_self s |>.trans hs)
      · rw [uIcc_of_ge h] at hx
        rw [abs_of_nonpos hx.2]
        have := neg_abs_le s
        linarith [hx.1]
    change s - ∫ x in (0 : ℝ)..s, b x = 0
    rw [intervalIntegral.integral_congr hEq]
    simp
  · intro s
    change |s - (∫ x in (0 : ℝ)..s, b x) - s| ≤ 2 * a
    rw [show s - (∫ x in (0 : ℝ)..s, b x) - s = -∫ x in (0 : ℝ)..s, b x by ring, abs_neg]
    by_cases hs : |s| ≤ 2 * a
    · exact hsmall s hs
    rw [not_le, lt_abs] at hs
    rcases hs with hs | hs
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 * a)) (hint _ s)]
      have hz : ∫ x in (2 * a)..s, b x = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
        intro x hx
        rw [uIcc_of_le hs.le] at hx
        refine b.zero_of_le_dist ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hx.1])]
        exact hx.1
      rw [hz, add_zero]
      exact hsmall _ (by rw [abs_of_nonneg (by linarith)])
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (-(2 * a))) (hint _ s)]
      have hz : ∫ x in (-(2 * a))..s, b x = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
        intro x hx
        rw [uIcc_of_ge (by linarith)] at hx
        refine b.zero_of_le_dist ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith [hx.2])]
        linarith [hx.2]
      rw [hz, add_zero]
      exact hsmall _ (by rw [abs_neg, abs_of_nonneg (by linarith)])

/-- **(CA-GW) over (GW-core) and (GW-comp)**, with (GW-ψ) proved (`realFlattening`). -/
theorem thm1528SliceSmoothingWindow_of_core {n Δ : ℕ}
    (hcore : Thm1528SliceSmoothingCoreStatement.{u} E n Δ)
    (hcomp : SliceSmoothPostCompStatement.{u}) :
    Thm1528SliceSmoothingWindowStatement.{u} E n Δ :=
  thm1528SliceSmoothingWindow_of_children hcore hcomp realFlattening

end RicciFlow.Bamler.Structure
