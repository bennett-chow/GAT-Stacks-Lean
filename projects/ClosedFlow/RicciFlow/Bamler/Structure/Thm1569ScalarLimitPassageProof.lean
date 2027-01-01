/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ScalarProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Theorem 15.69, (Sc-2): passage of the scalar identity to the limit, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), (`eq_soliton_eq_limit_2`, l.5586), proof second
paragraph, "Passing these properties to the limit" (l.5612–5613), with Bamler II
(arXiv:2008.09298v2) Thm 9.31 (smooth convergence on `ℛ`) and Thm 9.12(f)
(`dν_{x₀;s} = K(x₀; ·) dg_s` on `ℛ_s`).

`Thm1569ScalarLimitPassageStatement` (`Thm1569ScalarProof.lean:99`, frozen) is closed here
(`thm1569ScalarLimitPassage_of_fatou`) over

* (Sc-2a) `Thm1569ScalarChartFatouStatement`: on every regular chart slice `c(·, s)`, `s < 0`,
  `∫ |τ(2Δf - |∇f|² + R) + f - n - W| K(x₀; ·) dg_s = 0`;

and (Sc-2b), proved here: the integrand is continuous (`K(x₀; ·)` is smooth on the chart slice,
`contMDiffOn_regularPartHeatKernel`, hence so are `f = -log K - (n/2) log(4πτ)` and the bracket,
`perelmanDifferentialBracket_contMDiff`), `K(x₀; ·) > 0` on `ℛ`
(`MetricFlowPair.regularPartHeatKernel_pos`), and `vol_{g_s}` charges nonempty open sets
(`riemannianVolumeMeasure_isOpenPosMeasure`), so the bracket is `W` everywhere on the slice.

(Sc-2a) is closed in turn (`thm1569ScalarChartFatou_of_pullback`) by Fatou's lemma with a
comparison family, the structure of J527/J529's `box218ChartRowSliceFatou_of_pullback`, over

* (Sc-2a1) `Thm1569ScalarChartPullbackStatement`: the pull-back comparison family of
  Theorem 9.31 on a chart slice, for the scalar defect.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## The chart slice objects -/

section Chart

variable {I : Set ℝ}

/-- **The kernel on a chart slice**: `p ↦ K(x₀; c(p, s))`. -/
def thm1569ChartKernel (F : MetricFlow.{u} I) (x₀ : F.SpaceTime) (c : F.RegularChart) {s : ℝ}
    (hs : s ∈ c.times) (p : c.Carrier) : ℝ :=
  F.regularPartHeatKernel x₀ (c.toSpaceTime (p, ⟨s, hs⟩))

/-- **The scalar defect on a chart slice**: `|τ(2Δf - |∇f|² + R) + f - n - W|` at `c(p, s)`,
`τ = 𝔱(x₀) - s`, `f = thm1569Potential`; its vanishing is `Thm1569ScalarEq`. -/
def thm1569ChartScalarDefect (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) (W : ℝ)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times) (p : c.Carrier) : ℝ :=
  |perelmanDifferentialBracket (c.metric s) ((x₀.time : ℝ) - s)
      (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs⟩))) p - W|

/-- `K(x₀; ·)` is smooth on a chart slice at a relatively open chart time `s < 𝔱(x₀)`
(Bamler II Thm 9.12(f), `contMDiffOn_regularPartHeatKernel`). -/
theorem thm1569ChartKernel_contMDiff {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x₀ : F.SpaceTime) (c : F.RegularChart) {s : ℝ}
    (hs : s ∈ c.openTimes) (hsx : s < x₀.time) :
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (thm1569ChartKernel F x₀ c hs.1) := by
  have h := (contMDiffOn_regularPartHeatKernel hI hIl c x₀).comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id :
      ContMDiff (𝓡 c.dim) (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞ fun p : c.Carrier => (s, p))
    (fun p => ⟨⟨hs, hsx⟩, mem_univ _⟩)
  have heq : thm1569ChartKernel F x₀ c hs.1 =
      (fun q : ℝ × c.Carrier => c.chartValue (F.regularPartHeatKernel x₀) q.1 q.2) ∘
        fun p : c.Carrier => (s, p) := by
    funext p
    simp only [Function.comp_apply, c.chartValue_of_mem _ hs.1]
    rfl
  rw [heq]
  exact h

/-- `K(x₀; ·) > 0` on a chart slice of a metric flow pair at a relatively open chart time
`s < 𝔱(x₀)` (full support of the pair's conjugate flow). -/
theorem thm1569ChartKernel_pos {I₀ : Set ℝ} (P : MetricFlowPair.{u} I₀)
    (hI : P.times.OrdConnected) (hIl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t)
    (x₀ : P.flow.SpaceTime) (c : P.flow.RegularChart) {s : ℝ} (hs : s ∈ c.openTimes)
    (hsx : s < x₀.time) (p : c.Carrier) : 0 < thm1569ChartKernel P.flow x₀ c hs.1 p :=
  P.regularPartHeatKernel_pos hI hIl (c.isRegularPoint (p, ⟨s, hs.1⟩) hs.2) hsx

/-- The potential `f = -log K(x₀; ·) - (n/2) log(4πτ)` is smooth on a chart slice where the
kernel is smooth and positive. -/
theorem thm1569ChartPotential_contMDiff {F : MetricFlow.{u} I} {n : ℕ} {x₀ : F.SpaceTime}
    {c : F.RegularChart} {s : ℝ} (hs : s ∈ c.times)
    (hK : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (thm1569ChartKernel F x₀ c hs))
    (hpos : ∀ p, 0 < thm1569ChartKernel F x₀ c hs p) :
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs⟩))) := by
  have hlog : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      fun q => Real.log (thm1569ChartKernel F x₀ c hs q) := fun q =>
    (Real.contDiffAt_log.2 (hpos q).ne').comp_contMDiffAt (hK q)
  exact hlog.neg.sub (contMDiff_const : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
    fun _ : c.Carrier => (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - s)))

end Chart

/-! ## (Sc-2b), generic part -/

/-- **A continuous nonnegative function with zero integral vanishes** against a measure charging
nonempty open sets. -/
theorem eq_zero_of_continuous_of_lintegral_ofReal_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {G : X → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x)
    (h0 : ∫⁻ x, ENNReal.ofReal (G x) ∂μ = 0) (x : X) : G x = 0 := by
  have hc : Continuous fun x => ENNReal.ofReal (G x) := ENNReal.continuous_ofReal.comp hG
  have hae : (fun x => ENNReal.ofReal (G x)) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' hc.measurable.aemeasurable).1 h0
  have h := congrFun ((hc.ae_eq_iff_eq μ continuous_zero).1 hae) x
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h) (hG0 x)

/-! ## Children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(Sc-2a) Chart Fatou.** If the row slice defects tend to `0` at every scale, then on every
regular chart slice `c(·, s)`, `s` a relatively open chart time `< 0`,
`∫ |τ(2Δf - |∇f|² + R) + f - n - W| K(x₀; ·) dg_s = 0`, `τ = -s`.
*Source:* proof of Theorem 15.69, second paragraph (l.5612–5613). *Why true:* Fatou with the
comparison family (Sc-2a1); see `thm1569ScalarChartFatou_of_pullback`. -/
def Thm1569ScalarChartFatouStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ,
        (∀ τ₀ : ℝ, 0 < τ₀ →
          Tendsto (fun k => thm1569RowScalarDefectL1 (Z (φ k)) W τ₀) atTop (𝓝 0)) →
        ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < 0 →
          ∫⁻ p, ENNReal.ofReal
              (thm1569ChartScalarDefect R.flow (Module.finrank ℝ E) x₀ W c hs.1 p *
                thm1569ChartKernel R.flow x₀ c hs.1 p)
            ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) = 0

variable (E) in
/-- **(Sc-2a1) The pull-back comparison family of Theorem 9.31 on a chart slice, scalar defect.**
For a regular chart `c` of the limit and a relatively open chart time `s < 0`, there are
`vol_{g_s}`-a.e.-measurable `Hₖ ≥ 0` on the chart manifold with
`|bracket_∞ - W| K(x₀; ·) ≤ liminf Hₖ` a.e. and, eventually, `∫ Hₖ dg_s ≤` the row slice
defect `∫ |τ₀(2Δfₖ - |∇fₖ|² + R) + fₖ - n - W| dν^k_{T_k - τ₀}` at `τ₀ = -s`.

*Source:* Bamler II (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31
(`Thm_smooth_convergence`, l.5430–5445, (a)), here through the proved
`limitRowSmoothConvergenceAlong'` along `φ` on a window `(a, 0) ∋ s` (`Thm1569WindowSetting`);
`ℛ ⊆ ℛ*` (`Cor_RRstar_RR`, l.5264, via CSR(n,1)); Thm 9.12(f) for `ν_{x₀;s} = K(x₀; ·) dg_s`.

*Why true.* Take the slice charts `ψₖ ∘ c(·, s)` of Thm 9.31(A) on the exhaustion `Uₖ` and
`Hₖ = 1_{Uₖ} · |bracketₖ ∘ ψₖ - W| · (vₖ ∘ ψₖ) · Jₖ`, `Jₖ = dvol(ψₖ^* gₖ)/dvol(g_s)`, `0` off
`Uₖ`. Every point lies in `Uₖ` eventually; `ψₖ^* gₖ → g_s` and `vₖ ∘ ψₖ → v^∞ = K(x₀; ·)` in
`C^∞_loc` (`R.conjugate` is based at the singleton slice `{x₀}`), and `v^∞ > 0` on `ℛ`, so the
pulled back potentials converge in `C²` and `Hₖ →` the chart integrand pointwise. A nonempty
chart has `c.dim = dim E` (Thm 9.31(A)), so both `n` agree; an empty chart is vacuous. By
injectivity of `ψₖ` and change of variables, `∫ Hₖ dg_s = ∫_{ψₖ(Uₖ)} |bracketₖ - W| dν^k ≤`
the row slice defect (the row is compact and the integrand continuous once `T_k - τ₀` is a row
time, which holds eventually, so the Bochner integral is the integral).
*Model:* Gaussian limit: both defects vanish, `Hₖ = 0`.
*Size:* 250–400 lines; split next as in `Box218ChartSliceThm931Statement`: (a1) Thm 9.31 read
on the chart slice (maps, weights `wₖ → K`, defect convergence, push-forward `≤ ν^k`), (a2) the
bracket as a continuous function of the `2`-jet, (a3) measurability of the row bracket. -/
def Thm1569ScalarChartPullbackStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ,
        ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < 0 →
          ∃ H : ℕ → c.Carrier → ℝ≥0∞,
            (∀ k, AEMeasurable (H k)
              (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s))) ∧
            (∀ᵐ p ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)),
              ENNReal.ofReal
                  (thm1569ChartScalarDefect R.flow (Module.finrank ℝ E) x₀ W c hs.1 p *
                    thm1569ChartKernel R.flow x₀ c hs.1 p) ≤
                liminf (fun k => H k p) atTop) ∧
            ∀ᶠ k in atTop,
              ∫⁻ p, H k p ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) ≤
                ENNReal.ofReal (thm1569RowScalarDefectL1 (Z (φ k)) W (-s))

/-! ## The glue -/

/-- **(Sc-2a) over (Sc-2a1)**: Fatou's lemma with the comparison family, and `ofReal` of the row
slice defects tends to `0`. -/
theorem thm1569ScalarChartFatou_of_pullback
    (hpull : Thm1569ScalarChartPullbackStatement.{u} E) :
    Thm1569ScalarChartFatouStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hdef c s hs hs0
  obtain ⟨H, hHm, hHle, hHint⟩ := hpull Y Z hlim φ R C hZ hW x₀ hx₀ W c s hs hs0
  set μ := riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) with hμ
  have hlim0 : Tendsto (fun k => ENNReal.ofReal (thm1569RowScalarDefectL1 (Z (φ k)) W (-s)))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hdef (-s) (neg_pos.2 hs0))
    rwa [ENNReal.ofReal_zero] at h
  refine le_antisymm ?_ bot_le
  calc _ ≤ ∫⁻ p, liminf (fun k => H k p) atTop ∂μ := lintegral_mono_ae hHle
    _ ≤ liminf (fun k => ∫⁻ p, H k p ∂μ) atTop := lintegral_liminf_le' hHm
    _ ≤ liminf (fun k => ENNReal.ofReal (thm1569RowScalarDefectL1 (Z (φ k)) W (-s))) atTop :=
      liminf_le_liminf hHint
    _ = 0 := hlim0.liminf_eq

/-- **(Sc-2) `Thm1569ScalarLimitPassageStatement` over (Sc-2a)**: the chart integrand
`|bracket - W| K(x₀; ·)` is continuous and nonnegative with zero integral against `vol_{g_s}`,
so it vanishes; `K(x₀; ·) > 0` gives `bracket = W`. -/
theorem thm1569ScalarLimitPassage_of_fatou (hfat : Thm1569ScalarChartFatouStatement.{u} E) :
    Thm1569ScalarLimitPassageStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hdef c s hs hsx p
  have hs0 : s < 0 := by rw [← hx₀]; exact hsx
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hI0] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hK := thm1569ChartKernel_contMDiff hIo hIl x₀ c hs hsx
  have hpos := thm1569ChartKernel_pos R hIo hIl x₀ c hs hsx
  have hD : Continuous (thm1569ChartScalarDefect R.flow (Module.finrank ℝ E) x₀ W c hs.1) :=
    ((perelmanDifferentialBracket_contMDiff _ _
      (thm1569ChartPotential_contMDiff hs.1 hK hpos)).continuous.sub continuous_const).abs
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf c.Carrier
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 c.dim) (M := c.Carrier) (c.metric s)
  have hzero := eq_zero_of_continuous_of_lintegral_ofReal_eq_zero (hD.mul hK.continuous)
    (fun q => mul_nonneg (abs_nonneg _) (hpos q).le)
    (hfat Y Z hlim φ R C hZ hW x₀ hx₀ W hdef c s hs hs0) p
  exact sub_eq_zero.1 (abs_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_right (hpos p).ne'))

/-- **(Sc-2) over the leaf (Sc-2a1).** -/
theorem thm1569ScalarLimitPassage_of_pullback
    (hpull : Thm1569ScalarChartPullbackStatement.{u} E) :
    Thm1569ScalarLimitPassageStatement.{u} E :=
  thm1569ScalarLimitPassage_of_fatou (thm1569ScalarChartFatou_of_pullback hpull)

end RicciFlow.Bamler.Structure
