/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRadiusW1WindowSurvivalChartSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorDensityFloor
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular

/-! # `L3-W-V`: no early death for the pole density, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5515–5519 (death exclusion in the proof of
`Thm_limit_from_static`), with the density `v^∞` of the pole flow `ν^∞` in place of the kernel
`K(x''; ·)`; Bamler II, arXiv:2003.07708v2, Theorem 9.12(d), (f) and the reproduction formula
`ν^∞_s = ∫ ν_{x;s} dν^∞_t(x)`.

`limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity_of_children` proves `L3-W-V`
(`LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement`) from

* `LimitRowStarDensityReproductionLowerStatement` (child (a)): the reproduction lower bound
  `∫ v^∞(c(p, τ)) K(c(p, τ); z) dg_τ(p) ≤ v^∞(z)` for a regular chart `c`, a chart time `τ < 0`
  and a regular `z` with `t(z) < τ`;
* `LimitRowsNoEarlyDeathKernelIntegralStatement` (child (b)): the `K`-form no early death for
  kernel integrals, `∫_B K(c(p, τ); y(σ)) dg_τ(p) ≥ ε > 0` for `σ` arbitrarily close to `T`.

Glue: take a regular point `x₀ = c(q, τ)` with `T < τ < 0` (`thm1560RegularTimesDense`), so
`v^∞(x₀) > 0` (`limitRowStarDensity_pos_of_mem_regularPart`); by continuity of `v^∞` on the chart
slice (`continuous_nonterminalDensity`) the open set `B = {p | v^∞(c(p, τ)) > v^∞(x₀)/2}` contains
`q`; then (a) gives `v^∞(y(σ)) ≥ (v^∞(x₀)/2) ∫_B K(c(p, τ); y(σ)) dg_τ ≥ v^∞(x₀) ε / 2`, against
`SupTendstoZero`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (a): the reproduction lower bound for `v^∞`** (Bamler II Theorem 9.12(d), (f) and the
reproduction formula). For a flow pair `R` over `(-∞, 0]`, a regular chart `c`, a relatively
interior chart time `τ < 0` and a regular point `z` with `t(z) < τ`,
`∫ v^∞(c(p, τ)) K(c(p, τ); z) dg_τ(p) ≤ v^∞(z)`, `v^∞ = limitRowStarDensity R hR`.

*Why true.* `c_τ^* ν^∞_τ = v^∞(c(·, τ)) dg_τ` (`limitRowStarDensity_density_eq`), so the left
side is `∫_{c_τ(Carrier)} K(x; z) dν^∞_τ(x) ≤ w(z) := ∫ K(x; z) dν^∞_τ(x)`. In a chart `c'` at `z`
(time `s = t(z)` non-terminal), `w = v^∞` `dg_s`-a.e. on the chart slice
(`integral_regularPartHeatKernel_ae_eq_nonterminalDensity`, with `v^∞ = nonterminalDensity`);
`w(c'(·, s))` is lower semicontinuous (Fatou: each `K(x; c'(·, s)) ≥ 0` is continuous,
`isChartDensityBefore_regularPartHeatKernel`), `v^∞(c'(·, s))` is continuous, and the a.e. set is
dense (the chart volume charges nonempty open sets), so `w(z) ≤ liminf w(zₙ) = liminf v^∞(zₙ) =
v^∞(z)`. Est. 120–180 lines. -/
def LimitRowStarDensityReproductionLowerStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0) (c : R.flow.RegularChart)
    (τ : ℝ) (hτ : τ ∈ c.openTimes), τ < 0 →
    ∀ z ∈ R.flow.regularPart, (z.time : ℝ) < τ →
      ∫⁻ p, ENNReal.ofReal (limitRowStarDensity R hR (c.toSpaceTime (p, ⟨τ, hτ.1⟩))) *
          ENNReal.ofReal (R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨τ, hτ.1⟩)) z)
        ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric τ) ≤
      ENNReal.ofReal (limitRowStarDensity R hR z)

variable (E) in
/-- **Child (b): `K`-form no early death for kernel integrals** (Bamler III l.5515–5519). In the
setting of `L3-W-V`, for a regular chart `c`, a relatively interior chart time `τ ∈ (T, 0)` and a
nonempty open `B` in the chart carrier, the integrals `∫_B K(c(p, τ); y(σ)) dg_τ(p)` stay `≥ ε > 0`
for some `σ` arbitrarily close to `T` (with `y(σ)` the point of the worldline of `y`).

*Why true.* Pick `b > 0` with `[τ - b, τ] ⊆ c.openTimes` and `τ - b > T`. For `p ∈ B` the
worldline of `c(p, τ - b)` is the chart line `c(p, ·)`, so the proved translation identity
(`thm1560KernelTranslation`; `Ric = 0` by `thm1560RicciFlat_of_glue_star`, the kernel identity and
the almost-static Ricci energy, exactly as in `limitRowsAlmostStaticSelfsimilar_noEarlyDeath`)
gives `K(c(p, τ); y(σ)) = K(c(p, τ - b); y(σ - b))`, which tends to
`K(c(p, τ - b); y(T - b)) > 0` as `σ ↗ T` (`thm1560_continuousAt_kernel_survivalPoint`,
`regularPartHeatKernel_pos`). If the claim failed, the integrals along `σₙ ↗ T` would tend to `0`,
and Fatou would give `∫_B K(c(p, τ - b); y(T - b)) dg_τ = 0`, impossible since `dg_τ(B) > 0`.
Est. 150–220 lines. -/
def LimitRowsNoEarlyDeathKernelIntegralStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (_ : IsLimitRowSlabLimit Z φ R C) (hI : R.times.OrdConnected)
      (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
      (y : R.flow.regularPart) (T : ℝ), ((y : R.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((y : R.flow.SpaceTime).time : ℝ) T ⊆
        (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y →
      ∀ (c : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c.openTimes), T < τ → τ < 0 →
      ∀ B : Set c.Carrier, IsOpen B → B.Nonempty →
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ σ ∈ Ioo (T - δ) T,
        ∃ z, (thm1560Spacetime R.flow hI hIn hcompat).SurvivesTo y σ z ∧
          ENNReal.ofReal ε ≤ ∫⁻ p in B,
            ENNReal.ofReal (R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨τ, hτ.1⟩))
              (z : R.flow.SpaceTime)) ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric τ)

/-- **`L3-W-V` over children (a) and (b).** See the module docstring. -/
theorem limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity_of_children
    (ha : LimitRowStarDensityReproductionLowerStatement.{u})
    (hb : LimitRowsNoEarlyDeathKernelIntegralStatement.{u} E) :
    LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E := by
  intro _ Y Z hlim hA φ R C hZ hI hIn hcompat y T hyT hT0 hsurv hv
  have hR : R.times = Iic 0 := hZ.2.1
  -- a regular point `x₀ = c(q, τ)` with `T < τ < 0`
  obtain ⟨x₀, hx₀, hτ1, hτ2⟩ :=
    thm1560RegularTimesDense (E := E) Y Z hlim φ R C hZ T 0 hT0 le_rfl
  have hv₀ := limitRowStarDensity_pos_of_mem_regularPart R hZ.2.1 hx₀ hτ2
  obtain ⟨c, hc, ⟨q, ⟨τ, hτc⟩⟩, hq⟩ := hx₀
  have hτ : (x₀.time : ℝ) = τ :=
    (congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq).symm
  rw [hτ] at hτ1 hτ2 hc
  have hτo : τ ∈ c.openTimes := ⟨hτc, hc⟩
  -- continuity of `v^∞` on the chart slice
  have hI₀ : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : R.times ∩ Iio 0 = nonterminalTimes R.times := by
    ext t
    refine ⟨fun h => ⟨h.1, 0, hmem 0 le_rfl, h.2⟩, fun h => ⟨h.1, ?_⟩⟩
    obtain ⟨r, hr, htr⟩ := h.2
    have hr0 : r ≤ 0 := by rw [hR] at hr; exact hr
    exact lt_of_lt_of_le htr hr0
  have heq : limitRowStarDensity R hZ.2.1 = nonterminalDensity hI₀ R.conjugate :=
    regularPartConjugateDensity_congr_times R.conjugate hJ _ _ _ _
  have hsm : ¬ IsGreatest R.times τ := fun hg => by
    have := hg.2 (hmem 0 le_rfl)
    linarith
  have hcont : Continuous fun p =>
      limitRowStarDensity R hZ.2.1 (c.toSpaceTime (p, ⟨τ, hτo.1⟩)) := by
    rw [heq]
    exact continuous_nonterminalDensity hI₀ R.conjugate c hτo hsm
  set v₀ := limitRowStarDensity R hZ.2.1 x₀ with hv₀def
  set B : Set c.Carrier :=
    {p | v₀ / 2 < limitRowStarDensity R hZ.2.1 (c.toSpaceTime (p, ⟨τ, hτo.1⟩))} with hBdef
  have hBo : IsOpen B := isOpen_lt continuous_const hcont
  have hqB : q ∈ B := by
    change v₀ / 2 < limitRowStarDensity R hZ.2.1 (c.toSpaceTime (q, ⟨τ, hτc⟩))
    rw [hq]
    linarith
  have := borelSpace_borelOf c.Carrier
  have hBm : MeasurableSet B := hBo.measurableSet
  -- child (b), then `SupTendstoZero` at the level `v₀ ε / 2`
  obtain ⟨ε, hε, hεb⟩ := hb Y Z hlim hA φ R C hZ hI hIn hcompat y T hyT hT0 hsurv c τ hτo
    hτ1 hτ2 B hBo ⟨q, hqB⟩
  obtain ⟨δ, hδ, hδv⟩ := hv (v₀ / 2 * ε) (by positivity)
  obtain ⟨σ, hσ, z, hz, hint⟩ := hεb δ hδ
  have hlt := hδv σ hσ y rfl z hz
  have hzt : (((z : R.flow.SpaceTime)).time : ℝ) = σ := hz.time_eq
  have hza := ha R hZ.2.1 c τ hτo hτ2 (z : R.flow.SpaceTime) z.2 (by rw [hzt]; linarith [hσ.2])
  set vol := riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric τ) with hvol
  have hchain : ENNReal.ofReal (v₀ / 2 * ε) ≤
      ENNReal.ofReal (limitRowStarDensity R hZ.2.1 (z : R.flow.SpaceTime)) := by
    calc ENNReal.ofReal (v₀ / 2 * ε)
        = ENNReal.ofReal (v₀ / 2) * ENNReal.ofReal ε :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (v₀ / 2) * ∫⁻ p in B, ENNReal.ofReal (R.flow.regularPartHeatKernel
            (c.toSpaceTime (p, ⟨τ, hτo.1⟩)) (z : R.flow.SpaceTime)) ∂vol := by
          gcongr
      _ = ∫⁻ p in B, ENNReal.ofReal (v₀ / 2) * ENNReal.ofReal (R.flow.regularPartHeatKernel
            (c.toSpaceTime (p, ⟨τ, hτo.1⟩)) (z : R.flow.SpaceTime)) ∂vol :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ p in B, ENNReal.ofReal
              (limitRowStarDensity R hZ.2.1 (c.toSpaceTime (p, ⟨τ, hτo.1⟩))) *
            ENNReal.ofReal (R.flow.regularPartHeatKernel
              (c.toSpaceTime (p, ⟨τ, hτo.1⟩)) (z : R.flow.SpaceTime)) ∂vol := by
          refine setLIntegral_mono' hBm fun p hp => ?_
          gcongr
          exact le_of_lt hp
      _ ≤ ∫⁻ p, ENNReal.ofReal
              (limitRowStarDensity R hZ.2.1 (c.toSpaceTime (p, ⟨τ, hτo.1⟩))) *
            ENNReal.ofReal (R.flow.regularPartHeatKernel
              (c.toSpaceTime (p, ⟨τ, hτo.1⟩)) (z : R.flow.SpaceTime)) ∂vol :=
          setLIntegral_le_lintegral _ _
      _ ≤ _ := hza
  have hpos : 0 < v₀ / 2 * ε := by positivity
  exact absurd hchain (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt))

end RicciFlow.Bamler.Structure
