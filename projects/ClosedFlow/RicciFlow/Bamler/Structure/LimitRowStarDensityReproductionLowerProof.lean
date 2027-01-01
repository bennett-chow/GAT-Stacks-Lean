/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowsNoEarlyDeathDensityProof
import RicciFlow.Bamler.Structure.Box27NashFatouDensity

/-! # Child (a) of `L3-W-V`: the reproduction lower bound for `v^∞`

Bamler II (Inventiones 2023), Theorem 9.12 (d), (f), and the reproduction formula
`μ_s = ∫ ν_{y;s} dμ_t(y)`; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5515–5519.

`lintegral_regularPartHeatKernel_le_nonterminalDensity`: for a metric flow over a left-open
interval, a conjugate heat flow `μ` with density `v = nonterminalDensity`, a regular point `z`
and a time `t > t(z)`, `∫ K(y; z) dμ_t(y) ≤ v(z)`. In a chart `φ(q, s) = z` the two sides agree
for `dg_s`-a.e. `p` (`integral_regularPartHeatKernel_ae_eq_nonterminalDensity`); the good set is
dense (the Riemannian volume charges nonempty open sets), the left side is lower semicontinuous in
`p` (Fatou, `lintegral_liminf_le`, with `K(y; φ(·, s))` continuous) and `v(φ(·, s))` is
continuous, so the bound holds at `q`.

`limitRowStarDensityReproductionLower` proves `LimitRowStarDensityReproductionLowerStatement`:
`c_τ^* ν^∞_τ = v^∞(c(·, τ)) dg_τ` (`limitRowStarDensity_density_eq`), so the chart integral is
`∫_{c_τ(Carrier)} K(x; z) dν^∞_τ(x) ≤ ∫ K(x; z) dν^∞_τ(x) ≤ v^∞(z)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u

attribute [local instance] borelOf

/-- **The reproduction integral is at most the density, pointwise on the regular part.** See the
module docstring. -/
theorem lintegral_regularPartHeatKernel_le_nonterminalDensity {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (μ : F.ConjugateHeatFlow) (t : I)
    {z : F.SpaceTime} (hz : z ∈ F.regularPart) (hzt : (z.time : ℝ) < t) :
    ∫⁻ y, ENNReal.ofReal (F.regularPartHeatKernel ⟨t, y⟩ z)
        ∂(μ.probability t : Measure (F.Slice t)) ≤
      ENNReal.ofReal (nonterminalDensity hI μ z) := by
  obtain ⟨φ, hφ, ⟨q, s⟩, rfl⟩ := hz
  have hs : (s : ℝ) ∈ φ.openTimes := ⟨s.2, hφ⟩
  have hst : (s : ℝ) < t := hzt
  have hsm : ¬ IsGreatest I s := fun h => absurd (h.2 t.2) (not_le.2 hst)
  have := borelSpace_borelOf φ.Carrier
  have : TopologicalSpace.MetrizableSpace φ.Carrier :=
    Manifold.metrizableSpace (𝓡 φ.dim) φ.Carrier
  set vol := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) with hvol
  have : vol.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  set k : φ.Carrier → F.Slice t → ℝ := fun p y =>
    F.regularPartHeatKernel ⟨t, y⟩ (φ.toSpaceTime (p, ⟨s, hs.1⟩)) with hk
  set v : φ.Carrier → ℝ := fun p => nonterminalDensity hI μ (φ.toSpaceTime (p, ⟨s, hs.1⟩))
    with hv
  set W : φ.Carrier → ℝ≥0∞ := fun p =>
    ∫⁻ y, ENNReal.ofReal (k p y) ∂(μ.probability t : Measure (F.Slice t)) with hW
  have hkc : ∀ y, Continuous fun p => k p y := fun y =>
    (isChartDensityBefore_regularPartHeatKernel hI hIl ⟨t, y⟩ φ s hs hst).1
  have hreg : ∀ p, φ.toSpaceTime (p, ⟨s, hs.1⟩) ∈ F.regularPart :=
    fun p => ⟨φ, hs.2, _, rfl⟩
  have hkm : ∀ p, Measurable (k p) := fun p =>
    measurable_regularPartHeatKernel_left hI hIl (hreg p) t hst
  have hk0 : ∀ p y, 0 ≤ k p y := fun p y =>
    regularPartHeatKernel_nonneg hI hIl (hreg p) hst
  have hint : ∀ p, Integrable (k p) (μ.probability t : Measure (F.Slice t)) := fun p => by
    obtain ⟨B, hB⟩ := exists_bound_regularPartHeatKernel_left hI hIl (hreg p) (τ := t) hst
    exact Integrable.of_bound (hkm p).aestronglyMeasurable B
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hB ⟨t, y⟩ le_rfl)
  have hvc : Continuous v := continuous_nonterminalDensity hI μ φ hs hsm
  -- `W = v` almost everywhere
  have hae : ∀ᵐ p ∂vol, W p = ENNReal.ofReal (v p) := by
    filter_upwards [integral_regularPartHeatKernel_ae_eq_nonterminalDensity hI hIl μ φ hs hsm t
      hst] with p hp
    rw [hv]
    dsimp only
    rw [← hp]
    exact (ofReal_integral_eq_lintegral_ofReal (hint p) (ae_of_all _ (hk0 p))).symm
  -- the good set is dense
  set G : Set φ.Carrier := {p | W p = ENNReal.ofReal (v p)} with hG
  have hqG : q ∈ closure G := by
    by_contra hq
    have hU : IsOpen (closure G)ᶜ := isClosed_closure.isOpen_compl
    have hnull : vol {p | ¬ (W p = ENNReal.ofReal (v p))} = 0 := ae_iff.1 hae
    have hsub : (closure G)ᶜ ⊆ {p | ¬ (W p = ENNReal.ofReal (v p))} :=
      fun p hp hpG => hp (subset_closure hpG)
    exact hU.measure_ne_zero vol ⟨q, hq⟩ (measure_mono_null hsub hnull)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hqG
  -- Fatou along `u n → q`
  have hW : W q ≤ ENNReal.ofReal (v q) := by
    calc W q = ∫⁻ y, liminf (fun n => ENNReal.ofReal (k (u n) y)) atTop
          ∂(μ.probability t : Measure (F.Slice t)) := by
          refine lintegral_congr fun y => ?_
          exact (((ENNReal.continuous_ofReal.tendsto _).comp
            (((hkc y).tendsto q).comp hlim)).liminf_eq).symm
      _ ≤ liminf (fun n => W (u n)) atTop :=
          lintegral_liminf_le fun n => (hkm (u n)).ennreal_ofReal
      _ = liminf (fun n => ENNReal.ofReal (v (u n))) atTop := by
          congr 1
          funext n
          exact hu n
      _ = ENNReal.ofReal (v q) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp ((hvc.tendsto q).comp hlim)).liminf_eq
  exact hW

/-- **Child (a) of `L3-W-V`, proved.** See the module docstring. -/
theorem limitRowStarDensityReproductionLower :
    LimitRowStarDensityReproductionLowerStatement.{u} := by
  intro R hR c τ hτ hτ0 z hz hzτ
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hI₀ : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    have ht0 : t ≤ 0 := by rw [hR] at ht; exact ht
    exact ⟨t - 1, hmem _ (by linarith), by linarith⟩
  have hJ : R.times ∩ Iio 0 = nonterminalTimes R.times := by
    ext t
    refine ⟨fun h => ⟨h.1, 0, hmem 0 le_rfl, h.2⟩, fun h => ⟨h.1, ?_⟩⟩
    obtain ⟨r, hr, htr⟩ := h.2
    have hr0 : r ≤ 0 := by rw [hR] at hr; exact hr
    exact lt_of_lt_of_le htr hr0
  have heq : limitRowStarDensity R hR = nonterminalDensity hI₀ R.conjugate :=
    regularPartConjugateDensity_congr_times R.conjugate hJ _ _ _ _
  have hsm : ¬ IsGreatest R.times τ := fun hg => by
    have := hg.2 (hmem 0 le_rfl)
    linarith
  have := borelSpace_borelOf c.Carrier
  set T : R.times := ⟨τ, c.times_subset hτ.1⟩ with hT
  have hzT : (z.time : ℝ) < T := hzτ
  set g : R.flow.Slice T → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (R.flow.regularPartHeatKernel ⟨T, y⟩ z) with hg
  have hgm : Measurable g :=
    (measurable_regularPartHeatKernel_left hI₀ hIl hz T hzT).ennreal_ofReal
  have hacc := isLeftAccumulationTime_of_leftOpen hI₀ hIl (c.times_subset hτ.1)
  have hemb := c.measurableEmbedding_slice_of_leftAccumulation ⟨τ, hτ.1⟩ hacc
  have hdens := limitRowStarDensity_density_eq R hR (τ - 1) c τ hτ ⟨by linarith, hτ0⟩
  have hvm : Measurable fun p =>
      ENNReal.ofReal (limitRowStarDensity R hR (c.toSpaceTime (p, ⟨τ, hτ.1⟩))) := by
    rw [heq]
    exact (continuous_nonterminalDensity hI₀ R.conjugate c hτ hsm).measurable.ennreal_ofReal
  calc ∫⁻ p, ENNReal.ofReal (limitRowStarDensity R hR (c.toSpaceTime (p, ⟨τ, hτ.1⟩))) *
          ENNReal.ofReal (R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨τ, hτ.1⟩)) z)
        ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric τ)
      = ∫⁻ p, g (c.slice ⟨τ, hτ.1⟩ p)
          ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric τ)).withDensity
            fun p => ENNReal.ofReal (limitRowStarDensity R hR (c.toSpaceTime (p, ⟨τ, hτ.1⟩))) := by
        exact (lintegral_withDensity_eq_lintegral_mul _ hvm (hgm.comp hemb.measurable)).symm
    _ = ∫⁻ p, g (c.slice ⟨τ, hτ.1⟩ p)
          ∂Measure.comap (c.slice ⟨τ, hτ.1⟩) (R.conjugate.probability T : Measure _) := by
        rw [hdens]
    _ = ∫⁻ y, g y ∂Measure.map (c.slice ⟨τ, hτ.1⟩)
          (Measure.comap (c.slice ⟨τ, hτ.1⟩) (R.conjugate.probability T : Measure _)) :=
        (hemb.lintegral_map g).symm
    _ = ∫⁻ y in range (c.slice ⟨τ, hτ.1⟩), g y ∂(R.conjugate.probability T : Measure _) := by
        rw [hemb.map_comap]
    _ ≤ ∫⁻ y, g y ∂(R.conjugate.probability T : Measure _) := setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (limitRowStarDensity R hR z) := by
        rw [heq]
        exact lintegral_regularPartHeatKernel_le_nonterminalDensity hI₀ hIl R.conjugate T hz hzT

end RicciFlow.Bamler.Structure
