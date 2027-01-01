/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathed
import RicciFlow.Bamler.Structure.LimitRowGlueLocalDensityClosed

/-! # Lower bounds of the row pole kernels pass to `v^∞` at points of `ℛ*` (`DU-V`)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.21(a), density
line, and (c)); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`
(l.4768–4870), "the lower bound of `v_i` passes to `v^∞`".

`limitRowWindowDensityPass` proves `LimitRowWindowDensityPassStatement'`. The limit point `w ∈ ℛ*`
is `K.lim(p, t)` for an atlas member `K` along a further subsequence, `t` interior to the chart
times (`exists_atlas_point`). Theorem 9.21(c) (`K.converges_iff`) gives chart coordinates
`q k → (p, t)` with `ψ_k(q k) = yw k`. The chart densities converge locally uniformly
(`ConvergenceChart.density_tendsto_before`, with the window densities `limitRowWindowLimitDensity`
and `limitRowWindowStageDensity_of_lt`), and the limit density is continuous at `(t, p)`
(`RegularChart.continuousAt_pullFun_of_isChartDensityBefore`), so the row kernels at `yw k` tend
to `v^∞(w)` (`TendstoLocallyUniformlyOn.tendsto_comp`), and `v^∞(w) ≥ c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`DU-V`** (see the module docstring). -/
theorem limitRowWindowDensityPass : LimitRowWindowDensityPassStatement'.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ a₀ M hlt hS hIn ns hns w yw hc hwS c hlow
  have hR : R.times = Iic 0 := hZ.2.1
  have hw0 : (w.time : ℝ) < 0 := w.time.2.1.2.2
  have hwtop : ∃ s' ∈ (Iic (0 : ℝ) ∩ Ioo a₀ 0), (w.time : ℝ) < s' :=
    ⟨(w.time : ℝ) / 2, ⟨mem_Iic.2 (by linarith), by linarith [w.time.2.1.2.1], by linarith⟩,
      by linarith⟩
  -- `w = K.lim(p, t)` for an atlas member along `ns ∘ ns'`
  obtain ⟨ns', hns', hatlas⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hns
  obtain ⟨K, p, t, hpt, hint⟩ := hatlas w hwS hwtop
  have hc' := pointConvergesWithin_reindex_comp (P := limitRowWindow Z φ R M a₀) hns' hc
  rw [← hpt] at hc'
  have hc'' := (pointConvergesWithin_reindex_map_map_iff (σ := ns ∘ ns') (κ := id)
    (P := limitRowWindow Z φ R M a₀) (C := limitRowWindowCorrespondence Z φ R C M a₀)
    (K.lim.toSpaceTime (p, t)) (fun k => yw (ns' k))).2 hc'
  obtain ⟨q, hq, hqt⟩ := (K.converges_iff id strictMono_id p t _).1 hc''
  have ht0 : (t : ℝ) < 0 := by
    have h := congrArg (fun x => (x.time : ℝ)) hpt
    simp only [RegularChart.toSpaceTime_time] at h
    rw [h]
    exact hw0
  -- the chart densities of the reindexed window family
  let τ : ℕ → ℕ := ns ∘ ns'
  have hτ : StrictMono τ := hns.comp hns'
  let v : ∀ o : Option ℕ, (limitRowWindow Z φ R M a₀ (o.map τ)).flow.SpaceTime → ℝ :=
    fun o => Option.rec (motive := fun o : Option ℕ =>
        (limitRowWindow Z φ R M a₀ (o.map τ)).flow.SpaceTime → ℝ)
      (fun x => limitRowStarDensity R hR (R.flow.restrictSpaceTimeEquiv inter_subset_right x).val)
      (fun k x => (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T x.point.val
        ((Z (φ (τ k + M))).T + (x.time : ℝ))) o
  have hv : ∀ o, ∀ t₀ ∈ interior K.lim.times,
      IsChartDensityBefore (limitRowWindow Z φ R M a₀ (o.map τ)).flow t₀
        ((limitRowWindow Z φ R M a₀ (o.map τ)).conjugate.restrict
          (limitRowWindow Z φ R M a₀ (o.map τ)).flow inter_subset_left) (v o) := by
    rintro (_ | k) t₀ -
    · exact limitRowWindowLimitDensity E Y Z φ R hR M a₀ t₀
    · exact limitRowWindowStageDensity_of_lt Z φ R M a₀ hlt (τ k) t₀
  have hconv := ConvergenceChart.density_tendsto_before (hS.comp_strictMono hτ) K v hv
  -- continuity of the limit density at `(t, p)`
  have hv0 : ∀ x, 0 ≤ v none x := by
    intro x
    have hJr : ∀ s ∈ R.times ∩ Iio 0, ∃ t ∈ R.times ∩ Iio 0, s < t := by
      intro s hs
      have h0 : s < 0 := hs.2
      exact ⟨s / 2, ⟨by rw [hR]; exact show s / 2 ≤ 0 by linarith, show s / 2 < 0 by linarith⟩,
        by linarith⟩
    exact regularPartConjugateDensity_nonneg _ _ _ hJr _
  have hcont : ContinuousAt (pullFun K.lim id (v none)) ((t : ℝ), p) :=
    RegularChart.continuousAt_pullFun_of_isChartDensityBefore (hS.ordConnected_times none) _
      (v none) hv0 (limitRowWindowLimitDensity E Y Z φ R hR M a₀ ((t : ℝ) / 2)) K.lim
      (z := ((t : ℝ), p)) hint (by linarith)
  -- the chart coordinates of `yw (ns' k)` tend to `(t, p)`
  have hSo : IsOpen {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} :=
    isOpen_interior.preimage continuous_fst
  have hx : ((t : ℝ), p) ∈ {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} := hint
  have hg : Tendsto (fun k => ((q k).2, (q k).1)) atTop
      (𝓝[{z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}] ((t : ℝ), p)) := by
    rw [nhdsWithin_eq_nhds.2 (hSo.mem_nhds hx)]
    exact ((continuous_snd.prodMk continuous_fst).tendsto _).comp hqt
  have hlim := hconv.1.tendsto_comp hcont.continuousWithinAt hx hg
  -- the values
  have hval : pullFun K.lim id (v none) ((t : ℝ), p) =
      limitRowStarDensity R hZ.2.1 (R.flow.restrictSpaceTimeEquiv inter_subset_right w).val := by
    simp only [SmoothConvergence.pullFun, dite_eq_left t.2]
    exact congrArg (v none) hpt
  have hev : ∀ᶠ k in atTop,
      c ≤ pullFun (K.chart k) (K.toCarrier k) (v (some k)) ((q k).2, (q k).1) := by
    filter_upwards [hq, hns'.tendsto_atTop.eventually hlow] with k hk hlk
    obtain ⟨hkt, -, hkeq⟩ := hk
    have key : pullFun (K.chart k) (K.toCarrier k) (v (some k)) ((q k).2, (q k).1) =
        v (some k) (yw (ns' k)) := by
      have hkt' : (q k).2 ∈ (K.chart k).times := hkt
      simp only [SmoothConvergence.pullFun, dite_eq_left hkt']
      exact congrArg (v (some k)) hkeq
    rw [key]
    exact hlk
  rw [← hval]
  exact ge_of_tendsto hlim hev

end RicciFlow.Bamler.Structure
