/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelNashLocal

/-! # The local Nash form of the chart Gaussian, read in one regular chart of a metric flow

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5313–5325, in one regular chart.

`chart_nashLocal_every` applies Lane C's generic `ChartKernelNashLocalStatement`
(`ChartKernelNashLocal.lean`) to the chart density `v` of the kernel `ν_{x;·}` of a metric flow,
at `x = φ_t(p)` for an interior chart time `t`, and pushes the result forward along the slice
map `φ_s`, `s = t - r²`. The inputs are those of `chart_blowup_transfer`
(`LimitNashBlowupGaussianAt.lean`): the conjugate heat equation and mass `≤ 1` of `v` are
condition (5) of the chart, and the parabolic-rate concentration is Lemma 9.19(a) in Markov form
(`chart_kernel_concentration`). The set `S = φ_s(B_{g'_s}(p, R r))` needs no comparison of chart
balls with metric balls: it is measurable as the image of a measurable embedding, lies in the
regular slice, and carries all but `η` of `ν_{x;s}` because the chart ball carries all but
`η/2` of the chart part, which itself carries all but `η/2` of `ν_{x;s}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Chart

variable {I : Set ℝ} {F : MetricFlow.{0} I}

/-- **The local Nash form in one regular chart, at every small scale.** Let `F` be an
`H`-concentrated, almost always intrinsic metric flow over a left-open interval, `φ` a regular
chart of positive dimension, and `x = φ_t(p)` at a chart time `t` whose chart interval is a
neighbourhood of `t`. Given the generic chart statement, for every `η > 0` there is `δ > 0` such
that for every `r ∈ (0, δ)` with `s = t - r² ∈ I` some measurable `S ⊆ R_s` of chart points at
time `s` has `ν_{x;s}(Sᶜ) ≤ η` and `∫_S (-log K(x;·) - (dim φ/2) log(4π r²)) dν_{x;s} ≥
dim φ/2 - η`. -/
theorem chart_nashLocal_every (hK : ChartKernelNashLocalStatement) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (φ : F.RegularChart) (hm : 0 < φ.dim) (p : φ.Carrier)
    (t : φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ hs : (t : ℝ) - r ^ 2 ∈ I,
      ∃ S : Set (F.Slice ⟨_, hs⟩), MeasurableSet S ∧ S ⊆ regularSlice F ⟨_, hs⟩ ∧
        (∀ y ∈ S, ∃ (a : φ.Carrier) (hsφ : (t : ℝ) - r ^ 2 ∈ φ.times),
          φ.toSpaceTime (a, ⟨_, hsφ⟩) = ⟨⟨_, hs⟩, y⟩) ∧
        F.kernel ⟨_, hs⟩ (φ.toSpaceTime (p, t)).time
            (show (t : ℝ) - r ^ 2 ≤ (φ.toSpaceTime (p, t)).time from sub_le_self _ (sq_nonneg r))
            (φ.toSpaceTime (p, t)).point Sᶜ ≤ ENNReal.ofReal η ∧
        (φ.dim : ℝ) / 2 - η ≤ ∫ y in S,
          (-Real.log (F.regularPartHeatKernel (φ.toSpaceTime (p, t)) ⟨⟨_, hs⟩, y⟩) -
            (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * r ^ 2))
          ∂F.kernel ⟨_, hs⟩ (φ.toSpaceTime (p, t)).time
            (show (t : ℝ) - r ^ 2 ≤ (φ.toSpaceTime (p, t)).time from sub_le_self _ (sq_nonneg r))
            (φ.toSpaceTime (p, t)).point := by
  set x := φ.toSpaceTime (p, t) with hx
  set v := φ.kernelDensity x with hvdef
  have hmem : ∀ s ∈ φ.times, s < t → s ∈ φ.kernelTimes x.time := fun s hs hst =>
    chart_mem_kernelTimes φ t.2 hs hst
  have hemb : ∀ s (hs : s ∈ φ.times), MeasurableEmbedding (φ.slice ⟨s, hs⟩) := fun s hs =>
    φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs⟩
      (isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs))
  have hdens : ∀ s (hs : s ∈ φ.times) (hst : s < t),
      Measure.comap (φ.slice ⟨s, hs⟩) (F.kernel ⟨s, φ.times_subset hs⟩ x.time hst.le x.point) =
        densityMeasure φ.metric v s := fun s hs hst =>
    φ.comap_kernel_eq_withDensity_kernelDensity x (hmem s hs hst)
  have hv' : ∀ c ∈ φ.times, ∀ d, c ≤ d → d < t → IsConjugateHeatOn φ.metric c d v := by
    intro c hc d hcd hdt
    have hd : d ∈ φ.times := φ.ordConnected_times.out hc t.2 ⟨hcd, hdt.le⟩
    exact φ.isConjugateHeatOn_kernelDensity x (hmem c hc (hcd.trans_lt hdt)) (hmem d hd hdt) hcd
  have hv0 : ∀ s ∈ φ.times, s < t → ∀ y, 0 ≤ v s y := fun s hs hst y =>
    φ.kernelDensity_nonneg x (hmem s hs hst) y
  have hmass : ∀ s ∈ φ.times, s < t → densityMeasure φ.metric v s univ ≤ 1 := by
    intro s hs hst
    rw [← hdens s hs hst, (hemb s hs).comap_apply]
    have := (F.markov ⟨s, φ.times_subset hs⟩ x.time hst.le).isProbabilityMeasure x.point
    exact prob_le_one
  have hconc := chart_kernel_concentration hI hIl hH hai φ p t htn
  obtain ⟨R, -, τ₁, hτ₁, hA⟩ := hK φ.dim hm φ.metric φ.times φ.ordConnected_times
    φ.isRicciFlowOn t htn p v hv' hv0 hmass hconc (η / 2) (half_pos hη)
  obtain ⟨D, -, τ₀, hτ₀, hB⟩ := hconc (η / 2) (half_pos hη)
  obtain ⟨δ₀, hδ₀, hδJ⟩ := Metric.mem_nhds_iff.1 htn
  set τm : ℝ := min τ₁ (min τ₀ δ₀) with hτm
  have hτm0 : 0 < τm := lt_min hτ₁ (lt_min hτ₀ hδ₀)
  refine ⟨Real.sqrt τm, Real.sqrt_pos.2 hτm0, fun r hr hrδ hs => ?_⟩
  have hr2 : r ^ 2 < τm := (Real.lt_sqrt hr.le).1 hrδ
  have hτ₁' : r ^ 2 < τ₁ := hr2.trans_le (min_le_left _ _)
  have hτ₀' : r ^ 2 < τ₀ := hr2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτδ : r ^ 2 < δ₀ := hr2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr20 : 0 < r ^ 2 := pow_pos hr 2
  obtain ⟨hAc, hAi⟩ := hA (r ^ 2) hr20 hτ₁'
  set s : ℝ := (t : ℝ) - r ^ 2 with hsdef
  have hsball : s ∈ Metric.ball (t : ℝ) δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hsJ : s ∈ φ.times := hδJ hsball
  have hst : s < t := by linarith
  have hso : s ∈ φ.openTimes :=
    ⟨hsJ, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Metric.isOpen_ball.mem_nhds hsball) hδJ)⟩
  have hBs := hB s hsJ (by linarith) hst
  set e : φ.Carrier → F.Slice ⟨s, hs⟩ := φ.slice ⟨s, hsJ⟩ with hedef
  have he : MeasurableEmbedding e := hemb s hsJ
  set ball := riemannianBallOf (φ.metric s) p (R * Real.sqrt (r ^ 2)) with hball
  have hballm : MeasurableSet ball := chart_measurableSet_ball φ s p _
  have hSm : MeasurableSet (e '' ball) := he.measurableSet_image.2 hballm
  have hσ : (F.kernel ⟨s, hs⟩ x.time hst.le x.point).comap e = densityMeasure φ.metric v s :=
    hdens s hsJ hst
  have hkS : F.kernel ⟨s, hs⟩ x.time hst.le x.point (e '' ball) =
      densityMeasure φ.metric v s ball := by
    rw [← hσ, he.comap_apply]
  refine ⟨e '' ball, hSm, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact φ.isRegularPoint (q, ⟨s, hsJ⟩) hso.2
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨q, hsJ, rfl⟩
  · have := (F.markov ⟨s, hs⟩ x.time hst.le).isProbabilityMeasure x.point
    change F.kernel ⟨s, hs⟩ x.time hst.le x.point (e '' ball)ᶜ ≤ ENNReal.ofReal η
    rw [prob_compl_eq_one_sub hSm, hkS, tsub_le_iff_right]
    have hsplit : densityMeasure φ.metric v s ball + densityMeasure φ.metric v s ballᶜ =
        densityMeasure φ.metric v s univ := measure_add_measure_compl hballm
    have h1 : 1 ≤ densityMeasure φ.metric v s univ + ENNReal.ofReal (η / 2) :=
      tsub_le_iff_right.1 (hBs.trans (measure_mono (subset_univ _)))
    calc (1 : ℝ≥0∞) ≤ densityMeasure φ.metric v s univ + ENNReal.ofReal (η / 2) := h1
      _ = densityMeasure φ.metric v s ball + densityMeasure φ.metric v s ballᶜ +
          ENNReal.ofReal (η / 2) := by rw [hsplit]
      _ ≤ densityMeasure φ.metric v s ball + ENNReal.ofReal (η / 2) +
          ENNReal.ofReal (η / 2) := by gcongr
      _ = ENNReal.ofReal η + densityMeasure φ.metric v s ball := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            add_comm]
  · have hf : ∀ q, -Real.log (F.regularPartHeatKernel x ⟨⟨s, hs⟩, e q⟩) -
        (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * r ^ 2) =
        -Real.log (v s q) - (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * r ^ 2) := by
      intro q
      rw [show (⟨⟨s, hs⟩, e q⟩ : F.SpaceTime) = φ.toSpaceTime (q, ⟨s, hsJ⟩) from rfl,
        regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hso hst q]
    change (φ.dim : ℝ) / 2 - η ≤ ∫ y in e '' ball,
      (-Real.log (F.regularPartHeatKernel x ⟨⟨s, hs⟩, y⟩) -
        (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * r ^ 2)) ∂F.kernel ⟨s, hs⟩ x.time hst.le x.point
    rw [restrict_image_eq_map_restrict_comap he, he.integral_map, hσ]
    refine le_trans (b := (φ.dim : ℝ) / 2 - η / 2) (by linarith) (hAi.trans_eq
      (setIntegral_congr_fun hballm fun q _ => (hf q).symm))

/-- **The chart part carries mass at every small scale** (Lemma 9.19(a) in Markov form,
`chart_kernel_concentration`, at `ε = 1/2`): in any dimension, for small `r` the kernel
`ν_{x;s}`, `s = t - r²`, gives positive mass to a set of chart points at time `s`. -/
theorem chart_kernel_image_pos (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ hs : (t : ℝ) - r ^ 2 ∈ I,
      ∃ S : Set (F.Slice ⟨_, hs⟩),
        (∀ y ∈ S, ∃ (a : φ.Carrier) (hsφ : (t : ℝ) - r ^ 2 ∈ φ.times),
          φ.toSpaceTime (a, ⟨_, hsφ⟩) = ⟨⟨_, hs⟩, y⟩) ∧
        0 < F.kernel ⟨_, hs⟩ (φ.toSpaceTime (p, t)).time
            (show (t : ℝ) - r ^ 2 ≤ (φ.toSpaceTime (p, t)).time from sub_le_self _ (sq_nonneg r))
            (φ.toSpaceTime (p, t)).point S := by
  set x := φ.toSpaceTime (p, t) with hx
  obtain ⟨D, -, τ₀, hτ₀, hB⟩ :=
    chart_kernel_concentration hI hIl hH hai φ p t htn (1 / 2) one_half_pos
  obtain ⟨δ₀, hδ₀, hδJ⟩ := Metric.mem_nhds_iff.1 htn
  have hm0 : 0 < min τ₀ δ₀ := lt_min hτ₀ hδ₀
  refine ⟨Real.sqrt (min τ₀ δ₀), Real.sqrt_pos.2 hm0, fun r hr hrδ hs => ?_⟩
  have hr2 : r ^ 2 < min τ₀ δ₀ := (Real.lt_sqrt hr.le).1 hrδ
  have hτ₀' : r ^ 2 < τ₀ := hr2.trans_le (min_le_left _ _)
  have hτδ : r ^ 2 < δ₀ := hr2.trans_le (min_le_right _ _)
  have hr20 : 0 < r ^ 2 := pow_pos hr 2
  set s : ℝ := (t : ℝ) - r ^ 2 with hsdef
  have hsball : s ∈ Metric.ball (t : ℝ) δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hsJ : s ∈ φ.times := hδJ hsball
  have hst : s < t := by linarith
  have hBs := hB s hsJ (by linarith) hst
  set e : φ.Carrier → F.Slice ⟨s, hs⟩ := φ.slice ⟨s, hsJ⟩ with hedef
  have he : MeasurableEmbedding e := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsJ⟩
    (isLeftAccumulationTime_of_leftOpen hI hIl hs)
  have hσ : (F.kernel ⟨s, hs⟩ x.time hst.le x.point).comap e =
      densityMeasure φ.metric (φ.kernelDensity x) s :=
    φ.comap_kernel_eq_withDensity_kernelDensity x (chart_mem_kernelTimes φ t.2 hsJ hst)
  refine ⟨e '' riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s)), ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨q, hsJ, rfl⟩
  · change 0 < F.kernel ⟨s, hs⟩ x.time hst.le x.point _
    rw [← he.comap_apply, hσ]
    refine lt_of_lt_of_le ?_ hBs
    rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
    norm_num

end Chart

end RicciFlow.Bamler.Structure
