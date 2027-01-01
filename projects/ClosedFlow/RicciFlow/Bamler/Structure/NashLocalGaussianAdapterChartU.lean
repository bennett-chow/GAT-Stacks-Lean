/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapterChart
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverse

/-! # The local Nash form of the chart Gaussian in one regular chart, universe-general

Universe-general copies (add-only) of the chart facts of `LimitNashBlowupGaussianAt.lean`
(`chart_mem_kernelTimes`, `chart_measurableSet_ball`, `chart_kernel_concentration`) and of
`chart_nashLocal_every` and `chart_kernel_image_pos` (`NashLocalGaussianAdapterChart.lean`), for
a metric flow `F : MetricFlow.{u} I`; the generic chart Gaussian is taken in Lane C's
universe-general form `ChartKernelNashLocalStatementU.{u}` (`ChartKernelGaussianUniverse.lean`),
since the chart carrier lies in `Type u`. Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
proof of `Thm_NN_in_limit` (c), l.5313–5325. The proofs are verbatim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section ChartU

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Chart times below a chart time `t` are kernel times at `t`. -/
theorem chart_mem_kernelTimesU (φ : F.RegularChart) {t s : ℝ} (ht : t ∈ φ.times)
    (hs : s ∈ φ.times) (hst : s < t) : s ∈ φ.kernelTimes t :=
  ⟨hs, hst, (s + t) / 2, φ.ordConnected_times.out hs ht ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-- Chart balls are measurable. -/
theorem chart_measurableSet_ballU (φ : F.RegularChart) (s : ℝ) (p : φ.Carrier) (ρ : ℝ) :
    MeasurableSet (riemannianBallOf (φ.metric s) p ρ) := by
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf φ.Carrier
  refine (isOpen_lt ?_ continuous_const).measurableSet
  unfold riemannianEDistOf
  exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (φ.metric s) p


/-- **Concentration of the kernel at the worldline at the parabolic rate** (Lemma 9.19(a) in
Markov form, `RegularChart.exists_kernel_image_ball_ge_one_sub`), read through the chart: at an
interior chart time `t`, for every `ε > 0` there are `D, τ₀ > 0` with
`∫_{B_{g'_s}(p, D √(t - s))} v_s dg'_s ≥ 1 - ε` for chart times `s ∈ (t - τ₀, t)`. The
hypotheses of Lemma 9.19(a) come from a curvature bound on a compact chart slab. -/
theorem chart_kernel_concentrationU (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ φ.times, (t : ℝ) - τ₀ < s →
      s < t → 1 - ENNReal.ofReal ε ≤ densityMeasure φ.metric
        (φ.kernelDensity (φ.toSpaceTime (p, t))) s
        (riemannianBallOf (φ.metric s) p (D * Real.sqrt (t - s))) := by
  intro ε hε
  obtain ⟨D, hD, hK⟩ := RegularChart.exists_kernel_image_ball_ge_one_sub φ.dim H hε
  obtain ⟨a₀, b, ha₀, hb, ha₀t, htb⟩ := φ.exists_mem_times_lt_lt htn
  obtain ⟨R₀, hR₀, hcpt, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (φ.metric b) p (univ_mem : (univ : Set φ.Carrier) ∈ 𝓝 p)
  obtain ⟨C₀, hC₀, hcurv⟩ :=
    φ.exists_curvDerivNorm_le_of_isCompact ha₀ hb (ha₀t.trans htb) hcpt
  set Λ₀ := slabDistortion φ.dim C₀ a₀ b with hΛ₀
  have hΛ₀1 : 1 ≤ Λ₀ := one_le_slabDistortion hC₀ (ha₀t.trans htb).le
  have hsΛ : 0 < Real.sqrt Λ₀ := Real.sqrt_pos.2 (by linarith)
  set r : ℝ := min (min (R₀ / Real.sqrt Λ₀) (1 / Real.sqrt (C₀ + 1)))
    (Real.sqrt ((t : ℝ) - a₀)) with hrdef
  have hr0 : 0 < r :=
    lt_min (lt_min (by positivity) (by positivity)) (Real.sqrt_pos.2 (by linarith))
  have hr2 : r ^ 2 ≤ (t : ℝ) - a₀ := by
    have h := pow_le_pow_left₀ hr0.le (min_le_right _ _ : r ≤ Real.sqrt ((t : ℝ) - a₀)) 2
    rwa [Real.sq_sqrt (by linarith)] at h
  set a : ℝ := (t : ℝ) - r ^ 2 with hadef
  have ha₀a : a₀ ≤ a := by linarith
  have hat : a < t := by have := pow_pos hr0 2; linarith
  have ha : a ∈ φ.times := φ.ordConnected_times.out ha₀ t.2 ⟨ha₀a, hat.le⟩
  have hab : a < b := hat.trans htb
  have hcurv' : ∀ s ∈ Icc a b, ∀ y ∈ riemannianClosedBallOf (φ.metric b) p R₀,
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric s) y ≤ C₀ := fun s hs =>
    hcurv s ⟨ha₀a.trans hs.1, hs.2⟩
  have hΛ : slabDistortion φ.dim C₀ a b ≤ Λ₀ := by
    rw [hΛ₀, slabDistortion, slabDistortion]
    apply Real.exp_le_exp.2
    have : 0 ≤ (φ.dim : ℝ) ^ 2 * C₀ := by positivity
    nlinarith
  have hrR : r * Real.sqrt (slabDistortion φ.dim C₀ a b) ≤ R₀ := by
    have h1 : r ≤ R₀ / Real.sqrt Λ₀ := (min_le_left _ _).trans (min_le_left _ _)
    calc r * Real.sqrt (slabDistortion φ.dim C₀ a b) ≤ (R₀ / Real.sqrt Λ₀) * Real.sqrt Λ₀ :=
          mul_le_mul h1 (Real.sqrt_le_sqrt hΛ) (Real.sqrt_nonneg _) (by positivity)
      _ = R₀ := div_mul_cancel₀ _ hsΛ.ne'
  have hrC : C₀ ≤ (r ^ 2)⁻¹ := by
    have h1 : r ≤ 1 / Real.sqrt (C₀ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hr2' : r ^ 2 ≤ 1 / (C₀ + 1) := by
      have h := pow_le_pow_left₀ hr0.le h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h
    have h := (le_one_div (pow_pos hr0 2) (by linarith : (0 : ℝ) < C₀ + 1)).1 hr2'
    rw [one_div] at h
    linarith
  obtain ⟨hc, hk⟩ := φ.kernelSpeed_hyps_of_curvDerivNorm_le ha hb hab hcpt hcurv' hrR hrC
    (t₂ := t) ⟨hat.le, htb.le⟩
  have hta : (t : ℝ) - a ≤ r ^ 2 := by rw [hadef]; linarith
  obtain ⟨τ₀, hτ₀, hτ⟩ := hK F hI hIl hH hai φ rfl p ⟨a, φ.times_subset ha⟩
    ⟨t, φ.times_subset t.2⟩ ha t.2 hat hr0 hta hc hk
  refine ⟨D, hD, τ₀, hτ₀, fun s hs hτs hst => ?_⟩
  have hsI : s ∈ I := φ.times_subset hs
  have he := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs⟩
    (isLeftAccumulationTime_of_leftOpen hI hIl hsI)
  have hdens := φ.comap_kernel_eq_withDensity_kernelDensity (φ.toSpaceTime (p, t))
    (chart_mem_kernelTimesU φ t.2 hs hst)
  rw [densityMeasure, ← hdens, he.comap_apply]
  exact hτ ⟨s, hsI⟩ hs hst hτs

/-- **The local Nash form in one regular chart, at every small scale.** Let `F` be an
`H`-concentrated, almost always intrinsic metric flow over a left-open interval, `φ` a regular
chart of positive dimension, and `x = φ_t(p)` at a chart time `t` whose chart interval is a
neighbourhood of `t`. Given the generic chart statement, for every `η > 0` there is `δ > 0` such
that for every `r ∈ (0, δ)` with `s = t - r² ∈ I` some measurable `S ⊆ R_s` of chart points at
time `s` has `ν_{x;s}(Sᶜ) ≤ η` and `∫_S (-log K(x;·) - (dim φ/2) log(4π r²)) dν_{x;s} ≥
dim φ/2 - η`. -/
theorem chart_nashLocal_everyU (hK : ChartKernelNashLocalStatementU.{u}) (hI : I.OrdConnected)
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
    chart_mem_kernelTimesU φ t.2 hs hst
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
  have hconc := chart_kernel_concentrationU hI hIl hH hai φ p t htn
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
  have hballm : MeasurableSet ball := chart_measurableSet_ballU φ s p _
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
theorem chart_kernel_image_posU (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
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
    chart_kernel_concentrationU hI hIl hH hai φ p t htn (1 / 2) one_half_pos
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
    φ.comap_kernel_eq_withDensity_kernelDensity x (chart_mem_kernelTimesU φ t.2 hsJ hst)
  refine ⟨e '' riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s)), ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨q, hsJ, rfl⟩
  · change 0 < F.kernel ⟨s, hs⟩ x.time hst.le x.point _
    rw [← he.comap_apply, hσ]
    refine lt_of_lt_of_le ?_ hBs
    rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
    norm_num

end ChartU

end RicciFlow.Bamler.Structure
