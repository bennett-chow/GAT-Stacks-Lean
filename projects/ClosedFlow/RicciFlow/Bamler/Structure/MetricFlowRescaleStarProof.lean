/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedStarCoverRescaleProof

/-! # (RT-b-1) `P*` under parabolic rescaling, proved (J342)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the reduction to `T_∞ > 1` by parabolic
rescaling (l.4471–4480); `P*` is Definition 9.2 of Bamler II, parabolic rescaling is Lemma 3.4 of
Bamler II.

* `rescale_kernelProbability`: the kernel measures of `F^{λ, 0}` are the original kernel measures
  pushed forward by the slice identification of the base time.
* `rescale_wassersteinOnePrimal`: for a common base, the `W₁`-distance of two kernel measures of
  `F^{λ, 0}` is `λ` times that of the original kernel measures.
* `metricFlowRescaleStarNeighborhood` proves the frozen child (RT-b-1)
  `MetricFlowRescaleStarNeighborhoodStatement` of `NoncollapsedStarCoverRescaleProof.lean`.
* `isHomeomorph_parabolicPreSpaceTime`: `F^{λ, 0} → F` is a homeomorphism of space-times for the
  natural topologies (a step of (b2-i)).
* (RT-b-2) `MetricFlowRescaleRegularStatement` is split: (b2-i) `MetricFlowRescaleChartStatement`
  (the scaled chart, open) and (b2-ii) `metricFlowRescaleRegular_of_chart` (proved over (b2-i)).
* `noncollapsedSpacetimeStarCoverFinite_of_scaleChart` gives (F) over Assumption 15.6 at `Δ = 4`,
  (W), (R1) and (b2-i).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, `Lem_tdrrm`(g), SC / FX inputs or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

open NoncollapsedStarCoverRescaleAux

namespace MetricFlowRescaleStarAux

variable {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam]

/-- The kernel measures of `F^{λ, 0}` are the original kernel measures, pushed forward by the
slice identification of the base time. -/
theorem rescale_kernelProbability {s' t' : parabolicTimes I lam 0} (h : s' ≤ t')
    (w : (F.parabolicRescale lam 0).Slice t') :
    (F.parabolicRescale lam 0).kernelProbability s' t' h w =
      (F.kernelProbability (parabolicPreTime s') (parabolicPreTime t')
        (parabolicPreTime_le_iff.mpr h) ((F.parabolicRescaleEquiv lam 0 t').symm w)).map
        (F.parabolicRescaleEquiv lam 0 s') := by
  obtain ⟨w, rfl⟩ := (F.parabolicRescaleEquiv lam 0 t').surjective w
  apply Subtype.ext
  change (F.parabolicRescale lam 0).kernel s' t' h (F.parabolicRescaleEquiv lam 0 t' w) = _
  rw [parabolicRescale_kernel_apply, MeasurableEquiv.symm_apply_apply]
  rfl

/-- With a common base, `W₁` between kernel measures of `F^{λ, 0}` is `λ` times `W₁` between
the original kernel measures. -/
theorem rescale_wassersteinOnePrimal {base' c₁ c₂ : parabolicTimes I lam 0} {base : I}
    (hB : base = parabolicPreTime base') (h₁ : base' ≤ c₁) (h₂ : base' ≤ c₂)
    (h₁' : base ≤ parabolicPreTime c₁) (h₂' : base ≤ parabolicPreTime c₂)
    (w₁ : (F.parabolicRescale lam 0).Slice c₁) (w₂ : (F.parabolicRescale lam 0).Slice c₂) :
    ProbabilityMeasure.wassersteinOnePrimal
        ((F.parabolicRescale lam 0).kernelProbability base' c₁ h₁ w₁)
        ((F.parabolicRescale lam 0).kernelProbability base' c₂ h₂ w₂) =
      (lam : ℝ≥0∞) * ProbabilityMeasure.wassersteinOnePrimal
        (F.kernelProbability base _ h₁' ((F.parabolicRescaleEquiv lam 0 c₁).symm w₁))
        (F.kernelProbability base _ h₂' ((F.parabolicRescaleEquiv lam 0 c₂).symm w₂)) := by
  subst hB
  rw [rescale_kernelProbability, rescale_kernelProbability]
  exact ProbabilityMeasure.wassersteinOnePrimal_map_dilation _ (NeZero.ne lam)
    (fun _ _ => rfl) _ _

end MetricFlowRescaleStarAux

open MetricFlowRescaleStarAux

/-- **Child (RT-b-1) `MetricFlowRescaleStarNeighborhoodStatement`, proved**: `P*` of `F^{λ, 0}`
with radii `λ A, λ² T₋, λ² T₊` is the image of `P*` of `F` with radii `A, T₋, T₊`. -/
theorem metricFlowRescaleStarNeighborhood : MetricFlowRescaleStarNeighborhoodStatement := by
  intro I F lam _ x y A Tm Tp A' Tm' Tp' hA hTm hTp hb' hb
  subst hA hTm hTp
  obtain ⟨a, p⟩ := x
  obtain ⟨b, q⟩ := y
  have hlam2 : 0 < (lam : ℝ) ^ 2 := sq_scale_pos
  have hB : (⟨((parabolicPreSpaceTime F lam 0 ⟨a, p⟩).time : ℝ) - Tm, hb⟩ : I) =
      parabolicPreTime (⟨(a : ℝ) - ((lam ^ 2 * Tm : ℝ≥0) : ℝ), hb'⟩ :
        parabolicTimes I lam 0) := by
    apply Subtype.ext
    change ((a : ℝ) - 0) / (lam : ℝ) ^ 2 - Tm =
      ((a : ℝ) - ((lam ^ 2 * Tm : ℝ≥0) : ℝ) - 0) / (lam : ℝ) ^ 2
    rw [sub_zero, sub_zero, sub_div, NNReal.coe_mul, NNReal.coe_pow,
      mul_div_cancel_left₀ _ hlam2.ne']
  have hup : ((a : ℝ) - 0) / (lam : ℝ) ^ 2 + Tp =
      ((a : ℝ) + ((lam ^ 2 * Tp : ℝ≥0) : ℝ) - 0) / (lam : ℝ) ^ 2 := by
    rw [sub_zero, sub_zero, add_div, NNReal.coe_mul, NNReal.coe_pow,
      mul_div_cancel_left₀ _ hlam2.ne']
  have hx₁ : (⟨(a : ℝ) - ((lam ^ 2 * Tm : ℝ≥0) : ℝ), hb'⟩ : parabolicTimes I lam 0) ≤ a :=
    show (a : ℝ) - ((lam ^ 2 * Tm : ℝ≥0) : ℝ) ≤ a from sub_le_self _ (NNReal.coe_nonneg _)
  have hx₂ : (⟨((parabolicPreSpaceTime F lam 0 ⟨a, p⟩).time : ℝ) - Tm, hb⟩ : I) ≤
      parabolicPreTime a :=
    show ((parabolicPreSpaceTime F lam 0 ⟨a, p⟩).time : ℝ) - Tm ≤ (parabolicPreTime a : ℝ) from
      sub_le_self _ Tm.coe_nonneg
  have hl0 : (lam : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NeZero.ne lam)
  constructor
  · rintro ⟨hy, h1, h2⟩
    have hy₀ := hB.trans_le (parabolicPreTime_le_iff.mpr hy)
    refine ⟨hy₀, ?_, ?_⟩
    · change ((b : ℝ) - 0) / (lam : ℝ) ^ 2 ≤ ((a : ℝ) - 0) / (lam : ℝ) ^ 2 + Tp
      rw [hup]
      exact div_le_div_of_nonneg_right (by linarith) hlam2.le
    · have key := rescale_wassersteinOnePrimal F lam hB hx₁ hy hx₂ hy₀ p q
      have h2' := key.symm.trans_lt (h2.trans_eq (ENNReal.coe_mul lam A))
      exact (ENNReal.mul_lt_mul_iff_right hl0 ENNReal.coe_ne_top).mp h2'
  · rintro ⟨hy, h1, h2⟩
    have hy' := parabolicPreTime_le_iff.mp (hB.symm.trans_le hy)
    refine ⟨hy', ?_, ?_⟩
    · have h1' : ((b : ℝ) - 0) / (lam : ℝ) ^ 2 ≤ ((a : ℝ) - 0) / (lam : ℝ) ^ 2 + Tp := h1
      rw [hup, div_le_div_iff_of_pos_right hlam2] at h1'
      change (b : ℝ) ≤ a + ((lam ^ 2 * Tp : ℝ≥0) : ℝ)
      linarith
    · have key := rescale_wassersteinOnePrimal F lam hB hx₁ hy' hx₂ hy p q
      rw [key, ENNReal.coe_mul]
      exact (ENNReal.mul_lt_mul_iff_right hl0 ENNReal.coe_ne_top).mpr h2

/-! ## The space-time homeomorphism of parabolic rescaling (a step of (b2-i)) -/

/-- The original-point map of `F^{λ, 0}` is injective. -/
theorem parabolicPreSpaceTime_injective {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0)
    [NeZero lam] : Function.Injective (parabolicPreSpaceTime F lam 0) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have hab : a = b :=
    (parabolicTimeOrderIso I lam 0).symm.injective (congrArg SpaceTime.time h)
  subst hab
  simp only [parabolicPreSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
  rw [(F.parabolicRescaleEquiv lam 0 a).symm.injective h]

/-- **The original-point map `F^{λ, 0} → F` is a homeomorphism of space-times** for the natural
topologies: by (RT-b-1) it maps the parabolic ball `P*(x; λ ρ)` onto `P*(x̄; ρ)`. -/
theorem isHomeomorph_parabolicPreSpaceTime {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0)
    [NeZero lam] : IsHomeomorph (parabolicPreSpaceTime F lam 0) := by
  have hlam : 0 < lam := pos_iff_ne_zero.mpr (NeZero.ne lam)
  have hlam2 : 0 < (lam : ℝ) ^ 2 := sq_scale_pos
  have hbase : ∀ (x : (F.parabolicRescale lam 0).SpaceTime) (ρ : ℝ≥0),
      (x.time : ℝ) - (((lam * ρ) ^ 2 : ℝ≥0) : ℝ) ∈ parabolicTimes I lam 0 ↔
        ((parabolicPreSpaceTime F lam 0 x).time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ I := by
    intro x ρ
    have h : ((x.time : ℝ) - (((lam * ρ) ^ 2 : ℝ≥0) : ℝ) - 0) / (lam : ℝ) ^ 2 =
        ((parabolicPreSpaceTime F lam 0 x).time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) := by
      change _ = ((x.time : ℝ) - 0) / (lam : ℝ) ^ 2 - _
      rw [NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_mul, mul_pow, sub_zero, sub_zero, sub_div,
        mul_div_cancel_left₀ _ hlam2.ne']
    rw [mem_parabolicTimes, h]
  have hball : ∀ (x z : (F.parabolicRescale lam 0).SpaceTime) (ρ : ℝ≥0)
      (hb' : (x.time : ℝ) - (((lam * ρ) ^ 2 : ℝ≥0) : ℝ) ∈ parabolicTimes I lam 0)
      (hb : ((parabolicPreSpaceTime F lam 0 x).time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ I),
      z ∈ (F.parabolicRescale lam 0).parabolicBall x (lam * ρ) hb' ↔
        parabolicPreSpaceTime F lam 0 z ∈
          F.parabolicBall (parabolicPreSpaceTime F lam 0 x) ρ hb :=
    fun x z ρ hb' hb => metricFlowRescaleStarNeighborhood F lam x z ρ (ρ ^ 2) (ρ ^ 2) _ _ _
      rfl (mul_pow _ _ _) (mul_pow _ _ _) hb' hb
  refine ⟨?_, ?_, parabolicPreSpaceTime_injective F lam,
    parabolicPreSpaceTime_surjective F lam 0⟩
  · rw [continuous_def]
    intro U hU
    refine ((F.parabolicRescale lam 0).isOpen_natural_iff _).mpr fun x hx => ?_
    obtain ⟨r, hr, hUr⟩ := (F.isOpen_natural_iff U).mp hU (parabolicPreSpaceTime F lam 0 x) hx
    refine ⟨lam * r, mul_pos hlam hr, fun r' hr' hle hb' z hz => ?_⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ, r' = lam * ρ := ⟨r' / lam, (mul_div_cancel₀ r' (NeZero.ne lam)).symm⟩
    have hb := (hbase x ρ).mp hb'
    have hρ : 0 < ρ := pos_iff_ne_zero.mpr fun h => by simp [h] at hr'
    exact hUr ρ hρ (le_of_mul_le_mul_left hle hlam) hb ((hball x z ρ hb' hb).mp hz)
  · intro U hU
    rw [F.isOpen_natural_iff]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hUr⟩ := ((F.parabolicRescale lam 0).isOpen_natural_iff U).mp hU x hx
    refine ⟨r / lam, div_pos hr hlam, fun ρ hρ hle hb w hw => ?_⟩
    obtain ⟨z, rfl⟩ := parabolicPreSpaceTime_surjective F lam 0 w
    have hb' := (hbase x ρ).mpr hb
    have hle' : lam * ρ ≤ r := by
      rw [mul_comm]
      exact (le_div_iff₀ hlam).mp hle
    exact ⟨z, hUr (lam * ρ) (mul_pos hlam hρ) hle' hb' ((hball x z ρ hb' hb).mpr hw), rfl⟩

/-! ## Child (RT-b-2): split into a scaled chart constructor and the regular-point transfer -/

/-- **Child (b2-i) of (RT-b-2): the scaled chart.** Every regular chart `d` of `F^{λ, 0}` gives a
regular chart `φ` of `F` with times `λ⁻² I'_d` whose image contains the original point of every
point in the image of `d`.
In TeX: if $\psi' : M' \times I' \to \mathcal R_{\mathcal X^{\lambda,0}}$ is a regular chart with
metrics $g'_{t'}$, then $\psi(y, t) = \lambda^{-1}\cdot\psi'(y, \lambda^2 t)$ is a regular chart of
$\mathcal X$ over $\lambda^{-2} I'$ with metrics $g_t = \lambda^{-2} g'_{\lambda^2 t}$.
*Source:* Bamler II, Lemma 3.4 (parabolic rescaling) and Definition 9.11 (regular charts).
*Why true:* the same manifold, the slice maps `t ↦ (parabolicRescaleEquiv λ 0 _).symm ∘
d.slice (λ² t)` (with `sliceCongr` for `parabolicPreTime ⟨λ² t, _⟩ = ⟨t, _⟩`) and the metrics
`scaleMetric λ⁻² (d.metric (λ² t))` satisfy: (Ricci flow) `∂_t g = λ⁻² λ² ∂_{t'} g' =
-2 Ric(g') = -2 Ric(g)`; (2) `(t, x) ↦ (λ² t, x)` is a homeomorphism of space-times for the
natural topologies (proved here: `isHomeomorph_parabolicPreSpaceTime`); (3) `d_g = λ⁻¹ d_{g'}`
and the slice distances of `F` are `λ⁻¹` those of `F^{λ, 0}`;
(4) heat flows of `F|_J` are heat flows of `F^{λ,0}|_{λ² J}` and `u(t, y) = u'(λ² t, y)` solves
the heat equation of `g` (`∂_t u = λ² Δ_{g'} u' = Δ_g u`); (5) conjugate heat flows correspond,
`dg_t = λ^{-dim} dg'_{λ² t}`, so the density is `v = λ^{dim} v'(λ² ·)`, which solves
`-∂_t v = Δ_g v - R_g v` since `R_g = λ² R_{g'}`.
*Size:* 200–300 lines; split by chart field: the open embedding (from
`isHomeomorph_parabolicPreSpaceTime` and `(y, t) ↦ (y, λ² t)`), Ricci flow and distance
scaling under `scaleMetric` (generic geometry), heat (4) and conjugate (5) transfer. -/
def MetricFlowRescaleChartStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam]
    (d : (F.parabolicRescale lam 0).RegularChart),
    ∃ φ : F.RegularChart, φ.times = (fun t : ℝ => (lam : ℝ) ^ 2 * t) ⁻¹' d.times ∧
      ∀ q ∈ range d.toSpaceTime, parabolicPreSpaceTime F lam 0 q ∈ range φ.toSpaceTime

/-- **(b2-ii) the regular-point transfer, proved over (b2-i)**: a chart time interval that is a
neighbourhood of `t'` in `λ² I` pulls back to a neighbourhood of `t' / λ²` in `I`. This closes
(RT-b-2) `MetricFlowRescaleRegularStatement` over `MetricFlowRescaleChartStatement`. -/
theorem metricFlowRescaleRegular_of_chart (hChart : MetricFlowRescaleChartStatement) :
    MetricFlowRescaleRegularStatement := by
  intro I F lam _ x hx
  obtain ⟨d, hdt, hdx⟩ := hx
  obtain ⟨φ, hφt, hφ⟩ := hChart F lam d
  refine ⟨φ, ?_, hφ x hdx⟩
  rw [hφt]
  have hlam2 : 0 < (lam : ℝ) ^ 2 := sq_scale_pos
  have hpre : ((parabolicPreSpaceTime F lam 0 x).time : ℝ) = (x.time : ℝ) / (lam : ℝ) ^ 2 := by
    change ((x.time : ℝ) - 0) / (lam : ℝ) ^ 2 = _
    rw [sub_zero]
  rw [hpre]
  have hc : Tendsto (fun t : ℝ => (lam : ℝ) ^ 2 * t) (𝓝[I] ((x.time : ℝ) / (lam : ℝ) ^ 2))
      (𝓝 (x.time : ℝ)) := by
    have h := ((continuous_const_mul ((lam : ℝ) ^ 2)).tendsto
      ((x.time : ℝ) / (lam : ℝ) ^ 2)).mono_left (nhdsWithin_le_nhds (s := I))
    rwa [mul_div_cancel₀ _ hlam2.ne'] at h
  have hT : Tendsto (fun t : ℝ => (lam : ℝ) ^ 2 * t) (𝓝[I] ((x.time : ℝ) / (lam : ℝ) ^ 2))
      (𝓝[parabolicTimes I lam 0] (x.time : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ((lam : ℝ) ^ 2 * t - 0) / (lam : ℝ) ^ 2 ∈ I
    rwa [sub_zero, mul_div_cancel_left₀ _ hlam2.ne']
  exact hT hdt

/-- **(F) over Assumption 15.6 at `Δ = 4`, (W), (R1) and (b2-i)** ((TW), (RT-a), (RT-b-1) and
(b2-ii) proved). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_scaleChart
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hChart : MetricFlowRescaleChartStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_rescaleChildren hcsr hW hR1
    metricFlowRescaleStarNeighborhood (metricFlowRescaleRegular_of_chart hChart)

end RicciFlow.Bamler.Structure
