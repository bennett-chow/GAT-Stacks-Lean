/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationMargin
import RicciFlow.Bamler.MetricFlow.FlowBoxBasicExamples

/-!
# Checks of the flow-box representation and the survival margin (lanes FB-2 and A1)

Companion of `RicciFlow.Bamler.Spacetime.FlowBox`, `RicciFlow.Bamler.Spacetime.UnscathedMargin`
and `RicciFlow.Bamler.MetricFlow.ChartRealizationMargin`.

- On IC-46's witness, the shrinking round sphere (`sphereFlow`; every parabolic neighbourhood
  unscathed, the identity chart over each of them): the flow-box representation on the ball
  `B(x, A)` over `J = [t - 1, t] ∩ (-∞, 0)` at `s₀ = t - 1`; the chart form at the identity chart;
  the margin lemma; and the bridge to Proposition 9.19(a) at the exact window `T = t₂ - t₁`, with
  its per-flow chart hypothesis discharged by `exists_isChartOver_sphereFlow` and its
  unscathedness by `isUnscathed_sphereFlow` (only the curvature bound in `R` and the time bound
  remain hypotheses, as in `ChartRealizationExamples`).
- On an abstract Ricci flow spacetime: the chart form for one atlas chart (its hypotheses hold for
  every atlas chart and every two chart times), worldlines of the points of a smaller ball on a
  window strictly below `t - T` (the margin), continuity of the survival maps on an unscathed
  ball, openness of the survival domain, joint continuity of the flow map on the product domain
  of an unscathed neighbourhood, injectivity of survival maps, and the dimension along a
  worldline.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The Ricci flow spacetime `R` of the regular part of `sphereFlow`, in this file. -/
local notation "𝓡ₛ" =>
  sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow

/-- **FB-2 on the shrinking round sphere**: on the slice ball `B(x, A)`, `A > 0`, over the
interval `J = [t - 1, t] ∩ (-∞, 0)` and at `s₀ = t - 1`, the survival maps are read in one atlas
chart of `R` on an open neighbourhood of `x` and a neighbourhood of `t - 1` in `J`. -/
theorem exists_flowBoxRep_sphereFlow (x : sphereFlow.regularPart) {A : ℝ} (hA : 0 < A) :
    ∃ φ ∈ (𝓡ₛ).atlas, ∃ U ⊆ (𝓡ₛ).sliceBall x A,
      IsOpen (((↑) : (𝓡ₛ).slice ((𝓡ₛ).time x) → sphereFlow.regularPart) ⁻¹' U) ∧ x ∈ U ∧
      ∃ θ : sphereFlow.regularPart → φ.Carrier, ContinuousOn θ U ∧
        ∃ J₀ ∈ 𝓝[Icc ((𝓡ₛ).time x - 1) ((𝓡ₛ).time x) ∩ Iio 0] ((𝓡ₛ).time x - 1),
          ∃ hJ₀ : J₀ ⊆ φ.times, ∀ y ∈ U, ∀ r (hr : r ∈ J₀),
            (𝓡ₛ).survivalPoint y r = φ (θ y, ⟨r, hJ₀ hr⟩) := by
  have ht : (𝓡ₛ).time x < 0 := (𝓡ₛ).time_mem x
  have hsurv := (isUnscathed_sphereFlow x A 1 0).2 x ((𝓡ₛ).mem_sliceBall_self hA)
  rw [add_zero] at hsurv
  exact RicciFlowSpacetime.exists_flowBoxRep ((𝓡ₛ).sliceBall_subset_slice x A)
    ((𝓡ₛ).isOpen_sliceBall x A) (ordConnected_Icc.inter ordConnected_Iio)
    ⟨⟨by linarith, le_rfl⟩, ht⟩ ((𝓡ₛ).mem_sliceBall_self hA) hsurv
    ⟨⟨le_rfl, by linarith⟩, show (𝓡ₛ).time x - 1 < 0 by linarith⟩

/-- **FB-2, chart form, on the shrinking round sphere**: at the identity chart, for the times
`t = t(x)` and any `s₀ < 0`, the chart-to-chart map is an injective local diffeomorphism near the
chart point of `x`, and the nearby chart points survive along it on all of `(-∞, 0)`. -/
example (x : sphereFlow.regularPart) {s₀ : ℝ} (hs₀ : s₀ < 0) :
    ∃ V : Set S2, IsOpen V ∧ (x : sphereFlow.SpaceTime).point ∈ V ∧ ∃ θ : S2 → S2,
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ θ V ∧ InjOn θ V ∧ ∀ c ∈ V,
        ∀ r (hr : r ∈ sphereChart.toRegularPartChart.times),
          r ∈ (𝓡ₛ).survivalTimes (sphereChart.toRegularPartChart
            (c, ⟨_, mem_openTimes_sphereChart (x : sphereFlow.SpaceTime).time⟩)) ∧
          (𝓡ₛ).survivalPoint (sphereChart.toRegularPartChart
            (c, ⟨_, mem_openTimes_sphereChart (x : sphereFlow.SpaceTime).time⟩)) r =
            sphereChart.toRegularPartChart (θ c, ⟨r, hr⟩) := by
  have hφ : sphereChart.toRegularPartChart ∈ (𝓡ₛ).atlas := ⟨sphereChart, rfl⟩
  have ht := mem_openTimes_sphereChart (x : sphereFlow.SpaceTime).time
  have hs : s₀ ∈ sphereChart.toRegularPartChart.times :=
    mem_openTimes_sphereChart ⟨s₀, hs₀⟩
  exact RicciFlowSpacetime.exists_flowBoxRep_chart hφ ht _ ordConnected_uIcc left_mem_uIcc
    (fun r hr => (RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ _ ht
      (sphereChart.toRegularPartChart.ordConnected_times.uIcc_subset ht hs hr)).mem_survivalTimes)
    right_mem_uIcc hφ
    ⟨_, (RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ _ ht hs).survivalPoint_eq.symm⟩

/-- **The margin lemma on the shrinking round sphere**: for `A' < A`, `P(x; A', -T')` is
unscathed for some `T' > T`. -/
example (x : sphereFlow.regularPart) {A A' T : ℝ} (hA' : A' < A) :
    ∃ T' > T, (𝓡ₛ).IsUnscathed x A' T' 0 :=
  (isUnscathed_sphereFlow x A T 0).exists_margin hA'

/-- **The bridge to Proposition 9.19(a) at the exact window on the shrinking round sphere**: for
`t₁ ≤ t₂ = t(x)`, `|Rm| ≤ r⁻²` on `P(x; r, -(t₂ - t₁))` in `R` and `t₂ - t₁ ≤ A r²`, a regular
chart through `x` and `t₁` satisfies the chart hypotheses of Lemma 9.19(a) at scale `r/2`. The
per-flow chart hypothesis holds (`exists_isChartOver_sphereFlow`) and `P(x; r, -(t₂ - t₁))` is
unscathed (`isUnscathed_sphereFlow`), with no margin below `t₁`. -/
theorem exists_kernelSpeedChart_sphereFlow (x : sphereFlow.regularPart) {r A : ℝ} (hr : 0 < r)
    (t₁ : Iio (0 : ℝ)) (h₁₂ : t₁ ≤ (x : sphereFlow.SpaceTime).time)
    (hRm : (𝓡ₛ).RmBoundedOn
      ((𝓡ₛ).parabolicNbhd x r ((x : sphereFlow.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : sphereFlow.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ (ψ : sphereFlow.RegularChart) (p : ψ.Carrier) (_ : (t₁ : ℝ) ∈ ψ.times)
      (h₂ : ((x : sphereFlow.SpaceTime).time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (p, ⟨_, h₂⟩) = x ∧
      IsCompact (closure {y | riemannianEDistOf (ψ.metric (x : sphereFlow.SpaceTime).time) p y <
        ENNReal.ofReal (r / 2)}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd ψ.metric p (x : sphereFlow.SpaceTime).time (r / 2)
          (-(((x : sphereFlow.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹) ∧
      ((x : sphereFlow.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 :=
  RegularChart.exists_kernelSpeedChart_of_forall_isChartOver sphereFlow ordConnected_Iio
    nontrivial_Iio_zero compatible_sphereFlow
    (fun y A T _ _ => exists_isChartOver_sphereFlow y A T 0) x hr
    (isUnscathed_sphereFlow x r _ 0) t₁ h₁₂ (sub_sub_cancel _ _).le hRm hA

/-- The K-conditional bridge as a consumer, at the exact window `T = t₂ - t₁` on the shrinking
round sphere: its conclusion follows from `UnscathedChartRealizationK` with no margin below
`t₁`. -/
example (hK : UnscathedChartRealizationK.{0}) (x : sphereFlow.regularPart) {r A : ℝ}
    (hr : 0 < r) (t₁ : Iio (0 : ℝ)) (h₁₂ : t₁ ≤ (x : sphereFlow.SpaceTime).time)
    (hRm : (𝓡ₛ).RmBoundedOn
      ((𝓡ₛ).parabolicNbhd x r ((x : sphereFlow.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : sphereFlow.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ (ψ : sphereFlow.RegularChart) (p : ψ.Carrier) (_ : (t₁ : ℝ) ∈ ψ.times)
      (h₂ : ((x : sphereFlow.SpaceTime).time : ℝ) ∈ ψ.times), ψ.toSpaceTime (p, ⟨_, h₂⟩) = x :=
  let ⟨ψ, p, h₁, h₂, hx, _⟩ := RegularChart.exists_kernelSpeedChart_of_unscathed_of_le hK
    sphereFlow ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow x hr
    (isUnscathed_sphereFlow x r _ 0) t₁ h₁₂ (sub_sub_cancel _ _).le hRm hA
  ⟨ψ, p, h₁, h₂, hx⟩

end Bamler.SmoothFlow.ShrinkingRoundSphere

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **Consumer (FB-2, chart form, one chart)**: for an atlas chart `φ₀` and two chart times
`t, s₀`, the chart form applies to `φ₀` itself (the hypotheses hold for every atlas chart). -/
example {φ₀ : SpacetimeChart I 𝓜 𝓢.time} (hφ₀ : φ₀ ∈ 𝓢.atlas) {t s₀ : ℝ} (ht : t ∈ φ₀.times)
    (hs₀ : s₀ ∈ φ₀.times) (c₀ : φ₀.Carrier) :
    ∃ V : Set φ₀.Carrier, IsOpen V ∧ c₀ ∈ V ∧ ∃ θ : φ₀.Carrier → φ₀.Carrier,
      IsLocalDiffeomorphOn (𝓡 φ₀.dim) (𝓡 φ₀.dim) ∞ θ V ∧ InjOn θ V ∧
      ∀ c ∈ V, ∀ r (hr : r ∈ φ₀.times), r ∈ 𝓢.survivalTimes (φ₀ (c, ⟨t, ht⟩)) ∧
        𝓢.survivalPoint (φ₀ (c, ⟨t, ht⟩)) r = φ₀ (θ c, ⟨r, hr⟩) :=
  exists_flowBoxRep_chart hφ₀ ht c₀ φ₀.ordConnected_times ht
    (fun _ hr => (survivesTo_chart_of_mem_times hφ₀ c₀ ht hr).mem_survivalTimes) hs₀ hφ₀
    ⟨_, (survivesTo_chart_of_mem_times hφ₀ c₀ ht hs₀).survivalPoint_eq.symm⟩

/-- **Consumer (margin)**: if `P(x; A, -T)` is unscathed and `A' < A`, then for some `T' > T`
every point of `B_{g_t}(x, A')` moves along an integral curve of `∂_𝔱` on `[t - T', t] ∩ I`, a
window reaching strictly below `t - T` (when `I` does). -/
example {x : 𝓜} {A T A' : ℝ} (h : 𝓢.IsUnscathed x A T 0) (hA' : A' < A) :
    ∃ T' > T, ∀ y ∈ 𝓢.sliceBall x A',
      𝓢.IsWorldlineOn (𝓢.survivalPoint y) (Icc (𝓢.time x - T') (𝓢.time x) ∩ I) := by
  obtain ⟨T', hT', h'⟩ := h.exists_margin hA'
  refine ⟨T', hT', fun y hy => isWorldlineOn_survivalPoint ?_⟩
  simpa only [add_zero] using h'.2 y hy

/-- **Consumer (continuity)**: on an unscathed `P(x; A, -T)`, the survival map to any time `s`
of the window `[t - T, t] ∩ I` is continuous on the ball `B_{g_t}(x, A)`, and the points of
`𝓜_t` surviving until `s` form an open subset of `𝓜_t`. -/
example {x : 𝓜} {A T s : ℝ} (h : 𝓢.IsUnscathed x A T 0)
    (hs : s ∈ Icc (𝓢.time x - T) (𝓢.time x) ∩ I) :
    ContinuousOn (fun y => 𝓢.survivalPoint y s) (𝓢.sliceBall x A) ∧
      IsOpen {y : 𝓢.slice (𝓢.time x) | s ∈ 𝓢.survivalTimes y} :=
  ⟨continuousOn_survivalPoint (𝓢.sliceBall_subset_slice x A) fun y hy =>
      h.2 y hy (by simpa only [add_zero] using hs),
    isOpen_setOf_mem_survivalTimes _ _⟩

/-- **Consumer (the flow map on a product domain)**: on an unscathed `P(x; A, -T⁻, T⁺)`, the map
`(y, s) ↦ y(s)` is continuous on `B_{g_t}(x, A) × ([t - T⁻, t + T⁺] ∩ I)` (the product domain of
the remark after journal Definition 9.6). -/
example {x : 𝓜} {A Tm Tp : ℝ} (h : 𝓢.IsUnscathed x A Tm Tp) :
    ContinuousOn (fun p : 𝓜 × ℝ => 𝓢.survivalPoint p.1 p.2)
      (𝓢.sliceBall x A ×ˢ (Icc (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I)) :=
  (continuousOn_survivalPoint_prod (𝓢.time x)).mono fun p hp => ⟨hp.1.1, h.2 p.1 hp.1 hp.2⟩

/-- **Consumer (injectivity)**: two points of `B_{g_t}(x, A)` with the same position at a time `s`
of the window of an unscathed `P(x; A, -T)` are equal. -/
example {x : 𝓜} {A T s : ℝ} (h : 𝓢.IsUnscathed x A T 0)
    (hs : s ∈ Icc (𝓢.time x - T) (𝓢.time x) ∩ I) {y z : 𝓜} (hy : y ∈ 𝓢.sliceBall x A)
    (hz : z ∈ 𝓢.sliceBall x A) (hyz : 𝓢.survivalPoint y s = 𝓢.survivalPoint z s) : y = z := by
  have hs' : s ∈ Icc (𝓢.time x - T) (𝓢.time x + 0) ∩ I := by simpa only [add_zero] using hs
  exact eq_of_survivalPoint_eq (hy.1.trans hz.1.symm) (h.2 y hy hs') (h.2 z hz hs') hyz

/-- **Consumer (dimension along a worldline)**: if `φ₀(c₀, t)` survives until `s`, some atlas
chart contains its position at time `s`, and every such chart has the dimension of `φ₀`. -/
example {φ₀ : SpacetimeChart I 𝓜 𝓢.time} (hφ₀ : φ₀ ∈ 𝓢.atlas) {t s : ℝ} (ht : t ∈ φ₀.times)
    (c₀ : φ₀.Carrier) (hs : s ∈ 𝓢.survivalTimes (φ₀ (c₀, ⟨t, ht⟩))) :
    ∃ φ ∈ 𝓢.atlas, 𝓢.survivalPoint (φ₀ (c₀, ⟨t, ht⟩)) s ∈ range φ ∧ φ₀.dim = φ.dim := by
  obtain ⟨φ, hφ, hmem⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint (φ₀ (c₀, ⟨t, ht⟩)) s)
  exact ⟨φ, hφ, hmem, dim_eq_of_survivalPoint_mem_range hφ₀ ht c₀ hs hφ hmem⟩

end RicciFlow.Geometry.RicciFlowSpacetime

end
