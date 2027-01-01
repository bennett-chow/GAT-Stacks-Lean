/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceChartProof
import RicciFlow.Bamler.Structure.RicciFlowParallelGradientConstProof

/-! # (c-i) of (S3′-c): `Ψ_v` maps chart worldlines to worldlines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The child (c-i) `PastSliceActionWorldlineStatement` of
`CentredLimitSpacetimeSplittingPastSliceChartChildren.lean`, proved as `pastSliceActionWorldline`.

* `pastSliceWorldline_field_eq`: in a regular chart the slice field `Σₐ vₐ ∇^{g_σ}(y∞ₐ ∘ c_σ)`
  is the same at all open times `σ < -1/2` (`pastChartGradientTimeIndependent'_of_child` over
  the proved `ricciFlowParallelGradientConst`).
* `pastSliceWorldline_flow`: in a chart `c` through `b`, there are one curve `γ` and `ε > 0` with
  `Ψ_{r v}(c(b, σ)) = c(γ r, σ)` for all `|r| < ε` and all open times `σ < -1/2`: at each `σ`
  the set of such `r` is open and closed in `(-ε, ε)` (`PastSliceActionCore.integralCurve` at
  `γ r₀`, the action law and uniqueness of integral curves of the smooth field).
* `pastSliceWorldline_local`: near every open time `σ₁ < -1/2`, `σ ↦ Ψ_w(c(b, σ))` is a chart
  worldline `σ ↦ c'(b', σ)`; the set of `s ∈ ℝ` for which this holds at `w = s v` is open and
  closed (`pastSliceWorldline_flow` and chart compatibility).
* `pastSliceActionWorldline`: (c-i); the curve `σ ↦ Ψ_v(c(b, σ))` is a worldline of the regular
  part spacetime over the segment between `τ₀` and `τ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Operator (gradientFun gradientFun_contMDiffAt)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

section Worldline

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {yinf : Fin 2 → R.flow.SpaceTime → ℝ}
  {Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t}

/-- A chart point at an open time `< -1/2` is a past regular point. -/
theorem pastSliceWorldline_chart_mem (c : R.flow.RegularChart) (b : c.Carrier) {σ : ℝ}
    (hσ : σ ∈ c.openTimes) (hσl : σ < -1 / 2) :
    c.toSpaceTime (b, ⟨σ, hσ.1⟩) ∈ pastRegularPart R.flow :=
  ⟨(c.toRegularPartChart (b, ⟨σ, hσ⟩)).2, by simpa using hσl⟩

/-- The slice field of a chart is the same at all open times `< -1/2`. -/
theorem pastSliceWorldline_field_eq (htimes : R.times = Iic 0)
    (hids : PastChartIdentities' R.flow yinf) (c : R.flow.RegularChart) {σ σ' : ℝ}
    (hσ : σ ∈ c.openTimes) (hσ' : σ' ∈ c.openTimes) (hσl : σ < -1 / 2) (hσ'l : σ' < -1 / 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    pastChartSliceField R.flow yinf c hσ.1 v = pastChartSliceField R.flow yinf c hσ'.1 v := by
  funext p
  simp only [pastChartSliceField]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pastChartGradientTimeIndependent'_of_child ricciFlowParallelGradientConst R htimes yinf
    hids c σ σ' hσ hσ' hσl hσ'l a p]

/-- The slice field of a chart is smooth at open times `< -1/2`. -/
theorem pastSliceWorldline_field_contMDiffAt (hids : PastChartIdentities' R.flow yinf)
    (c : R.flow.RegularChart) {σ : ℝ} (hσ : σ ∈ c.openTimes) (hσl : σ < -1 / 2)
    (v : EuclideanSpace ℝ (Fin 2)) (p : c.Carrier) :
    ContMDiffAt (𝓡 c.dim) (𝓡 c.dim).tangent 1
      (fun x => (⟨x, pastChartSliceField R.flow yinf c hσ.1 v x⟩ :
        TangentBundle (𝓡 c.dim) c.Carrier)) p := by
  have h : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ContMDiffAt (𝓡 c.dim) (𝓡 c.dim).tangent ∞
      (fun x => (⟨x, v a • gradientFun (c.metric σ)
        (fun q => yinf a (c.toSpaceTime (q, ⟨σ, hσ.1⟩))) x⟩ :
          TangentBundle (𝓡 c.dim) c.Carrier)) p :=
    fun a _ => (gradientFun_contMDiffAt (c.metric σ)
      ((hids.2.2 c σ hσ.1 hσl a).contMDiffAt)).const_smul_section
  exact (ContMDiffAt.sum_section h).of_le (by simp)

/-- **One chart flow at all open times**: in a chart `c` through `b`, one curve `γ` and one
`ε > 0` give `Ψ_{r v}(c(b, σ)) = c(γ r, σ)` for `|r| < ε` at every open time `σ < -1/2`. -/
theorem pastSliceWorldline_flow (htimes : R.times = Iic 0)
    (hids : PastChartIdentities' R.flow yinf) (hΨ : PastSliceActionCore R.flow yinf Ψ)
    (c : R.flow.RegularChart) (b : c.Carrier) {σ₁ : ℝ} (hσ₁ : σ₁ ∈ c.openTimes)
    (hσ₁l : σ₁ < -1 / 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ (γ : ℝ → c.Carrier) (ε : ℝ), 0 < ε ∧ ∀ (σ : ℝ) (hσ : σ ∈ c.openTimes), σ < -1 / 2 →
      ∀ r ∈ Ioo (-ε) ε, pastSliceActionPoint Ψ (r • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ r, ⟨σ, hσ.1⟩) := by
  obtain ⟨γ, hγ0, hγ, -⟩ := hΨ.integralCurve c σ₁ hσ₁ hσ₁l b v
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hγ
  have hγs : ∀ s₀ ∈ Ioo (-ε) ε,
      IsMIntegralCurveAt γ (pastChartSliceField R.flow yinf c hσ₁.1 v) s₀ := by
    intro s₀ hs₀
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with t ht
    exact hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
  refine ⟨γ, ε, hε, fun σ hσ hσl => ?_⟩
  have hx : c.toSpaceTime (b, ⟨σ, hσ.1⟩) ∈ pastRegularPart R.flow :=
    pastSliceWorldline_chart_mem c b hσ hσl
  have hK : ∀ s₀ ∈ Ioo (-ε) ε, ∀ᶠ s in 𝓝 s₀,
      pastSliceActionPoint Ψ ((s - s₀) • v) (c.toSpaceTime (γ s₀, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s, ⟨σ, hσ.1⟩) := by
    intro s₀ hs₀
    obtain ⟨η, hη0, hη, hev⟩ := hΨ.integralCurve c σ hσ hσl (γ s₀) v
    rw [pastSliceWorldline_field_eq htimes hids c hσ hσ₁ hσl hσ₁l v] at hη
    have hγ' : IsMIntegralCurveAt (γ ∘ (· + s₀)) (pastChartSliceField R.flow yinf c hσ₁.1 v)
        0 := by
      simpa using (hγs s₀ hs₀).comp_add s₀
    have hE := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (pastSliceWorldline_field_contMDiffAt hids c hσ₁ hσ₁l v (η 0)) hη hγ'
      (by simp [hη0])
    have ht : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 0) := by
      simpa using (tendsto_id.sub_const s₀ : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀)
        (𝓝 (s₀ - s₀)))
    filter_upwards [ht.eventually (hev.and hE)] with s hs
    rw [hs.1, hs.2]
    simp
  have hopen : ∀ s₀ ∈ Ioo (-ε) ε,
      pastSliceActionPoint Ψ (s₀ • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s₀, ⟨σ, hσ.1⟩) → ∀ᶠ s in 𝓝 s₀,
      pastSliceActionPoint Ψ (s • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s, ⟨σ, hσ.1⟩) := by
    intro s₀ hs₀ h
    filter_upwards [hK s₀ hs₀] with s hs
    rw [← hs, ← h, ← pastSliceActionPoint_add_of_core hΨ hx, ← add_smul, sub_add_cancel]
  set U : Set ℝ := {r | ∀ᶠ s in 𝓝 r,
    pastSliceActionPoint Ψ (s • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
      c.toSpaceTime (γ s, ⟨σ, hσ.1⟩)} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun r hr => eventually_eventually_nhds.2 hr
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hU0 : (0 : ℝ) ∈ U := hopen 0 h0 (by
    rw [zero_smul, hγ0, pastSliceActionPoint_zero_of_core hΨ hx])
  have hcl : closure U ∩ Ioo (-ε) ε ⊆ U := by
    rintro s₀ ⟨hs₀c, hs₀⟩
    refine hopen s₀ hs₀ ?_
    obtain ⟨s, hsK, hsU⟩ := mem_closure_iff_nhds.1 hs₀c _ (hK s₀ hs₀)
    have hPs := (show s ∈ U from hsU).self_of_nhds
    have hK' : pastSliceActionPoint Ψ ((s - s₀) • v) (c.toSpaceTime (γ s₀, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s, ⟨σ, hσ.1⟩) := hsK
    rw [← hK'] at hPs
    have hsv : s₀ • v = -((s - s₀) • v) + s • v := by
      rw [sub_smul]
      abel
    rw [hsv, pastSliceActionPoint_add_of_core hΨ hx, hPs,
      pastSliceActionPoint_neg_of_core hΨ (pastSliceWorldline_chart_mem c (γ s₀) hσ hσl)]
  have hsub := isPreconnected_Ioo.subset_of_closure_inter_subset hUo ⟨0, h0, hU0⟩ hcl
  exact fun r hr => (hsub hr).self_of_nhds

/-- **`σ ↦ Ψ_w(c(b, σ))` is a chart worldline near `σ₁`**: there are a chart `c'` and `b'` with
`Ψ_w(c(b, σ)) = c'(b', σ)` for `σ` near `σ₁`, `σ` an open time `< -1/2` of `c` and of `c'`. -/
def PastSliceChartWorldlineNear {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t)
    (c : R.flow.RegularChart) (b : c.Carrier) (σ₁ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c' : R.flow.RegularChart) (b' : c'.Carrier), ∀ᶠ σ in 𝓝 σ₁,
    ∃ (hσ : σ ∈ c.openTimes) (hσ' : σ ∈ c'.openTimes), σ < -1 / 2 ∧
      pastSliceActionPoint Ψ w (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c'.toSpaceTime (b', ⟨σ, hσ'.1⟩)

/-- **The action along a chart worldline is a chart worldline**, near every open time
`σ₁ < -1/2`: the set of `s` with `PastSliceChartWorldlineNear` for `s w` is open and closed. -/
theorem pastSliceWorldline_local (htimes : R.times = Iic 0)
    (hids : PastChartIdentities' R.flow yinf) (hΨ : PastSliceActionCore R.flow yinf Ψ)
    (hcompat : ∀ φ ψ : R.flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (c : R.flow.RegularChart) (b : c.Carrier) {σ₁ : ℝ} (hσ₁ : σ₁ ∈ c.openTimes)
    (hσ₁l : σ₁ < -1 / 2) (w : EuclideanSpace ℝ (Fin 2)) :
    PastSliceChartWorldlineNear Ψ c b σ₁ w := by
  have hx₁ := pastSliceWorldline_chart_mem c b hσ₁ hσ₁l
  have hopen : IsOpen {s : ℝ | PastSliceChartWorldlineNear Ψ c b σ₁ (s • w)} := by
    refine isOpen_iff_mem_nhds.2 fun s₀ ⟨c', b', hev⟩ => ?_
    obtain ⟨-, hσ₁', -, -⟩ := hev.self_of_nhds
    obtain ⟨γ, ε, hε, hγ⟩ := pastSliceWorldline_flow htimes hids hΨ c' b' hσ₁' hσ₁l w
    filter_upwards [Ioo_mem_nhds (show s₀ - ε < s₀ by linarith)
      (show s₀ < s₀ + ε by linarith)] with s hs
    refine ⟨c', γ (s - s₀), hev.mono fun σ ⟨hσ, hσ', hσl, e⟩ => ⟨hσ, hσ', hσl, ?_⟩⟩
    have hsw : s • w = (s - s₀) • w + s₀ • w := by rw [← add_smul, sub_add_cancel]
    rw [hsw, pastSliceActionPoint_add_of_core hΨ (pastSliceWorldline_chart_mem c b hσ hσl), e]
    exact hγ σ hσ' hσl _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hclosed : closure {s : ℝ | PastSliceChartWorldlineNear Ψ c b σ₁ (s • w)} ⊆
      {s : ℝ | PastSliceChartWorldlineNear Ψ c b σ₁ (s • w)} := by
    intro s₀ hs₀
    have hy := pastSliceActionPoint_mem_of_core hΨ hx₁ (s₀ • w)
    obtain ⟨c'', hc''N, ⟨b'', t⟩, ht⟩ := mem_regularPart.1 hy.1
    have hyt : ((pastSliceActionPoint Ψ (s₀ • w) (c.toSpaceTime (b, ⟨σ₁, hσ₁.1⟩))).time : ℝ) =
        σ₁ := by
      simp [pastSliceActionPoint]
    have htt : (t : ℝ) = σ₁ := by
      have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) ht
      simp only [RegularChart.toSpaceTime_time] at h
      rw [h, hyt]
    have hσ₁'' : σ₁ ∈ c''.openTimes := ⟨by rw [← htt]; exact t.2, by rw [← hyt]; exact hc''N⟩
    obtain rfl : t = ⟨σ₁, hσ₁''.1⟩ := Subtype.ext htt
    obtain ⟨η, ε, hε, hη⟩ := pastSliceWorldline_flow htimes hids hΨ c'' b'' hσ₁'' hσ₁l (-w)
    obtain ⟨s, ⟨c', b', hev⟩, hds⟩ := Metric.mem_closure_iff.1 hs₀ ε hε
    have hr : s₀ - s ∈ Ioo (-ε) ε := by
      rw [Real.dist_eq, abs_lt] at hds
      constructor <;> linarith [hds.1, hds.2]
    obtain ⟨hσ₁c, hσ₁', hσ₁l', e₁⟩ := hev.self_of_nhds
    have hmeet : c'.toSpaceTime (b', ⟨σ₁, hσ₁'.1⟩) =
        c''.toSpaceTime (η (s₀ - s), ⟨σ₁, hσ₁''.1⟩) := by
      rw [← e₁, ← hη σ₁ hσ₁'' hσ₁l _ hr, ht, ← pastSliceActionPoint_add_of_core hΨ hx₁]
      congr 1
      rw [smul_neg, sub_smul]
      abel
    obtain ⟨χ, U, Jx, -, hbU, hχ, hJx, -, -, -, -, hcomm⟩ :=
      hcompat c' c'' (b', ⟨σ₁, hσ₁'⟩) (η (s₀ - s), ⟨σ₁, hσ₁''⟩) (Subtype.ext hmeet)
    have hJn : Jx ∈ 𝓝 σ₁ := by
      have hJx' : Jx ∈ 𝓝[R.times] σ₁ := hJx
      rwa [htimes, nhdsWithin_eq_nhds.2 (Iic_mem_nhds (by linarith : σ₁ < 0))] at hJx'
    have hχ' : χ b' = η (s₀ - s) := hχ
    have hJ'' := isOpen_openTimes_inter_Iio htimes c''
    refine ⟨c'', b'', ?_⟩
    filter_upwards [hev, hJn, hJ''.mem_nhds ⟨hσ₁'', hσ₁l⟩] with σ ⟨hσ, hσ', hσl, e⟩ hσJ hσ''
    refine ⟨hσ, hσ''.1, hσl, ?_⟩
    have hc : c'.toSpaceTime (b', ⟨σ, hσ'.1⟩) =
        c''.toSpaceTime (η (s₀ - s), ⟨σ, hσ''.1.1⟩) := by
      have h := congrArg Subtype.val (hcomm b' hbU σ hσ' hσ''.1 hσJ)
      rw [hχ'] at h
      exact h
    have hsw : s₀ • w = (s₀ - s) • w + s • w := by rw [← add_smul, sub_add_cancel]
    have hneg := pastSliceActionPoint_neg_of_core hΨ
      (pastSliceWorldline_chart_mem c'' b'' hσ''.1 hσl) (-((s₀ - s) • w))
    rw [neg_neg] at hneg
    rw [hsw, pastSliceActionPoint_add_of_core hΨ (pastSliceWorldline_chart_mem c b hσ hσl), e,
      hc, ← hη σ hσ''.1 hσl _ hr, smul_neg]
    exact hneg
  have h0 : PastSliceChartWorldlineNear Ψ c b σ₁ ((0 : ℝ) • w) := by
    refine ⟨c, b, ?_⟩
    filter_upwards [(isOpen_openTimes_inter_Iio htimes c).mem_nhds ⟨hσ₁, hσ₁l⟩] with σ hσ
    refine ⟨hσ.1, hσ.1, hσ.2, ?_⟩
    rw [zero_smul, pastSliceActionPoint_zero_of_core hΨ (pastSliceWorldline_chart_mem c b hσ.1
      hσ.2)]
  have huniv := isPreconnected_univ.subset_of_closure_inter_subset hopen ⟨0, mem_univ _, h0⟩
    (fun s hs => hclosed hs.1)
  simpa using huniv (mem_univ (1 : ℝ))

end Worldline

/-- **Child (c-i), proved**: `Ψ_v` commutes with `∂_𝔱` on chart worldlines. The curve
`σ ↦ Ψ_v(c(b, σ))` is a worldline of the regular part spacetime over the segment between `τ₀`
and `τ` (`pastSliceWorldline_local`), running from `x₀` to `Ψ_v(c(b, τ))`. -/
theorem pastSliceActionWorldline : PastSliceActionWorldlineStatement.{u} := by
  intro R H _ htimes yinf hids _ _ Ψ hΨ hI hIn hcompat c v b τ₀ τ h₀ h hτ₀ hτ x₀ hx₀
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  have hreg : ∀ σ (hσ : σ ∈ c.openTimes ∩ Iio (-1 / 2)),
      pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨σ, hσ.1.1⟩)) ∈ R.flow.regularPart :=
    fun σ hσ => hΨ.regular _ (pastSliceWorldline_chart_mem c b hσ.1 hσ.2) v
  classical
  let Γ : ℝ → R.flow.regularPart := fun σ =>
    if hσ : σ ∈ c.openTimes ∩ Iio (-1 / 2) then ⟨_, hreg σ hσ⟩ else x₀
  have hΓ : ∀ σ (hσ : σ ∈ c.openTimes ∩ Iio (-1 / 2)), (Γ σ : R.flow.SpaceTime) =
      pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨σ, hσ.1.1⟩)) := fun σ hσ => by
    simp only [Γ]
    split_ifs
    rfl
  have hseg : uIcc τ₀ τ ⊆ c.openTimes ∩ Iio (-1 / 2) :=
    (c.ordConnected_openTimes.inter ordConnected_Iio).uIcc_subset ⟨h₀, hτ₀⟩ ⟨h, hτ⟩
  have hx₀t : 𝓢.time x₀ = τ₀ := by
    change ((x₀ : R.flow.SpaceTime).time : ℝ) = τ₀
    rw [hx₀]
    simp [pastSliceActionPoint]
  have hW : 𝓢.IsWorldlineOn Γ (uIcc τ₀ τ) := by
    intro s hs
    have hsJ := hseg hs
    obtain ⟨c', b', hev⟩ := pastSliceWorldline_local htimes hids hΨ hcompat c b hsJ.1 hsJ.2 v
    refine ⟨c'.toRegularPartChart, ⟨c', rfl⟩, b', ?_⟩
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with σ ⟨hσ, hσ', hσl, e⟩
    refine ⟨hσ', Subtype.ext ?_⟩
    rw [hΓ σ ⟨hσ, hσl⟩]
    exact e
  have hS : 𝓢.SurvivesTo x₀ τ (Γ τ) := by
    refine ⟨Γ, ?_, ?_, rfl⟩
    · rw [hx₀t]
      exact hW
    · rw [hx₀t]
      exact Subtype.ext ((hΓ τ₀ ⟨h₀, hτ₀⟩).trans hx₀.symm)
  refine ⟨hS.mem_survivalTimes, ?_⟩
  rw [hS.survivalPoint_eq, hΓ τ ⟨h, hτ⟩]

end RicciFlow.Bamler.Structure
