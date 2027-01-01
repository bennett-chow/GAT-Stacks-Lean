/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LocalSurvivalProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableJoint

/-! # Two leaves of the local survival of Theorem 15.60

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.60
(`Thm_limit_from_static`, l.5453), the paragraph after Claim 15.65 (l.5515–5519), and
Theorem 2.4 (`Thm_XX_reg_determines_XX_intro`, l.512–521).

## `Thm1560KernelTranslationStatement` (proved here, `thm1560KernelTranslation`)

`K(x₀(t₀ + b); y(σ)) = K(x₀; y(σ - b))`, from `eq_K_dt_invariant` (l.5515–5517). Put
`f(β) = K(x₀(t₀ + β); y(σ - b + β))` on `[0, b]`.

1. `f` is continuous on `[0, b]`: the worldlines are continuous (`IsWorldlineOn.continuousOn`)
   and `K` is jointly continuous at time-ordered pairs with regular second entry
   (journal Theorem 9.12(f), `continuousAt_regularPartHeatKernel` and its `dim 0` case).
2. `f' = 0` on `(0, b)` (`thm1560_hasDerivAt_kernel_diag`): near `β`, both worldlines are chart
   lines `σ ↦ c(p, σ)` of regular charts (`survivalPoint_eq_chart_of_mem_times`), so
   `f(β') = G(t₀ + β', σ - b + β')` with `G(t, s) = K(c₁(p₁, t); c₀(p₀, s))`. `G` is jointly
   `C^∞` (journal Theorem 9.12(f), `contMDiffOn_regularPartHeatKernel_chartProd`), so
   `f'(β) = ∂₁G + ∂₂G`, and this is `0` by conclusion (2) of Theorem 15.60
   (`Thm1560KernelIdentity`, on the window `(σ - b - 1, 0)` of `exists_setting_restrict`).
3. The mean value theorem gives `f(b) = f(0)`.

## `Thm1560RegularSliceStatement` (proved here over one child)

`thm1560RegularSlice_of_singularSliceNull`: if `ν_{x_∞; s}(𝒮_s) = 0` (child
`Thm1560SingularSliceNullStatement`, Theorem 2.4(b)), then `𝒮_s ≠ 𝒳_s`, since `ν_{x_∞; s}` is a
probability measure; so `ℛ_s ≠ ∅`.

## Refutation notes

* The time `s < 0` lies in the time set `R.times = (-∞, 0]` of the limit; no extra hypothesis
  is needed. At `s = 0` the slice is `{x_∞}` and may be singular, which is why `s < 0`.
* `Thm1560RegularSliceStatement` carries no `Δ` hypothesis. In Section 15 the nullity of
  `𝒮_s` at every time is Theorem 15.28(b) for `Δ ≥ 3`; for the noncollapsed limits of this
  setting `Δ = 4` holds by `Cor_working_ass_holds` (l.5997), whence Theorem 2.4(b). The child
  is therefore stated without `Δ`, as is the leaf.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The translation identity -/

/-- **`K` is differentiable in the two chart times** (journal Theorem 9.12(f),
`contMDiffOn_regularPartHeatKernel_chartProd`): for regular charts `ψ`, `φ` and points `p`, `q`,
`(t, s) ↦ K(ψ(p, t); φ(q, s))` is differentiable at `(t, s)` when the open chart intervals are
neighbourhoods of `t` and `s`, `s < t` and `t < T ∈ I`. -/
theorem thm1560_differentiableAt_kernel_chartProd {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (ψ φ : F.RegularChart)
    (p : ψ.Carrier) (q : φ.Carrier) {t s T : ℝ} (hT : T ∈ I)
    (ht : ψ.openTimes ∈ 𝓝 t) (hs : φ.openTimes ∈ 𝓝 s) (hst : s < t) (htT : t < T) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ =>
      ψ.chartValue (fun x => φ.chartValue (F.regularPartHeatKernel x) w.2 q) w.1 p) (t, s) := by
  have hsm := contMDiffOn_regularPartHeatKernel_chartProd hI hIl ψ φ hT
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      ((𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 φ.dim))) ∞
      (fun w : ℝ × ℝ => ((w.1, p), (w.2, q))) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk (contMDiff_snd.prodMk contMDiff_const)
  have h := hsm.comp hg.contMDiffOn
    (s := {w : ℝ × ℝ | w.1 ∈ ψ.openTimes ∧ w.2 ∈ φ.openTimes ∧ w.2 < w.1 ∧ w.1 < T})
    (fun w hw => hw)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hU : {w : ℝ × ℝ | w.1 ∈ ψ.openTimes ∧ w.2 ∈ φ.openTimes ∧ w.2 < w.1 ∧ w.1 < T} ∈
      𝓝 (t, s) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds ht,
      continuous_snd.continuousAt.preimage_mem_nhds hs,
      (isOpen_lt continuous_snd continuous_fst).mem_nhds hst,
      (isOpen_lt continuous_fst continuous_const).mem_nhds htT] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  exact (h.contDiffOn.contDiffAt hU).differentiableAt (by simp)

/-- **The derivative of `β ↦ K(x(u + β); y(v + β))` vanishes** where both worldlines exist,
`v < u`, `u + β₀ < 0`, and conclusion (2) of Theorem 15.60 holds on a window `(a, 0)` with
`a < v + β₀`. Both worldlines are chart lines near `β₀`; the chain rule for the jointly smooth
chart representation of `K` gives the derivative `∂₁G + ∂₂G`, which is `0` by
`Thm1560KernelIdentity`. -/
theorem thm1560_hasDerivAt_kernel_diag {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    {a : ℝ} (hKI : Thm1560KernelIdentity F a) (x y : F.regularPart) {u v β₀ : ℝ}
    (hxu : u + β₀ ∈ (F.regularPartSpacetime hI hIn hc).survivalTimes x)
    (hyv : v + β₀ ∈ (F.regularPartSpacetime hI hIn hc).survivalTimes y)
    (hvu : v < u) (hav : a < v + β₀) (hu0 : u + β₀ < 0) (hT : (0 : ℝ) ∈ I)
    (hIu : I ∈ 𝓝 (u + β₀)) (hIv : I ∈ 𝓝 (v + β₀)) :
    HasDerivAt (fun β => F.regularPartHeatKernel
      ((F.regularPartSpacetime hI hIn hc).survivalPoint x (u + β) : F.SpaceTime)
      ((F.regularPartSpacetime hI hIn hc).survivalPoint y (v + β) : F.SpaceTime)) 0 β₀ := by
  set S := F.regularPartSpacetime hI hIn hc with hS
  obtain ⟨φ₁, ⟨d₁, rfl⟩, ⟨p₁, s₁, hs₁⟩, hp₁⟩ := S.exists_mem_range (S.survivalPoint x (u + β₀))
  obtain rfl : s₁ = u + β₀ :=
    (d₁.toRegularPartChart.time_eq_of_apply_eq hp₁).symm.trans (S.time_survivalPoint hxu)
  obtain ⟨φ₀, ⟨d₀, rfl⟩, ⟨p₀, s₀, hs₀⟩, hp₀⟩ := S.exists_mem_range (S.survivalPoint y (v + β₀))
  obtain rfl : s₀ = v + β₀ :=
    (d₀.toRegularPartChart.time_eq_of_apply_eq hp₀).symm.trans (S.time_survivalPoint hyv)
  -- both worldlines are chart lines
  have hX : ∀ r (hr : r ∈ d₁.openTimes), (S.survivalPoint x r : F.SpaceTime) =
      d₁.toSpaceTime (p₁, ⟨r, d₁.openTimes_subset hr⟩) := fun r hr =>
    congrArg Subtype.val (RicciFlow.Geometry.RicciFlowSpacetime.survivalPoint_eq_chart_of_mem_times
      (𝓢 := S) ⟨d₁, rfl⟩ hs₁ hp₁.symm (r := r) hr)
  have hY : ∀ r (hr : r ∈ d₀.openTimes), (S.survivalPoint y r : F.SpaceTime) =
      d₀.toSpaceTime (p₀, ⟨r, d₀.openTimes_subset hr⟩) := fun r hr =>
    congrArg Subtype.val (RicciFlow.Geometry.RicciFlowSpacetime.survivalPoint_eq_chart_of_mem_times
      (𝓢 := S) ⟨d₀, rfl⟩ hs₀ hp₀.symm (r := r) hr)
  have hO₁ : d₁.openTimes ∈ 𝓝 (u + β₀) := by
    have h := d₁.openTimes_mem_nhdsWithin _ hs₁
    rwa [nhdsWithin_eq_nhds.2 hIu] at h
  have hO₀ : d₀.openTimes ∈ 𝓝 (v + β₀) := by
    have h := d₀.openTimes_mem_nhdsWithin _ hs₀
    rwa [nhdsWithin_eq_nhds.2 hIv] at h
  have hint₁ : u + β₀ ∈ interior d₁.times :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset hO₁ d₁.openTimes_subset)
  have hint₀ : v + β₀ ∈ interior d₀.times :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset hO₀ d₀.openTimes_subset)
  -- the kernel identity at the two chart points
  have htx : S.time (S.survivalPoint x (u + β₀)) = u + β₀ := S.time_survivalPoint hxu
  have hty : S.time (S.survivalPoint y (v + β₀)) = v + β₀ := S.time_survivalPoint hyv
  have e₁ : d₁.toSpaceTime (p₁, ⟨u + β₀, interior_subset hint₁⟩) =
      (S.survivalPoint x (u + β₀) : F.SpaceTime) := (hX _ hs₁).symm
  have e₀ : d₀.toSpaceTime (p₀, ⟨v + β₀, interior_subset hint₀⟩) =
      (S.survivalPoint y (v + β₀) : F.SpaceTime) := (hY _ hs₀).symm
  have hreg₁ : d₁.toSpaceTime (p₁, ⟨u + β₀, interior_subset hint₁⟩) ∈ thm1550Reg F a := by
    rw [e₁]
    refine ⟨(S.survivalPoint x (u + β₀)).2, ?_, ?_⟩
    · change a < S.time (S.survivalPoint x (u + β₀))
      rw [htx]
      linarith
    · change S.time (S.survivalPoint x (u + β₀)) < 0
      rw [htx]
      exact hu0
  have hreg₀ : d₀.toSpaceTime (p₀, ⟨v + β₀, interior_subset hint₀⟩) ∈ thm1550Reg F a := by
    rw [e₀]
    refine ⟨(S.survivalPoint y (v + β₀)).2, ?_, ?_⟩
    · change a < S.time (S.survivalPoint y (v + β₀))
      rw [hty]
      exact hav
    · change S.time (S.survivalPoint y (v + β₀)) < 0
      rw [hty]
      linarith
  obtain ⟨k₁, k₀, hk₁, hk₀, hsum⟩ :=
    hKI d₁ d₀ (u + β₀) (v + β₀) hint₁ hint₀ (by linarith) p₁ p₀ hreg₁ hreg₀
  -- the chart representation and its derivative
  set G : ℝ × ℝ → ℝ := fun w =>
    d₁.chartValue (fun z => d₀.chartValue (F.regularPartHeatKernel z) w.2 p₀) w.1 p₁ with hG
  have hGd : DifferentiableAt ℝ G (u + β₀, v + β₀) :=
    thm1560_differentiableAt_kernel_chartProd hI hIl d₁ d₀ p₁ p₀ hT hO₁ hO₀ (by linarith) hu0
  have hL := hGd.hasFDerivAt
  set L := fderiv ℝ G (u + β₀, v + β₀) with hLdef
  have hp1 : HasDerivAt (fun r : ℝ => (r, v + β₀)) ((1 : ℝ), (0 : ℝ)) (u + β₀) :=
    (hasDerivAt_id' (u + β₀)).prodMk (hasDerivAt_const (u + β₀) (v + β₀))
  have hp0 : HasDerivAt (fun r : ℝ => (u + β₀, r)) ((0 : ℝ), (1 : ℝ)) (v + β₀) :=
    (hasDerivAt_const (v + β₀) (u + β₀)).prodMk (hasDerivAt_id' (v + β₀))
  have h1 : HasDerivAt (fun r => G (r, v + β₀)) (L (1, 0)) (u + β₀) :=
    (hL.comp_hasDerivAt (u + β₀) hp1 :)
  have h0 : HasDerivAt (fun r => G (u + β₀, r)) (L (0, 1)) (v + β₀) :=
    (hL.comp_hasDerivAt (v + β₀) hp0 :)
  have hf1 : (fun r => G (r, v + β₀)) = fun σ => d₁.chartValue (fun z =>
      F.regularPartHeatKernel z (d₀.toSpaceTime (p₀, ⟨v + β₀, interior_subset hint₀⟩))) σ p₁ :=
    funext fun r => congrArg (fun f => d₁.chartValue f r p₁)
      (funext fun z => RegularChart.chartValue_of_mem d₀ _ (interior_subset hint₀) p₀)
  have hf0 : (fun r => G (u + β₀, r)) = fun σ => d₀.chartValue (fun z =>
      F.regularPartHeatKernel (d₁.toSpaceTime (p₁, ⟨u + β₀, interior_subset hint₁⟩)) z) σ p₀ :=
    funext fun r => RegularChart.chartValue_of_mem d₁ _ (interior_subset hint₁) p₁
  rw [hf1] at h1
  rw [hf0] at h0
  have hd1 : k₁ = L (1, 0) := hk₁.unique h1
  have hd0 : k₀ = L (0, 1) := hk₀.unique h0
  have hpd : HasDerivAt (fun β : ℝ => (u + β, v + β)) ((1 : ℝ), (1 : ℝ)) β₀ :=
    ((hasDerivAt_id' β₀).const_add u).prodMk ((hasDerivAt_id' β₀).const_add v)
  have hdiag : HasDerivAt (fun β => G (u + β, v + β)) (L (1, 1)) β₀ :=
    (hL.comp_hasDerivAt β₀ hpd :)
  have hzero : L (1, 1) = 0 := by
    rw [show ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      ← hd1, ← hd0, hsum]
  rw [hzero] at hdiag
  refine hdiag.congr_of_eventuallyEq ?_
  have hm1 : ∀ᶠ β in 𝓝 β₀, u + β ∈ d₁.openTimes :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hO₁
  have hm0 : ∀ᶠ β in 𝓝 β₀, v + β ∈ d₀.openTimes :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hO₀
  filter_upwards [hm1, hm0] with β hb1 hb0
  rw [hX _ hb1, hY _ hb0]
  exact ((RegularChart.chartValue_of_mem d₁ _ (d₁.openTimes_subset hb1) p₁).trans
    (RegularChart.chartValue_of_mem d₀ _ (d₀.openTimes_subset hb0) p₀)).symm

/-- **The translation identity `K(x₀(t₀ + b); y(σ)) = K(x₀; y(σ - b))`**
(`Thm1560KernelTranslationStatement`; Bamler III, l.5515–5517, from `eq_K_dt_invariant`). -/
theorem thm1560KernelTranslation : Thm1560KernelTranslationStatement.{u} E := by
  intro _ hRic hK Y Z hlim hB φ R C hZ hI hIn hcompat x₀ y b σ hb hb0 hx hy hσ
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS
  set t₀ : ℝ := ((x₀ : R.flow.SpaceTime).time : ℝ) with ht₀
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hnhds : ∀ s : ℝ, s < 0 → R.times ∈ 𝓝 s := fun s h => by
    rw [hZ.2.1]
    exact Iic_mem_nhds h
  -- the window `(σ - b - 1, 0)` and conclusion (2) on it
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim (σ - b - 1)
  obtain ⟨hlt, hSet⟩ := hN N le_rfl
  have hKI := hK Y Z hlim hB φ R C hZ (σ - b - 1) N hlt hSet
    (hRic Y Z hlim hB φ R C hZ (σ - b - 1) N hlt hSet)
  -- the function `f(β) = K(x₀(t₀ + β); y(σ - b + β))`
  set f : ℝ → ℝ := fun β => R.flow.regularPartHeatKernel
    (S.survivalPoint x₀ (t₀ + β) : R.flow.SpaceTime)
    (S.survivalPoint y (σ - b + β) : R.flow.SpaceTime) with hfdef
  have hxs : ∀ β ∈ Icc (0 : ℝ) b, t₀ + β ∈ S.survivalTimes x₀ := fun β hβ =>
    hx ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hys : ∀ β ∈ Icc (0 : ℝ) b, σ - b + β ∈ S.survivalTimes y := fun β hβ =>
    hy ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have key : f b = f 0 := by
    rcases hb.eq_or_lt with h | hbpos
    · rw [← h]
    -- continuity on `[0, b]`
    have hXc : ContinuousOn (fun β => (S.survivalPoint x₀ (t₀ + β) : R.flow.SpaceTime))
        (Icc 0 b) := by
      have hw := (RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint
        (𝓢 := S) hx).continuousOn
      exact continuous_subtype_val.comp_continuousOn
        (hw.comp (continuous_const.add continuous_id).continuousOn fun β hβ =>
          ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
    have hYc : ContinuousOn (fun β => (S.survivalPoint y (σ - b + β) : R.flow.SpaceTime))
        (Icc 0 b) := by
      have hw := (RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint
        (𝓢 := S) hy).continuousOn
      exact continuous_subtype_val.comp_continuousOn
        (hw.comp (continuous_const.add continuous_id).continuousOn fun β hβ =>
          ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
    have hKc : ∀ β ∈ Icc (0 : ℝ) b, ContinuousAt
        (fun z : R.flow.SpaceTime × R.flow.SpaceTime => R.flow.regularPartHeatKernel z.1 z.2)
        ((S.survivalPoint x₀ (t₀ + β) : R.flow.SpaceTime),
          (S.survivalPoint y (σ - b + β) : R.flow.SpaceTime)) := by
      intro β hβ
      have htx : S.time (S.survivalPoint x₀ (t₀ + β)) = t₀ + β :=
        S.time_survivalPoint (hxs β hβ)
      have hty : S.time (S.survivalPoint y (σ - b + β)) = σ - b + β :=
        S.time_survivalPoint (hys β hβ)
      have hlt' : (((S.survivalPoint y (σ - b + β) : R.flow.regularPart) :
          R.flow.SpaceTime).time : ℝ) <
          ((S.survivalPoint x₀ (t₀ + β) : R.flow.SpaceTime).time : ℝ) := by
        change S.time _ < S.time _
        rw [htx, hty]
        linarith
      obtain ⟨φ', hφt, hφr⟩ := (S.survivalPoint y (σ - b + β)).2
      rcases Nat.eq_zero_or_pos φ'.dim with h0 | hpos
      · exact continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl ⟨φ', h0, hφt, hφr⟩ hlt'
      · exact continuousAt_regularPartHeatKernel hI hIl hpos ⟨φ', rfl, hφt, hφr⟩ hlt'
    have hcont : ContinuousOn f (Icc 0 b) := fun β hβ =>
      (hKc β hβ).comp_continuousWithinAt (f := fun β' =>
        ((S.survivalPoint x₀ (t₀ + β') : R.flow.SpaceTime),
          (S.survivalPoint y (σ - b + β') : R.flow.SpaceTime))) ((hXc β hβ).prodMk (hYc β hβ))
    -- vanishing derivative on `(0, b)`
    have hderiv : ∀ β ∈ Ioo (0 : ℝ) b, HasDerivAt f 0 β := by
      intro β hβ
      exact thm1560_hasDerivAt_kernel_diag hI hIn hIl hcompat hKI x₀ y (u := t₀) (v := σ - b)
        (β₀ := β) (hxs β (Ioo_subset_Icc_self hβ)) (hys β (Ioo_subset_Icc_self hβ))
        (by linarith) (by linarith [hβ.1]) (by linarith [hβ.2]) (hmem 0 le_rfl)
        (hnhds _ (by linarith [hβ.2])) (hnhds _ (by linarith [hβ.2]))
    obtain ⟨c, -, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hbpos hcont hderiv
    have h2 : (f b - f 0) / (b - 0) = 0 := hc'.symm
    rcases div_eq_zero_iff.1 h2 with h2 | h2
    · linarith
    · exact absurd h2 (by linarith)
  have hx₀ : S.survivalPoint x₀ t₀ = x₀ := S.survivalPoint_time x₀
  calc R.flow.regularPartHeatKernel (S.survivalPoint x₀ (t₀ + b) : R.flow.SpaceTime)
        (S.survivalPoint y σ : R.flow.SpaceTime) = f b := by
        simp only [hfdef, sub_add_cancel]
    _ = f 0 := key
    _ = _ := by simp only [hfdef, add_zero, hx₀]

/-! ## The nonemptiness of the regular slices -/

variable (E) in
/-- **Child: every slice `𝒮_s`, `s < 0`, of the singular part is `ν_{x_∞; s}`-null** (Bamler III,
Theorem 2.4(b), `Thm_XX_reg_determines_XX_intro`, l.512–518; in Section 15, Theorem 15.28(b),
`Thm_SS_dimension_bound_limit`, l.4996, at every `t ∈ I_∞ ∖ {0}` once `Δ ≥ 3`).

*Why true.* The limit-row setting is the setting of Subsection 15.1 (compact `n`-dimensional
flows, `𝒩_{x_i, 0}(1) ≥ -Y`, `F`-convergence to a future continuous, `H_n`-concentrated limit
with `𝒳_0 = {x_∞}` over `(-∞, 0]`). Assumption 15.6 holds with `Δ = 4` there
(`Cor_working_ass_holds`, l.5997), so Theorem 15.28(b) gives that `𝒮*_s` has measure zero
(Definition 3.19) for every `s < 0`; `𝒮 = 𝒮*` (`Cor_RRstar_RR`, l.5264), and the conjugate heat
flow `ν_{x_∞; ·}` of the pair is one of the measures of Definition 3.19 (`ν_{x_∞; s}` with the
later point `x_∞`). -/
def Thm1560SingularSliceNullStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (s : ℝ) (hs : s ∈ R.times), s < 0 →
        (R.conjugate.probability ⟨s, hs⟩ : Measure (R.flow.Slice ⟨s, hs⟩))
          {x | (⟨⟨s, hs⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = 0

/-- **`ℛ_s ≠ ∅` for `s < 0`** (`Thm1560RegularSliceStatement`) over the nullity of `𝒮_s`: a
probability measure does not vanish on the whole slice. -/
theorem thm1560RegularSlice_of_singularSliceNull
    (h : Thm1560SingularSliceNullStatement.{u} E) : Thm1560RegularSliceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ s hs
  have hsR : s ∈ R.times := by rw [hZ.2.1]; exact hs.le
  have h0 := h Y Z hlim φ R C hZ s hsR hs
  by_contra hne
  push Not at hne
  have huniv : {x | (⟨⟨s, hsR⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    change _ ∉ R.flow.regularPart
    exact fun hx => hne _ hx rfl
  rw [huniv, measure_univ] at h0
  exact one_ne_zero h0

/-- **`Thm1560NoEarlyDeathStatement` over the nullity of the singular slices**, with the
translation identity proved. -/
theorem thm1560NoEarlyDeath_of_singularSliceNull
    (h : Thm1560SingularSliceNullStatement.{u} E) : Thm1560NoEarlyDeathStatement.{u} E :=
  thm1560NoEarlyDeath_of_children thm1560KernelTranslation
    (thm1560RegularSlice_of_singularSliceNull h)

end RicciFlow.Bamler.Structure
