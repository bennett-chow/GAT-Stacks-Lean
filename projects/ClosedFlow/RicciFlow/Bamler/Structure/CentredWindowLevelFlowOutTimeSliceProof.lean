/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutClosedProof
import RicciFlow.Bamler.Structure.RegularChartWorldlineUniqueProof

/-! # (AC-L-i-b), proved: time uniformity of the window flow-out

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7143 (the flow of `∂_𝔱` on the window). Proves the frozen (AC-L-i-b)
`CentredWindowLevelFlowOutTimeSliceStatement` (`CentredWindowLevelFlowOutClosedProof.lean`).

Proof. Let `w'` be a regular point at a window time `τ` in the closure of the flow-out. Take a
regular chart `c_w` through `w' = c_w(b_w, τ)` whose interval contains `(τ - δ, τ + δ)`, with
`t₀ < τ - δ` and `τ + δ < -1/2` for a fixed `t₀ ∈ (-3/4, τ)`. Given an open `o ∋ w'`, the
flow-out meets the open set `c_w(U × (τ - δ, τ + δ))`, `U = {b | c_w(b, τ) ∈ o}`, in a point
`x = c_w(b, s) = c'(β, s)` with `c'(β, -1/2) = c(q', -1/2)`, `q' ∈ Σ⁰`. The chart `c''` of
`hsurv` for `q'` at the time `t₀` carries the worldline of `q'` over `[t₀, -1/2]`. Worldline
uniqueness (`regularChart_worldline_eq_of_eq`; transitions are time independent by
`H`-concentration) gives `c''(q'', s) = x` on `[s, -1/2]` (against `c'`) and then
`c''(q'', τ) = c_w(b, τ) ∈ o` on `uIcc s τ` (against `c_w`). The point `c''(q'', τ)` lies in the
flow-out at time `τ` by the definition, with the chart `c''` itself.

No survival beyond the hypotheses is used: the worldline of `q'` over `[t₀, -1/2]` is `hsurv`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(AC-L-i-b), proved.** -/
theorem centredWindowLevelFlowOutTimeSlice :
    CentredWindowLevelFlowOutTimeSliceStatement.{u} E := by
  intro _ _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ κ _ c₀ q₀ hq₀ hc₀d hc₀t _ κ' _ c q
    hq yinf _ hint _ _ _ _ _ _ hsurv Lc _ ψ _ yS _ _ _ ξ _ u' Ψ _ _ w' hw't hw'cl
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hreg : ∀ q₁ : c.Carrier, R.flow.IsRegularPoint (c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) :=
    fun q₁ => c.isRegularPoint (q₁, ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  set τw : ℝ := ((w' : R.flow.SpaceTime).time : ℝ) with hτw
  -- the chart `c_w` at `w'`
  obtain ⟨cw, hcwn, ⟨bw, sw⟩, hw⟩ := w'.2
  have hswτ : (sw : ℝ) = τw := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hw
  have hcwN : cw.times ∈ 𝓝 τw := by
    have hRt : R.times ∈ 𝓝 τw := by
      rw [hlim.2.1]
      exact Iic_mem_nhds (show τw < 0 by linarith [hw't.2])
    rw [nhdsWithin_eq_nhds.2 hRt] at hcwn
    exact hcwn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hcwN
  rw [Real.ball_eq_Ioo] at hball
  set t₀ : ℝ := (τw + -3 / 4) / 2 with ht₀
  have ht₀l : -3 / 4 < t₀ := by rw [ht₀]; linarith [hw't.1]
  have ht₀r : t₀ < τw := by rw [ht₀]; linarith [hw't.1]
  set d : ℝ := min ε (min (τw - t₀) (-1 / 2 - τw)) with hd
  have hd0 : 0 < d := lt_min hε (lt_min (by linarith) (by linarith [hw't.2]))
  have hdε : d ≤ ε := min_le_left _ _
  have hdt : d ≤ τw - t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : d ≤ -1 / 2 - τw := (min_le_right _ _).trans (min_le_right _ _)
  set V : Set ℝ := Ioo (τw - d) (τw + d) with hV
  have hVcw : V ⊆ cw.times := fun s hs =>
    hball ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hVt : V ⊆ Ioo t₀ (-1 / 2) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hτV : τw ∈ V := ⟨by linarith, by linarith⟩
  rw [mem_closure_iff]
  intro o ho hwo
  set U : Set cw.Carrier := {b | cw.toSpaceTime (b, sw) ∈ o} with hU
  have hUo : IsOpen U :=
    ho.preimage (cw.isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hTo : IsOpen {s : cw.times | (s : ℝ) ∈ V} := isOpen_Ioo.preimage continuous_subtype_val
  have hWo : IsOpen (cw.toSpaceTime '' (U ×ˢ {s : cw.times | (s : ℝ) ∈ V})) :=
    cw.isOpenEmbedding_toSpaceTime.isOpenMap _ (hUo.prod hTo)
  have hwW : (w' : R.flow.SpaceTime) ∈ cw.toSpaceTime '' (U ×ˢ {s : cw.times | (s : ℝ) ∈ V}) :=
    ⟨(bw, sw), ⟨show cw.toSpaceTime (bw, sw) ∈ o from hw ▸ hwo, show (sw : ℝ) ∈ V from
      hswτ ▸ hτV⟩, hw⟩
  obtain ⟨_, ⟨⟨bk, sk⟩, ⟨hbU, hsV⟩, hk⟩, x, ⟨_, c', β, τ, h₁, q', hsub, hcx, hend, hq'c, hq'0⟩,
    rfl⟩ := mem_closure_iff.1 hw'cl _ hWo hwW
  have hτsk : (τ : ℝ) = sk := by
    have h1 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hcx
    have h2 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hk
    simp only [RegularChart.toSpaceTime_time] at h1 h2
    exact h1.trans h2.symm
  have hsV' : (τ : ℝ) ∈ V := hτsk ▸ hsV
  have hτt := hVt hsV'
  -- the chart of `hsurv` for `q'` at the time `t₀`
  obtain ⟨c'', q'', h₁'', -, hsub'', hend''⟩ :=
    hsurv q' hq'0 t₀ ⟨ht₀l, by linarith⟩
  rw [uIcc_of_le (by linarith)] at hsub''
  rw [uIcc_of_le hτt.2.le] at hsub
  have h12' : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (β, ⟨-1 / 2, h₁⟩) (hend ▸ hreg q')
  have h12'' : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (q'', ⟨-1 / 2, h₁''⟩) (hend'' ▸ hreg q')
  have hτ' : (τ : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (β, τ) (hcx ▸ x.2)
  have hO'' : Ioo t₀ (-1 / 2) ⊆ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans hsub'')
  have hsub₁ : Icc (τ : ℝ) (-1 / 2) ⊆ c''.times :=
    (Icc_subset_Icc hτt.1.le le_rfl).trans hsub''
  -- step 1: `c''(q'', τ) = x`
  have hx'' : c''.toSpaceTime (q'', ⟨τ, hsub₁ ⟨le_rfl, hτt.2.le⟩⟩) = x := by
    have := regularChart_worldline_eq_of_eq hTI c'' c' hsub₁ hsub (hO'' hτt) h12'' hτ' h12'
      (s₀ := -1 / 2) (s₁ := τ) (p := q'') (q := β) ⟨hτt.2.le, le_rfl⟩ ⟨le_rfl, hτt.2.le⟩
      (hend''.trans hend.symm)
    exact this.trans hcx
  -- step 2: `c''(q'', τw) = c_w(bk, τw)`
  have hJ : uIcc (τ : ℝ) τw ⊆ V := ordConnected_Ioo.uIcc_subset hsV' hτV
  have hJcw : Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) ⊆ cw.times := hJ.trans hVcw
  have hJ'' : Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) ⊆ c''.times :=
    hJ.trans (hVt.trans (Ioo_subset_Icc_self.trans hsub''))
  have hOcw : V ⊆ cw.openTimes := regularChart_Ioo_subset_openTimes cw hVcw
  have hmin : min (τ : ℝ) τw ∈ V := hJ ⟨le_rfl, min_le_max⟩
  have hmax : max (τ : ℝ) τw ∈ V := hJ ⟨min_le_max, le_rfl⟩
  have hτJ : (τ : ℝ) ∈ Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hτwJ : τw ∈ Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hP : c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩) = cw.toSpaceTime (bk, ⟨τw, hJcw hτwJ⟩) := by
    refine regularChart_worldline_eq_of_eq hTI c'' cw hJ'' hJcw (hO'' (hVt hmin))
      (hO'' (hVt hmax)) (hOcw hmin) (hOcw hmax) hτJ hτwJ ?_
    refine hx''.trans (hk.symm.trans ?_)
    congr 2
    exact Subtype.ext hτsk.symm
  have hskw : (⟨τw, hJcw hτwJ⟩ : cw.times) = sw := Subtype.ext hswτ.symm
  have hPreg : R.flow.IsRegularPoint (c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩)) := by
    rw [hP]
    exact cw.isRegularPoint _ hcwn
  refine ⟨_, ?_, ⟨c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩), hPreg⟩,
    ⟨⟨hw't, c'', q'', ⟨τw, hJ'' hτwJ⟩, h₁'', q', ?_, rfl, hend'', hq'c, hq'0⟩, Subtype.ext rfl⟩,
    rfl⟩
  · change c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩) ∈ o
    rw [hP, hskw]
    exact hbU
  · rw [uIcc_of_le hw't.2.le]
    exact (Icc_subset_Icc ht₀r.le le_rfl).trans hsub''

end RicciFlow.Bamler.Structure
