/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CutoffGraphFlowLineProof

/-! # JF: joint continuity of the backward flow map of `∂_𝔱 - ∇f` (Theorem 15.69), and CT-M

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (TeX l.5559–5566),
transplanted to `∂_𝔱 - ∇f` at TeX l.5722–5724. This file proves the frozen child
`Thm1569FlowMapJointContinuityStatement` (`Thm1569CutoffGraphFlowLineProof.lean`) as
`thm1569FlowMapJointContinuity`, with no open children, and hence CT-M
`Thm1569CutoffGraphMeasurableStatement'` (`thm1569CutoffGraphMeasurable'`).

## Proof

1. *Jointly continuous flow box* (`thm1569_localFlowBox_joint`): the flow box
   `thm1569_localFlowBox`, with `(x', r) ↦ Ψ x' r` continuous on `{x' ∈ U, |r - 𝔱(x')| < ε}`,
   since the chart flow `Φ` of `exists_smooth_timeDependent_localFlow_fd` is jointly smooth.
2. *Continuity at the end time* (`thm1569_flowMap_continuousAt`): the continuity method of
   `thm1569_isOpen_survivors` along `[s, s₀]`, returned in full: a slice neighbourhood of `y₀`
   flows to `s₀`, with endpoint `G₁ y` continuous at `y₀`.
3. *Joint continuity*: `G (y, t) = Ψ (G₁ y) t` with the joint flow box at `β₀ s₀`; the flow line
   from `y` is glued with `Ψ (G₁ y)` near `s₀` (`thm1569_flowLine_eqOn`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Flow

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- **Jointly continuous local flow box of `∂_𝔱 - ∇f`.** As `thm1569_localFlowBox`, with the
flow `(x', r) ↦ Ψ x' r` jointly continuous on `{(x', r) : x' ∈ U, |r - 𝔱(x')| < ε}`: in a regular
chart `Ψ x' r = c(Φ (κ x') (r - 𝔱(x')), r)` with `Φ` jointly smooth. -/
theorem thm1569_localFlowBox_joint (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {x : R.flow.SpaceTime} (hx : x ∈ R.flow.regularPart) (hx0 : (x.time : ℝ) < 0) :
    ∃ U : Set R.flow.SpaceTime, IsOpen U ∧ x ∈ U ∧ ∃ ε > (0 : ℝ),
      ∃ Ψ : R.flow.SpaceTime → ℝ → R.flow.SpaceTime,
        (∀ x' ∈ U, Ψ x' x'.time = x' ∧ Ioo ((x'.time : ℝ) - ε) (x'.time + ε) ⊆ Iio 0 ∧
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) (Ψ x')
            (Ioo ((x'.time : ℝ) - ε) (x'.time + ε))) ∧
        ContinuousOn (fun p : R.flow.SpaceTime × ℝ => Ψ p.1 p.2)
          {p | p.1 ∈ U ∧ |p.2 - (p.1.time : ℝ)| < ε} := by
  classical
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hx
  have hxσ : (x.time : ℝ) = t := by rw [← hp]; rfl
  have hσ0 : (t : ℝ) < 0 := hxσ ▸ hx0
  have hcn : c.times ∈ 𝓝 (t : ℝ) := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← hxσ]
    exact hcN
  have hint : (t : ℝ) ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
  obtain ⟨a, b, ha, hb, hab, hsm, hF⟩ := thm1569_chartWindow hT n hx₀ c hint hσ0
  set V : ℝ → (q : c.Carrier) → TangentSpace (𝓡 c.dim) q := fun τ q =>
    -gradientFun (c.metric τ) (c.chartValue (thm1569Potential R.flow n x₀) τ) q with hV
  have hVs := thm1569_negGradient_contMDiffOn hsm hF
  obtain ⟨W, hWo, hzW, ε, hε, Φ, hΦ0, hΦ, hΦs⟩ :=
    exists_smooth_timeDependent_localFlow_fd (V := V) (isOpen_Ioo.prod isOpen_univ) hVs
      (z₀ := ((t : ℝ), p)) ⟨⟨ha, hb⟩, mem_univ _⟩
  have : Nonempty (c.Carrier × c.times) := ⟨(p, t)⟩
  set H := c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime with hH
  set sw : c.Carrier × c.times → ℝ × c.Carrier := fun w => ((w.2 : ℝ), w.1) with hsw
  have hswc : Continuous sw := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  set κ : R.flow.SpaceTime → ℝ × c.Carrier := fun x' => sw (H.symm x') with hκ
  set U := H.target ∩ H.symm ⁻¹' (sw ⁻¹' W) with hU
  have hUo : IsOpen U := H.isOpen_inter_preimage_symm (hWo.preimage hswc)
  have htgt : ∀ x' ∈ U, x' ∈ range c.toSpaceTime := fun x' hx' => by
    have h := hx'.1
    rwa [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  have hinv : ∀ x' ∈ U, c.toSpaceTime (H.symm x') = x' := fun x' hx' =>
    c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c.toSpaceTime (htgt x' hx')
  have htime : ∀ x' ∈ U, (κ x').1 = (x'.time : ℝ) := fun x' hx' =>
    (c.toSpaceTime_time _).symm.trans (congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ))
      (hinv x' hx'))
  have hκW : ∀ x' ∈ U, κ x' ∈ W := fun x' hx' => hx'.2
  have hxU : x ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨_, hp⟩
    · change sw (H.symm x) ∈ W
      rw [← hp, hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hzW
  -- the times reached from `U`
  have hIv : ∀ x' ∈ U, ∀ τ ∈ Ioo ((x'.time : ℝ) - ε) (x'.time + ε),
      τ - (κ x').1 ∈ Ioo (-ε) ε ∧ τ ∈ interior c.times ∩ Iio 0 := by
    intro x' hx' τ hτ
    have h1 : τ - (κ x').1 ∈ Ioo (-ε) ε := by
      rw [htime x' hx']; constructor <;> linarith [hτ.1, hτ.2]
    refine ⟨h1, hab ?_⟩
    have h2 := ((hΦ (κ x') (hκW x' hx') _ h1).1).1
    rwa [add_sub_cancel] at h2
  let Ψ : R.flow.SpaceTime → ℝ → R.flow.SpaceTime := fun x' r =>
    if h : r ∈ c.times then c.toSpaceTime (Φ (κ x') (r - (κ x').1), ⟨r, h⟩) else x'
  have hΨ : ∀ x' r (h : r ∈ c.times),
      Ψ x' r = c.toSpaceTime (Φ (κ x') (r - (κ x').1), ⟨r, h⟩) :=
    fun x' r h => by simp only [Ψ, dite_eq_left h]
  refine ⟨U, hUo, hxU, ε, hε, Ψ, fun x' hx' => ⟨?_, ?_, ?_⟩, ?_⟩
  · have hm : ((H.symm x').2 : ℝ) ∈ c.times := (H.symm x').2.2
    rw [← htime x' hx']
    change Ψ x' ((H.symm x').2 : ℝ) = x'
    rw [hΨ x' _ hm]
    have h0 : ((H.symm x').2 : ℝ) - (κ x').1 = 0 := sub_self _
    rw [h0, hΦ0 _ (hκW x' hx')]
    exact hinv x' hx'
  · exact fun τ hτ => (hIv x' hx' τ hτ).2.2
  · refine thm1569_isFlowLine_of_chart hT hx₀ hcompat c isOpen_Ioo
      (fun τ hτ => (hIv x' hx' τ hτ).2) (β := fun τ => Φ (κ x') (τ - (κ x').1)) ?_
      (fun τ _ h => hΨ x' τ h)
    intro τ hτ
    obtain ⟨h1, -⟩ := hIv x' hx' τ hτ
    have hd := (hΦ (κ x') (hκW x' hx') _ h1).2
    rw [add_sub_cancel] at hd
    have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - (κ x').1) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasDerivAt_id' τ).sub_const (κ x').1).hasFDerivAt
    refine (hd.comp τ hs).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    change (r * 1) • V τ (Φ (κ x') (τ - (κ x').1)) = r • V τ (Φ (κ x') (τ - (κ x').1))
    rw [mul_one]
  · rw [continuousOn_iff_continuous_domRestrict]
    set S : Set (R.flow.SpaceTime × ℝ) := {p | p.1 ∈ U ∧ |p.2 - (p.1.time : ℝ)| < ε} with hS
    have hIvS : ∀ q : S, (q : R.flow.SpaceTime × ℝ).2 - (κ (q : R.flow.SpaceTime × ℝ).1).1 ∈
        Ioo (-ε) ε ∧ (q : R.flow.SpaceTime × ℝ).2 ∈ interior c.times ∩ Iio 0 := fun q => by
      have h := abs_lt.1 q.2.2
      exact hIv _ q.2.1 _ ⟨by linarith [h.1], by linarith [h.2]⟩
    have hκU : ContinuousOn κ U :=
      (hswc.comp_continuousOn H.continuousOn_symm).mono fun x' hx' => hx'.1
    have hk : Continuous fun q : S => κ (q : R.flow.SpaceTime × ℝ).1 :=
      hκU.comp_continuous (continuous_fst.comp continuous_subtype_val) fun q => q.2.1
    have hsnd : Continuous fun q : S => (q : R.flow.SpaceTime × ℝ).2 :=
      continuous_snd.comp continuous_subtype_val
    have hc1 : Continuous fun q : S => (κ (q : R.flow.SpaceTime × ℝ).1,
        (q : R.flow.SpaceTime × ℝ).2 - (κ (q : R.flow.SpaceTime × ℝ).1).1) :=
      hk.prodMk (hsnd.sub (continuous_fst.comp hk))
    have hc2 : Continuous fun q : S => Φ (κ (q : R.flow.SpaceTime × ℝ).1)
        ((q : R.flow.SpaceTime × ℝ).2 - (κ (q : R.flow.SpaceTime × ℝ).1).1) :=
      hΦs.continuousOn.comp_continuous hc1 fun q => ⟨hκW _ q.2.1, (hIvS q).1⟩
    have hc3 : Continuous fun q : S => c.toSpaceTime (Φ (κ (q : R.flow.SpaceTime × ℝ).1)
        ((q : R.flow.SpaceTime × ℝ).2 - (κ (q : R.flow.SpaceTime × ℝ).1).1),
          ⟨(q : R.flow.SpaceTime × ℝ).2, interior_subset (hIvS q).2.1⟩) :=
      c.isOpenEmbedding_toSpaceTime.continuous.comp
        (hc2.prodMk (hsnd.subtype_mk fun q => interior_subset (hIvS q).2.1))
    exact hc3.congr fun q => (hΨ _ _ _).symm

/-- **Continuity of the backward flow map at the end time.** If `y ∈ 𝒳_s` flows (along `β₀` on
an open `J' ⊇ [s, s']` of negative times) to time `s'`, then a slice neighbourhood of `y` flows to
`s'`, with endpoint continuous at `y`. This is the continuity method of `thm1569_isOpen_survivors`,
returning the whole property `P s'` rather than only the neighbourhood. -/
theorem thm1569_flowMap_continuousAt (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {s s' : ℝ} (hs : s ∈ R.times) {y : R.flow.Slice ⟨s, hs⟩} {J' : Set ℝ}
    {β₀ : ℝ → R.flow.SpaceTime} (hJ'o : IsOpen J') (hJ' : uIcc s s' ⊆ J') (hJ'0 : J' ⊆ Iio 0)
    (hβ₀s : β₀ s = ⟨⟨s, hs⟩, y⟩)
    (hfl₀ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β₀ J') :
    ∃ N ∈ 𝓝 y, ∃ G : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime,
      ContinuousAt G y ∧ G y = β₀ s' ∧ ∀ y' ∈ N, ∃ l h : ℝ, ∃ β : ℝ → R.flow.SpaceTime,
        uIcc s s' ⊆ Ioo l h ∧ Ioo l h ⊆ Iio 0 ∧ β s = ⟨⟨s, hs⟩, y'⟩ ∧
        Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β (Ioo l h) ∧ β s' = G y' := by
  classical
  set f := thm1569Potential R.flow n x₀ with hf
  let ι : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime := fun y' => ⟨⟨s, hs⟩, y'⟩
  have hι : Continuous ι := continuous_sliceInclusion _ _
    (isLeftAccumulationTime_of_leftOpen (thm1569_ordConnected_times hT)
      (thm1569_exists_lt_times hT) hs)
  let P : ℝ → Prop := fun t => ∃ N ∈ 𝓝 y, ∃ G : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime,
    ContinuousAt G y ∧ G y = β₀ t ∧ ∀ y' ∈ N, ∃ l h : ℝ, ∃ β : ℝ → R.flow.SpaceTime,
      uIcc s t ⊆ Ioo l h ∧ Ioo l h ⊆ Iio 0 ∧ β s = ι y' ∧
      Thm1569IsFlowLine R.flow f β (Ioo l h) ∧ β t = G y'
  have hreg : ∀ t ∈ uIcc s s', β₀ t ∈ R.flow.regularPart ∧ ((β₀ t).time : ℝ) = t ∧ t < 0 :=
    fun t ht => ⟨(hfl₀ t (hJ' ht)).2.1, (hfl₀ t (hJ' ht)).1, hJ'0 (hJ' ht)⟩
  -- the base case
  have hbase : P s := by
    obtain ⟨hr, ht, h0⟩ := hreg s left_mem_uIcc
    obtain ⟨U, hUo, hxU, ε, hε, Ψ, hΨ, -⟩ :=
      thm1569_localFlowBox hT hx₀ hcompat hr (by rw [ht]; exact h0)
    have hιy : ι y = β₀ s := hβ₀s.symm
    refine ⟨ι ⁻¹' U, hι.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hιy ▸ hxU)), ι,
      hι.continuousAt, hιy, fun y' hy' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΨ (ι y') hy'
    refine ⟨s - ε, s + ε, Ψ (ι y'), ?_, h2, h1, h3, h1⟩
    rw [uIcc_self, singleton_subset_iff]
    exact ⟨by linarith, by linarith⟩
  -- local constancy
  have hstep : ∀ t ∈ uIcc s s', ∃ δ > (0 : ℝ), ∀ t₁ ∈ uIcc s s', ∀ t₂ ∈ uIcc s s',
      |t₁ - t| < δ → |t₂ - t| < δ → P t₁ → P t₂ := by
    intro t ht
    obtain ⟨hr, htt, ht0⟩ := hreg t ht
    obtain ⟨U, hUo, hxU, ε, hε, Ψ, hΨ, hΨc⟩ :=
      thm1569_localFlowBox hT hx₀ hcompat hr (by rw [htt]; exact ht0)
    have hc₀ := thm1569IsFlowLine_continuousAt hT hfl₀ (hJ' ht) ht0
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 (hc₀.preimage_mem_nhds (hUo.mem_nhds hxU))
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (by positivity), ?_⟩
    intro t₁ ht₁ t₂ ht₂ h1 h2 hP
    obtain ⟨N, hN, G, hGc, hGy, hW⟩ := hP
    have hd1 : |t₁ - t| < δ₁ := h1.trans_le (min_le_left _ _)
    have hd2 : |t₂ - t₁| < ε := by
      have e1 := abs_lt.1 (h1.trans_le (min_le_right _ _))
      have e2 := abs_lt.1 (h2.trans_le (min_le_right _ _))
      rw [abs_lt]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    have ht₁U : β₀ t₁ ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hd1)
    have hGt : ∀ y' ∈ N, ((G y').time : ℝ) = t₁ := by
      intro y' hy'
      obtain ⟨l, h, β, hsub, -, -, hβfl, hβt⟩ := hW y' hy'
      rw [← hβt]
      exact (hβfl t₁ (hsub right_mem_uIcc)).1
    set S := U ∩ {x' : R.flow.SpaceTime | |t₂ - (x'.time : ℝ)| < ε} with hS
    have hN₁ : N ∩ G ⁻¹' U ∈ 𝓝 y :=
      inter_mem hN (hGc.preimage_mem_nhds (hUo.mem_nhds (hGy ▸ ht₁U)))
    have hGS : ∀ y' ∈ N ∩ G ⁻¹' U, G y' ∈ S := fun y' hy' =>
      ⟨hy'.2, by change |t₂ - ((G y').time : ℝ)| < ε; rw [hGt y' hy'.1]; exact hd2⟩
    let G₂ : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime := fun y' => Ψ (G y') t₂
    have hB : ∀ x' ∈ U, ((x'.time : ℝ)) = t₁ →
        Ψ x' t₁ = x' ∧ Ioo (t₁ - ε) (t₁ + ε) ⊆ Iio 0 ∧
          Thm1569IsFlowLine R.flow f (Ψ x') (Ioo (t₁ - ε) (t₁ + ε)) := by
      intro x' hx' e
      obtain ⟨k1, k2, k3⟩ := hΨ x' hx'
      rw [e] at k1 k2 k3
      exact ⟨k1, k2, k3⟩
    have ht₂B : t₂ ∈ Ioo (t₁ - ε) (t₁ + ε) := by
      have e := abs_lt.1 hd2; constructor <;> linarith [e.1, e.2]
    have huB : uIcc t₁ t₂ ⊆ Ioo (t₁ - ε) (t₁ + ε) :=
      (ordConnected_Ioo).uIcc_subset ⟨by linarith, by linarith⟩ ht₂B
    refine ⟨N ∩ G ⁻¹' U, hN₁, G₂, ?_, ?_, ?_⟩
    · have hT' : Tendsto G (𝓝 y) (𝓝[S] (G y)) :=
        tendsto_nhdsWithin_iff.2 ⟨hGc, Filter.mem_of_superset hN₁ hGS⟩
      exact (hΨc t₂ (G y) (hGS y (mem_of_mem_nhds hN₁))).tendsto.comp hT'
    · obtain ⟨k1, k2, k3⟩ := hB (β₀ t₁) ht₁U (hreg t₁ ht₁).2.1
      have heq := thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter hJ'o)
        (fun σ hσ => k2 hσ.1) (k3.mono inter_subset_left) (hfl₀.mono inter_subset_right)
        isPreconnected_uIcc (subset_inter huB ((uIcc_subset_uIcc ht₁ ht₂).trans hJ'))
        left_mem_uIcc k1
      change Ψ (G y) t₂ = β₀ t₂
      rw [hGy]
      exact heq right_mem_uIcc
    · intro y' hy'
      obtain ⟨l, h, β, hsub, hneg, hβs, hβfl, hβt⟩ := hW y' hy'.1
      obtain ⟨k1, k2, k3⟩ := hB (G y') hy'.2 (hGt y' hy'.1)
      set B := Ioo (t₁ - ε) (t₁ + ε) with hBdef
      have ht₁J : t₁ ∈ Ioo l h := hsub right_mem_uIcc
      have hEq : EqOn β (Ψ (G y')) (Ioo l h ∩ B) := by
        have hc : IsPreconnected (Ioo l h ∩ B) := by
          rw [hBdef, Ioo_inter_Ioo]; exact isPreconnected_Ioo
        exact thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter isOpen_Ioo)
          (fun σ hσ => hneg hσ.1) (hβfl.mono inter_subset_left) (k3.mono inter_subset_right)
          hc subset_rfl (σ₀ := t₁) ⟨ht₁J, by constructor <;> linarith⟩ (hβt.trans k1.symm)
      have hun : Ioo l h ∪ B = Ioo (min l (t₁ - ε)) (max h (t₁ + ε)) :=
        Ioo_union_Ioo' (by linarith [ht₁J.2]) (by linarith [ht₁J.1])
      let γ : ℝ → R.flow.SpaceTime := fun σ => if σ ∈ B then Ψ (G y') σ else β σ
      have hγJ : ∀ σ ∈ Ioo l h, γ σ = β σ := fun σ hσ => by
        by_cases hσB : σ ∈ B
        · simp only [γ, hσB, ↓reduceIte]; exact (hEq ⟨hσ, hσB⟩).symm
        · simp only [γ, hσB, ↓reduceIte]
      refine ⟨min l (t₁ - ε), max h (t₁ + ε), γ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hun]
        exact uIcc_subset_uIcc_union_uIcc.trans (union_subset_union hsub huB)
      · rw [← hun]; exact union_subset hneg k2
      · rw [hγJ s (hsub left_mem_uIcc)]; exact hβs
      · rw [← hun]
        intro σ hσ
        by_cases hσB : σ ∈ B
        · refine thm1569IsFlowLine_congr (k3.mono (singleton_subset_iff.2 hσB))
            (fun σ' hσ' => ?_) σ rfl
          rw [mem_singleton_iff] at hσ'
          subst hσ'
          filter_upwards [isOpen_Ioo.mem_nhds hσB] with τ hτ
          simp only [γ, hBdef, hτ, ↓reduceIte]
        · have hσJ : σ ∈ Ioo l h := hσ.resolve_right hσB
          refine thm1569IsFlowLine_congr (hβfl.mono (singleton_subset_iff.2 hσJ))
            (fun σ' hσ' => ?_) σ rfl
          rw [mem_singleton_iff] at hσ'
          subst hσ'
          filter_upwards [isOpen_Ioo.mem_nhds hσJ] with τ hτ using hγJ τ hτ
      · change γ t₂ = Ψ (G y') t₂
        simp only [γ, ht₂B, ↓reduceIte]
  -- connectedness of `[s, s']`
  have hall : P s' := by
    refine isPreconnected_uIcc.induction₂' (fun a b => P a → P b) ?_
      (fun _ _ _ _ _ _ h1 h2 hp => h2 (h1 hp)) left_mem_uIcc right_mem_uIcc hbase
    intro t ht
    obtain ⟨δ, hδ, hst⟩ := hstep t ht
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with t' ht' hb
    have hb' : |t' - t| < δ := by rw [Metric.mem_ball, Real.dist_eq] at hb; exact hb
    have h0 : |t - t| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact ⟨hst t ht t' ht' h0 hb', hst t' ht' t ht hb' h0⟩
  exact hall

end Flow

/-- **JF: the backward flow map of `∂_𝔱 - ∇f` is jointly continuous
(`Thm1569FlowMapJointContinuityStatement`).** The flow from a slice neighbourhood of `y₀` to
`s₀` (`thm1569_flowMap_continuousAt`) followed by the jointly continuous flow box at `β₀ s₀`
(`thm1569_localFlowBox_joint`); the two flow lines are glued by uniqueness
(`thm1569_flowLine_eqOn`). -/
theorem thm1569FlowMapJointContinuity : Thm1569FlowMapJointContinuityStatement.{u} := by
  classical
  intro R hT n x₀ hx₀ hcompat s hs y₀ s₀ J' β₀ hJ'o hJ' hJ'0 hβ₀s hfl₀
  set f := thm1569Potential R.flow n x₀ with hf
  obtain ⟨N₁, hN₁, G₁, hG₁c, hG₁y, hW⟩ :=
    thm1569_flowMap_continuousAt hT hx₀ hcompat hs hJ'o hJ' hJ'0 hβ₀s hfl₀
  have hs₀J : s₀ ∈ J' := hJ' right_mem_uIcc
  have hs₀0 : s₀ < 0 := hJ'0 hs₀J
  have ht₀ : ((β₀ s₀).time : ℝ) = s₀ := (hfl₀ s₀ hs₀J).1
  obtain ⟨U, hUo, hxU, ε, hε, Ψ, hΨ, hΨc⟩ :=
    thm1569_localFlowBox_joint (n := n) hT hx₀ hcompat (hfl₀ s₀ hs₀J).2.1
      (by rw [ht₀]; exact hs₀0)
  have hGt : ∀ y' ∈ N₁, ((G₁ y').time : ℝ) = s₀ := by
    intro y' hy'
    obtain ⟨l, h, β, hsub, -, -, hβfl, hβt⟩ := hW y' hy'
    rw [← hβt]
    exact (hβfl s₀ (hsub right_mem_uIcc)).1
  have hN₂ : N₁ ∩ G₁ ⁻¹' U ∈ 𝓝 y₀ :=
    inter_mem hN₁ (hG₁c.preimage_mem_nhds (hUo.mem_nhds (hG₁y ▸ hxU)))
  set B := Ioo (s₀ - ε) (s₀ + ε) with hBdef
  have hN : (N₁ ∩ G₁ ⁻¹' U) ×ˢ B ∈ 𝓝 (y₀, s₀) :=
    prod_mem_nhds hN₂ (Ioo_mem_nhds (by linarith) (by linarith))
  set S : Set (R.flow.SpaceTime × ℝ) := {p | p.1 ∈ U ∧ |p.2 - (p.1.time : ℝ)| < ε} with hS
  have hmapS : ∀ p ∈ (N₁ ∩ G₁ ⁻¹' U) ×ˢ B, (G₁ p.1, p.2) ∈ S := by
    intro p hp
    refine ⟨hp.1.2, ?_⟩
    change |p.2 - ((G₁ p.1).time : ℝ)| < ε
    rw [hGt p.1 hp.1.1, abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2]
  have hB : ∀ x' ∈ U, ((x'.time : ℝ)) = s₀ →
      Ψ x' s₀ = x' ∧ B ⊆ Iio 0 ∧ Thm1569IsFlowLine R.flow f (Ψ x') B := by
    intro x' hx' e
    obtain ⟨k1, k2, k3⟩ := hΨ x' hx'
    rw [e] at k1 k2 k3
    exact ⟨k1, k2, k3⟩
  refine ⟨(N₁ ∩ G₁ ⁻¹' U) ×ˢ B, hN, fun p => Ψ (G₁ p.1) p.2, ?_, ?_, ?_⟩
  · have hin : ContinuousAt (fun p : R.flow.Slice ⟨s, hs⟩ × ℝ => (G₁ p.1, p.2)) (y₀, s₀) :=
      (ContinuousAt.comp (x := (y₀, s₀)) hG₁c continuousAt_fst).prodMk continuousAt_snd
    have hT' : Tendsto (fun p : R.flow.Slice ⟨s, hs⟩ × ℝ => (G₁ p.1, p.2)) (𝓝 (y₀, s₀))
        (𝓝[S] (G₁ y₀, s₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hin, Filter.mem_of_superset hN hmapS⟩
    exact (hΨc _ (hmapS _ (mem_of_mem_nhds hN))).tendsto.comp hT'
  · change Ψ (G₁ y₀) s₀ = β₀ s₀
    rw [hG₁y]
    exact (hB (β₀ s₀) hxU ht₀).1
  · rintro ⟨y', t⟩ hp
    obtain ⟨l, h, β, hsub, hneg, hβs, hβfl, hβt⟩ := hW y' hp.1.1
    obtain ⟨k1, k2, k3⟩ := hB (G₁ y') hp.1.2 (hGt y' hp.1.1)
    have htB : t ∈ B := hp.2
    have huB : uIcc s₀ t ⊆ B :=
      (ordConnected_Ioo).uIcc_subset ⟨by linarith, by linarith⟩ htB
    have hs₀l : s₀ ∈ Ioo l h := hsub right_mem_uIcc
    have hEq : EqOn β (Ψ (G₁ y')) (Ioo l h ∩ B) := by
      have hc : IsPreconnected (Ioo l h ∩ B) := by
        rw [hBdef, Ioo_inter_Ioo]; exact isPreconnected_Ioo
      exact thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter isOpen_Ioo)
        (fun σ hσ => hneg hσ.1) (hβfl.mono inter_subset_left) (k3.mono inter_subset_right)
        hc subset_rfl (σ₀ := s₀) ⟨hs₀l, by constructor <;> linarith⟩ (hβt.trans k1.symm)
    have hun : Ioo l h ∪ B = Ioo (min l (s₀ - ε)) (max h (s₀ + ε)) :=
      Ioo_union_Ioo' (by linarith [hs₀l.2]) (by linarith [hs₀l.1])
    let γ : ℝ → R.flow.SpaceTime := fun σ => if σ ∈ B then Ψ (G₁ y') σ else β σ
    have hγJ : ∀ σ ∈ Ioo l h, γ σ = β σ := fun σ hσ => by
      by_cases hσB : σ ∈ B
      · simp only [γ, hσB, ↓reduceIte]; exact (hEq ⟨hσ, hσB⟩).symm
      · simp only [γ, hσB, ↓reduceIte]
    refine ⟨Ioo (min l (s₀ - ε)) (max h (s₀ + ε)), γ, isOpen_Ioo, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hun]
      exact uIcc_subset_uIcc_union_uIcc.trans (union_subset_union hsub huB)
    · rw [← hun]; exact union_subset hneg k2
    · rw [hγJ s (hsub left_mem_uIcc)]; exact hβs
    · rw [← hun]
      intro σ hσ
      by_cases hσB : σ ∈ B
      · refine thm1569IsFlowLine_congr (k3.mono (singleton_subset_iff.2 hσB))
          (fun σ' hσ' => ?_) σ rfl
        rw [mem_singleton_iff] at hσ'
        subst hσ'
        filter_upwards [isOpen_Ioo.mem_nhds hσB] with τ hτ
        simp only [γ, hBdef, hτ, ↓reduceIte]
      · have hσJ : σ ∈ Ioo l h := hσ.resolve_right hσB
        refine thm1569IsFlowLine_congr (hβfl.mono (singleton_subset_iff.2 hσJ))
          (fun σ' hσ' => ?_) σ rfl
        rw [mem_singleton_iff] at hσ'
        subst hσ'
        filter_upwards [isOpen_Ioo.mem_nhds hσJ] with τ hτ using hγJ τ hτ
    · change γ t = Ψ (G₁ y') t
      simp only [γ, htB, ↓reduceIte]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **CT-M (`Thm1569CutoffGraphMeasurableStatement'`), proved:** the cutoff graph of the
`∂_𝔱 - ∇f` transport is measurable (`thm1569CutoffGraphMeasurable'_of_jointFlow` over JF). -/
theorem thm1569CutoffGraphMeasurable' {n Δ : ℕ} :
    Thm1569CutoffGraphMeasurableStatement'.{u} E n Δ :=
  thm1569CutoffGraphMeasurable'_of_jointFlow thm1569FlowMapJointContinuity

/-- **`hmass′` over the derivative bound, CT-2/3 and `hP`** (JF proved,
`thm1569FlowMapJointContinuity`; maximal flow lines proved, `thm1569MaximalFlowLine`). -/
theorem thm1569BackwardCutoffMass'_of_deriv {n Δ : ℕ}
    (hDer : Thm1569CutoffAlongFlowLineDerivStatement'.{u} E n Δ)
    (hSec : Thm1569CutoffSectionVolumeStatement'.{u} E n Δ)
    (hP : Thm1569PotentialSublevelPStarStatement.{u} E n) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_flowDeriv thm1569FlowMapJointContinuity hDer hSec hP

end RicciFlow.Bamler.Structure
