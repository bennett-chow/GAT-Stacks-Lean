/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ModelManifoldSplit
import RicciFlow.Bamler.Structure.Thm1569FlowC1LocalProof

/-! # (FM-s) the flow map between regular slices is smooth (Theorem 15.69), proved (J768)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5730,
"the flow of `τ∂_𝔱 - τ∇f` is a dilation on `ℛ`"). This file proves the frozen child
`Thm1569FlowMapSmoothStatement` (`Thm1569ModelManifoldSplit.lean`) as `thm1569FlowMapSmooth`,
with no open children.

## Proof

* (fs-1) `thm1569FlowSmoothLocal`: the one-chart local flow with chart changes is `C^∞` (the
  proof of `thm1569FlowC1Local`, which builds a `C^∞` map and only then weakens it to `C¹`; here
  the weakening is dropped). Relation: `Thm1569FlowSmoothBetween`, the `C^∞` twin of
  `Thm1569FlowC1Between`.
* (fs-2) `thm1569FlowSmoothTrans`: `C^∞` chart flow maps compose (twin of `thm1569FlowC1Trans`).
* (fs-3) `thm1569FlowSmoothBetween_of_flowLine`: the continuity method along the compact segment
  `uIcc t s` of a flow line (either order of `t, s`): a `C^∞` chart flow map joins any chart point
  at time `t` to any chart point at time `s` of the same flow line.
* (fs-4) `thm1569FlowMapSmooth`: in slice maps `ι₁ = c₁(·, t)`, `ι₂ = c₂(·, s)`, the map `Φ ∘ ι₁`
  agrees near `q₁` with `ι₂ ∘ Ψ` (uniqueness of flow lines, `thm1569_flowLine_eqOn`), and
  smoothness is read in slice maps (`SliceManifold.contMDiffAt_of_comp_toSliceManifold`). Chart
  compatibility comes from H-concentration, as in `thm1569ModelManifold_of_children`.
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

/-- **A `C^∞` chart flow map of `∂_𝔱 - ∇f` from `(c₁, a)` to `(c₂, b)` sending `q₁` to `q₂`**
(the `C^∞` twin of `Thm1569FlowC1Between`). On an open `O ∋ q₁` a map `Ψ : M'_{c₁} → M'_{c₂}`,
`C^∞` on `O`, with `Ψ q₁ = q₂`, such that for every `q ∈ O` a flow line `γ` of `∂_𝔱 - ∇f` on an
open interval `⊇ [a, b]` (either order) of negative times passes through `c₁(q, a)` and
`c₂(Ψ q, b)`. -/
def Thm1569FlowSmoothBetween (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ)
    (x₀ : R.flow.SpaceTime) (c₁ : R.flow.RegularChart) (a : ℝ) (ha : a ∈ c₁.openTimes)
    (c₂ : R.flow.RegularChart) (b : ℝ) (hb : b ∈ c₂.openTimes) (q₁ : c₁.Carrier)
    (q₂ : c₂.Carrier) : Prop :=
  ∃ (O : Set c₁.Carrier) (Ψ : c₁.Carrier → c₂.Carrier), IsOpen O ∧ q₁ ∈ O ∧ Ψ q₁ = q₂ ∧
    ContMDiffOn (𝓡 c₁.dim) (𝓡 c₂.dim) ∞ Ψ O ∧
    ∀ q ∈ O, ∃ (l h : ℝ) (γ : ℝ → R.flow.SpaceTime), uIcc a b ⊆ Ioo l h ∧ Ioo l h ⊆ Iio 0 ∧
      γ a = c₁.toSpaceTime (q, ⟨a, ha.1⟩) ∧ γ b = c₂.toSpaceTime (Ψ q, ⟨b, hb.1⟩) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (Ioo l h)

/-- **(fs-1) the one-chart `C^∞` local flow with chart changes.** As `thm1569FlowC1Local`, with
`C^∞` in place of `C¹`: one chart `c` at `β σ` with its jointly smooth local flow `Φ`
(`exists_smooth_timeDependent_localFlow_fd`); `Ψ = χ₂ ∘ Φ((a, ·), b - a) ∘ χ₁` with the chart
transitions `χ₁, χ₂`. -/
theorem thm1569FlowSmoothLocal :
    ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
      ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
      (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
      ∀ (J : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J → J ⊆ Iio 0 →
        Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J → ∀ σ ∈ J, ∃ δ > (0 : ℝ),
          ∀ a b : ℝ, |a - σ| < δ → |b - σ| < δ →
            ∀ (c₁ : R.flow.RegularChart) (ha : a ∈ c₁.openTimes) (q₁ : c₁.Carrier)
              (c₂ : R.flow.RegularChart) (hb : b ∈ c₂.openTimes) (q₂ : c₂.Carrier),
              c₁.toSpaceTime (q₁, ⟨a, ha.1⟩) = β a → c₂.toSpaceTime (q₂, ⟨b, hb.1⟩) = β b →
              Thm1569FlowSmoothBetween R n x₀ c₁ a ha c₂ b hb q₁ q₂ := by
  classical
  intro R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl σ hσJ
  have hσ0 : σ < 0 := hJ0 hσJ
  obtain ⟨hβt, hβr, -⟩ := hfl σ hσJ
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hβr
  have hxσ : (t : ℝ) = σ := by rw [← hβt, ← hp]; rfl
  have hcn : c.times ∈ 𝓝 σ := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← hβt]
    exact hcN
  have hint : σ ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
  obtain ⟨a₀, b₀, ha₀, hb₀, hab, hsm, hF⟩ := thm1569_chartWindow hT n hx₀ c hint hσ0
  set V : ℝ → (q : c.Carrier) → TangentSpace (𝓡 c.dim) q := fun τ q =>
    -gradientFun (c.metric τ) (c.chartValue (thm1569Potential R.flow n x₀) τ) q with hV
  have hVs := thm1569_negGradient_contMDiffOn hsm hF
  obtain ⟨W, hWo, hzW, ε, hε, Φ, hΦ0, hΦ, hΦs⟩ :=
    exists_smooth_timeDependent_localFlow_fd (V := V) (isOpen_Ioo.prod isOpen_univ) hVs
      (z₀ := ((t : ℝ), p)) ⟨⟨by rw [hxσ]; exact ha₀, by rw [hxσ]; exact hb₀⟩, mem_univ _⟩
  have : Nonempty (c.Carrier × c.times) := ⟨(p, t)⟩
  set H := c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime with hH
  set sw : c.Carrier × c.times → ℝ × c.Carrier := fun w => ((w.2 : ℝ), w.1) with hsw
  have hswc : Continuous sw := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  set U := H.target ∩ H.symm ⁻¹' (sw ⁻¹' W) with hU
  have hUo : IsOpen U := H.isOpen_inter_preimage_symm (hWo.preimage hswc)
  have htgt : ∀ x' ∈ U, x' ∈ range c.toSpaceTime := fun x' hx' => by
    have h := hx'.1
    rwa [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  have hinv : ∀ x' ∈ U, c.toSpaceTime (H.symm x') = x' := fun x' hx' =>
    c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c.toSpaceTime (htgt x' hx')
  have hxU : β σ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨_, hp⟩
    · change sw (H.symm (β σ)) ∈ W
      rw [← hp, hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hzW
  have hβc := thm1569IsFlowLine_continuousAt hT hfl hσJ hσ0
  have hev : ∀ᶠ τ in 𝓝 σ, β τ ∈ U ∧ τ ∈ J ∧ τ ∈ Ioo a₀ b₀ := by
    filter_upwards [hβc.preimage_mem_nhds (hUo.mem_nhds hxU), hJo.mem_nhds hσJ,
      isOpen_Ioo.mem_nhds ⟨ha₀, hb₀⟩] with τ h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  intro a b ha hb c₁ ha₁ q₁ c₂ hb₂ q₂ hq₁ hq₂
  have ha' := abs_lt.1 ha
  have hb' := abs_lt.1 hb
  have hm1 := min_le_left δ₁ (ε / 2)
  have hm2 := min_le_right δ₁ (ε / 2)
  have hin : ∀ τ ∈ uIcc a b, β τ ∈ U ∧ τ ∈ J ∧ τ ∈ Ioo a₀ b₀ := by
    intro τ hτ
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
    · rw [uIcc_of_ge h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
  obtain ⟨haU, haJ, haw⟩ := hin a left_mem_uIcc
  obtain ⟨-, hbJ, hbw⟩ := hin b right_mem_uIcc
  have ha0 : a < 0 := (hab haw).2
  have hb0 : b < 0 := (hab hbw).2
  have hac : a ∈ c.openTimes := thm1569_mem_openTimes (hab haw).1
  have hbc : b ∈ c.openTimes := thm1569_mem_openTimes (hab hbw).1
  have hbaε : b - a ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  -- the chart point of `β a`
  set w := H.symm (β a) with hw
  have hwa : c.toSpaceTime w = β a := hinv _ haU
  have hwt : (w.2 : ℝ) = a := by
    rw [← (hfl a haJ).1, ← hwa]; rfl
  have hw2 : w.2 = ⟨a, hac.1⟩ := Subtype.ext hwt
  have hpa : c.toSpaceTime (w.1, ⟨a, hac.1⟩) = β a := by rw [← hw2]; exact hwa
  have hzaW : (a, w.1) ∈ W := by
    have h : ((w.2 : ℝ), w.1) ∈ W := haU.2
    rwa [hwt] at h
  -- the times reached by the chart flow from time `a`
  have hIv : ∀ y : c.Carrier, (a, y) ∈ W → ∀ τ ∈ Ioo (a - ε) (a + ε),
      τ - a ∈ Ioo (-ε) ε ∧ τ ∈ interior c.times ∩ Iio 0 := by
    intro y hy τ hτ
    have h1 : τ - a ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨h1, hab ?_⟩
    have h2 : a + (τ - a) ∈ Ioo a₀ b₀ := ((hΦ (a, y) hy _ h1).1).1
    rwa [add_sub_cancel] at h2
  let γf : c.Carrier → ℝ → R.flow.SpaceTime := fun y τ =>
    if h : τ ∈ c.times then c.toSpaceTime (Φ (a, y) (τ - a), ⟨τ, h⟩) else β τ
  have hγf : ∀ y τ (h : τ ∈ c.times), γf y τ = c.toSpaceTime (Φ (a, y) (τ - a), ⟨τ, h⟩) :=
    fun y τ h => dite_eq_left h
  have hline : ∀ y : c.Carrier, (a, y) ∈ W →
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) (γf y) (Ioo (a - ε) (a + ε)) := by
    intro y hy
    refine thm1569_isFlowLine_of_chart hT hx₀ hcompat c isOpen_Ioo
      (fun τ hτ => (hIv y hy τ hτ).2) (β := fun τ => Φ (a, y) (τ - a)) ?_
      (fun τ _ h => hγf y τ h)
    intro τ hτ
    obtain ⟨h1, -⟩ := hIv y hy τ hτ
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) (Φ (a, y)) (τ - a)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (a + (τ - a)) (Φ (a, y) (τ - a)))) :=
      (hΦ (a, y) hy _ h1).2
    rw [add_sub_cancel] at hd
    have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - a) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasDerivAt_id' τ).sub_const a).hasFDerivAt
    refine (hd.comp τ hs).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    change (r * 1) • V τ (Φ (a, y) (τ - a)) = r • V τ (Φ (a, y) (τ - a))
    rw [mul_one]
  -- the chart flow line through `β a` follows `β` up to time `b`
  have hsubK : uIcc a b ⊆ Ioo (a - ε) (a + ε) ∩ J := by
    intro τ hτ
    refine ⟨?_, (hin τ hτ).2.1⟩
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
    · rw [uIcc_of_ge h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
  have hγa : γf w.1 a = β a := by
    rw [hγf w.1 a hac.1, sub_self, hΦ0 _ hzaW]; exact hpa
  have hEq : EqOn (γf w.1) β (uIcc a b) :=
    thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter hJo) (fun τ hτ => hJ0 hτ.2)
      ((hline w.1 hzaW).mono inter_subset_left) (hfl.mono inter_subset_right)
      isPreconnected_uIcc hsubK (σ₀ := a) left_mem_uIcc hγa
  set pb := Φ (a, w.1) (b - a) with hpb
  have hpbβ : c.toSpaceTime (pb, ⟨b, hbc.1⟩) = β b := by
    rw [← hEq right_mem_uIcc, hγf w.1 b hbc.1]
  -- the chart transitions at times `a` and `b`
  obtain ⟨χ₁, U₁, J₁, hU₁, hq₁U, hχ₁q, hJ₁, -, -, hdiff₁, -, htr₁⟩ :=
    hcompat c₁ c (q₁, ⟨a, ha₁⟩) (w.1, ⟨a, hac⟩) (Subtype.ext (hq₁.trans hpa.symm))
  obtain ⟨χ₂, U₂, J₂, hU₂, hpbU, hχ₂p, hJ₂, -, -, hdiff₂, -, htr₂⟩ :=
    hcompat c c₂ (pb, ⟨b, hbc⟩) (q₂, ⟨b, hb₂⟩) (Subtype.ext (hpbβ.trans hq₂.symm))
  have haJ₁ : a ∈ J₁ := by
    have h : J₁ ∈ 𝓝 a := by
      rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT ha0)]; exact hJ₁
    exact mem_of_mem_nhds h
  have hbJ₂ : b ∈ J₂ := by
    have h : J₂ ∈ 𝓝 b := by
      rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hb0)]; exact hJ₂
    exact mem_of_mem_nhds h
  -- the transitions, retyped on the chart manifolds
  let χ₁' : c₁.Carrier → c.Carrier := χ₁
  let χ₂' : c.Carrier → c₂.Carrier := χ₂
  let U₁' : Set c₁.Carrier := U₁
  let U₂' : Set c.Carrier := U₂
  have hU₁' : IsOpen U₁' := hU₁
  have hU₂' : IsOpen U₂' := hU₂
  have hχ₁q' : χ₁' q₁ = w.1 := hχ₁q
  have hχ₂p' : χ₂' pb = q₂ := hχ₂p
  -- the map `Ψ = χ₂ ∘ Φ((a, ·), b - a) ∘ χ₁` and its domain
  have hχ₁s : ContMDiffOn (𝓡 c₁.dim) (𝓡 c.dim) ∞ χ₁' U₁' := hdiff₁.contMDiffOn
  have hχ₂s : ContMDiffOn (𝓡 c.dim) (𝓡 c₂.dim) ∞ χ₂' U₂' := hdiff₂.contMDiffOn
  set O₁ : Set c₁.Carrier := U₁' ∩ (fun q => (a, χ₁' q)) ⁻¹' W with hO₁
  have hO₁o : IsOpen O₁ :=
    (continuousOn_const.prodMk hχ₁s.continuousOn).isOpen_inter_preimage hU₁' hWo
  let g : c₁.Carrier → c.Carrier := fun q => Φ (a, χ₁' q) (b - a)
  have hgs : ContMDiffOn (𝓡 c₁.dim) (𝓡 c.dim) ∞ g O₁ := by
    have hh : ContMDiffOn (𝓡 c₁.dim) ((𝓘(ℝ, ℝ).prod (𝓡 c.dim)).prod 𝓘(ℝ, ℝ)) ∞
        (fun q => ((a, χ₁' q), b - a)) O₁ :=
      (contMDiffOn_const.prodMk (hχ₁s.mono inter_subset_left)).prodMk contMDiffOn_const
    exact hΦs.comp hh fun q (hq : q ∈ O₁) => ⟨hq.2, hbaε⟩
  set O : Set c₁.Carrier := O₁ ∩ g ⁻¹' U₂' with hO
  have hOo : IsOpen O := hgs.continuousOn.isOpen_inter_preimage hO₁o hU₂'
  have hq₁O : q₁ ∈ O := by
    refine ⟨⟨hq₁U, ?_⟩, ?_⟩
    · change (a, χ₁' q₁) ∈ W; rw [hχ₁q']; exact hzaW
    · change Φ (a, χ₁' q₁) (b - a) ∈ U₂'; rw [hχ₁q']; exact hpbU
  refine ⟨O, χ₂' ∘ g, hOo, hq₁O, ?_, ?_, fun q hq => ?_⟩
  · change χ₂' (Φ (a, χ₁' q₁) (b - a)) = q₂
    rw [hχ₁q']; exact hχ₂p'
  · exact hχ₂s.comp (hgs.mono inter_subset_left) fun q (hq : q ∈ O) => hq.2
  · have hqW : (a, χ₁' q) ∈ W := hq.1.2
    refine ⟨a - ε, a + ε, γf (χ₁' q), fun τ hτ => (hsubK hτ).1,
      fun τ hτ => (hIv _ hqW τ hτ).2.2, ?_, ?_, hline _ hqW⟩
    · rw [hγf _ a hac.1, sub_self, hΦ0 _ hqW]
      exact (congrArg Subtype.val (htr₁ q hq.1.1 a ha₁ hac haJ₁)).symm
    · rw [hγf _ b hbc.1]
      exact congrArg Subtype.val (htr₂ (g q) hq.2 b hbc hb₂ hbJ₂)

/-- **(fs-2) `C^∞` chart flow maps compose** (twin of `thm1569FlowC1Trans`). `Ψ₂ ∘ Ψ₁` on
`O₁ ∩ Ψ₁⁻¹(O₂)`; the flow lines meet at time `b`, agree on the intersection of their intervals
(`thm1569_flowLine_eqOn`), and their concatenation is a flow line on the union interval. -/
theorem thm1569FlowSmoothTrans :
    ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
      ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
      ∀ (c₁ : R.flow.RegularChart) (a : ℝ) (ha : a ∈ c₁.openTimes) (c₂ : R.flow.RegularChart)
        (b : ℝ) (hb : b ∈ c₂.openTimes) (c₃ : R.flow.RegularChart) (d : ℝ)
        (hd : d ∈ c₃.openTimes) (q₁ : c₁.Carrier) (q₂ : c₂.Carrier) (q₃ : c₃.Carrier),
        Thm1569FlowSmoothBetween R n x₀ c₁ a ha c₂ b hb q₁ q₂ →
        Thm1569FlowSmoothBetween R n x₀ c₂ b hb c₃ d hd q₂ q₃ →
        Thm1569FlowSmoothBetween R n x₀ c₁ a ha c₃ d hd q₁ q₃ := by
  intro R hT n x₀ hx₀ c₁ a ha c₂ b hb c₃ d hd q₁ q₂ q₃ h₁ h₂
  obtain ⟨O₁, Ψ₁, hO₁, hq₁, hΨ₁, hs₁, hf₁⟩ := h₁
  obtain ⟨O₂, Ψ₂, hO₂, hq₂, hΨ₂, hs₂, hf₂⟩ := h₂
  refine ⟨O₁ ∩ Ψ₁ ⁻¹' O₂, Ψ₂ ∘ Ψ₁, hs₁.continuousOn.isOpen_inter_preimage hO₁ hO₂,
    ⟨hq₁, by rw [mem_preimage, hΨ₁]; exact hq₂⟩, by rw [Function.comp_apply, hΨ₁, hΨ₂],
    hs₂.comp (hs₁.mono inter_subset_left) (fun q hq => hq.2), fun q hq => ?_⟩
  obtain ⟨l₁, k₁, γ₁, hsub₁, hneg₁, hγ₁a, hγ₁b, hfl₁⟩ := hf₁ q hq.1
  obtain ⟨l₂, k₂, γ₂, hsub₂, hneg₂, hγ₂b, hγ₂d, hfl₂⟩ := hf₂ (Ψ₁ q) hq.2
  set A := Ioo l₁ k₁ with hA
  set B := Ioo l₂ k₂ with hB
  have hbA : b ∈ A := hsub₁ right_mem_uIcc
  have hbB : b ∈ B := hsub₂ left_mem_uIcc
  have hEq : EqOn γ₁ γ₂ (A ∩ B) := by
    have hc : IsPreconnected (A ∩ B) := by
      rw [hA, hB, Ioo_inter_Ioo]; exact isPreconnected_Ioo
    exact thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter isOpen_Ioo)
      (fun σ hσ => hneg₁ hσ.1) (hfl₁.mono inter_subset_left) (hfl₂.mono inter_subset_right)
      hc subset_rfl (σ₀ := b) ⟨hbA, hbB⟩ (hγ₁b.trans hγ₂b.symm)
  have hun : A ∪ B = Ioo (min l₁ l₂) (max k₁ k₂) :=
    Ioo_union_Ioo' (by linarith [hbA.2, hbB.1]) (by linarith [hbA.1, hbB.2])
  let γ : ℝ → R.flow.SpaceTime := fun σ => if σ ∈ A then γ₁ σ else γ₂ σ
  have hγA : ∀ σ ∈ A, γ σ = γ₁ σ := fun σ hσ => by simp only [γ, hσ, ↓reduceIte]
  have hγB : ∀ σ ∈ B, γ σ = γ₂ σ := fun σ hσ => by
    by_cases hσA : σ ∈ A
    · rw [hγA σ hσA]; exact hEq ⟨hσA, hσ⟩
    · simp only [γ, hσA, ↓reduceIte]
  refine ⟨min l₁ l₂, max k₁ k₂, γ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hun]
    exact uIcc_subset_uIcc_union_uIcc.trans (union_subset_union hsub₁ hsub₂)
  · rw [← hun]; exact union_subset hneg₁ hneg₂
  · rw [hγA a (hsub₁ left_mem_uIcc)]; exact hγ₁a
  · rw [hγB d (hsub₂ right_mem_uIcc)]; exact hγ₂d
  · rw [← hun]
    intro σ hσ
    by_cases hσA : σ ∈ A
    · refine thm1569IsFlowLine_congr (hfl₁.mono (singleton_subset_iff.2 hσA))
        (fun σ' hσ' => ?_) σ rfl
      rw [mem_singleton_iff] at hσ'
      subst hσ'
      filter_upwards [isOpen_Ioo.mem_nhds hσA] with τ hτ using hγA τ hτ
    · have hσB : σ ∈ B := hσ.resolve_left hσA
      refine thm1569IsFlowLine_congr (hfl₂.mono (singleton_subset_iff.2 hσB))
        (fun σ' hσ' => ?_) σ rfl
      rw [mem_singleton_iff] at hσ'
      subst hσ'
      filter_upwards [isOpen_Ioo.mem_nhds hσB] with τ hτ using hγB τ hτ

/-- **(fs-3) chaining along a compact flow segment.** Let `β` be a flow line of `∂_𝔱 - ∇f` on an
open `J` of negative times with `uIcc t s ⊆ J`. Any chart point of `β t` (time `t` open in its
chart) is joined to any chart point of `β s` by a `C^∞` chart flow map: the continuity method on
the connected `uIcc t s` (`IsPreconnected.induction₂'`) with (fs-1) and (fs-2). -/
theorem thm1569FlowSmoothBetween_of_flowLine {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {J : Set ℝ} {β : ℝ → R.flow.SpaceTime} (hJo : IsOpen J) (hJ0 : J ⊆ Iio 0)
    (hfl : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J)
    {t s : ℝ} (hts : uIcc t s ⊆ J)
    (c₁ : R.flow.RegularChart) (ha : t ∈ c₁.openTimes) (q₁ : c₁.Carrier)
    (hq₁ : c₁.toSpaceTime (q₁, ⟨t, ha.1⟩) = β t)
    (c₂ : R.flow.RegularChart) (hb : s ∈ c₂.openTimes) (q₂ : c₂.Carrier)
    (hq₂ : c₂.toSpaceTime (q₂, ⟨s, hb.1⟩) = β s) :
    Thm1569FlowSmoothBetween R n x₀ c₁ t ha c₂ s hb q₁ q₂ := by
  let P : ℝ → Prop := fun σ => ∀ (c : R.flow.RegularChart) (hc : σ ∈ c.openTimes)
    (q : c.Carrier), c.toSpaceTime (q, ⟨σ, hc.1⟩) = β σ →
      Thm1569FlowSmoothBetween R n x₀ c₁ t ha c σ hc q₁ q
  -- every point of the flow line has a chart point at an open chart time
  have hchart : ∀ σ ∈ J, ∃ (c : R.flow.RegularChart) (hc : σ ∈ c.openTimes)
      (q : c.Carrier), c.toSpaceTime (q, ⟨σ, hc.1⟩) = β σ := by
    intro σ hσ
    obtain ⟨hst, hr, -⟩ := hfl σ hσ
    obtain ⟨c, hcN, ⟨q, τ⟩, hq⟩ := hr
    have hτ : (τ : ℝ) = σ := by rw [← hst, ← hq]; rfl
    have hc : σ ∈ c.openTimes := ⟨by rw [← hτ]; exact τ.2, by rw [← hst]; exact hcN⟩
    refine ⟨c, hc, q, ?_⟩
    have e : (⟨σ, hc.1⟩ : c.times) = τ := Subtype.ext hτ.symm
    rw [e]
    exact hq
  have hstep : ∀ σ ∈ uIcc t s, ∃ δ > (0 : ℝ), ∀ s₁ ∈ uIcc t s, ∀ s₂ ∈ uIcc t s,
      |s₁ - σ| < δ → |s₂ - σ| < δ → P s₁ → P s₂ := by
    intro σ hσ
    obtain ⟨δ, hδ, hloc⟩ :=
      thm1569FlowSmoothLocal R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl σ (hts hσ)
    refine ⟨δ, hδ, fun s₁ hs₁ s₂ _ h1 h2 hP c hc q hq => ?_⟩
    obtain ⟨c', hc', q', hq'⟩ := hchart s₁ (hts hs₁)
    exact thm1569FlowSmoothTrans R hT n x₀ hx₀ c₁ t ha c' s₁ hc' c s₂ hc q₁ q' q
      (hP c' hc' q' hq') (hloc s₁ s₂ h1 h2 c' hc' q' c hc q hq' hq)
  have hbase : P t := by
    intro c hc q hq
    obtain ⟨δ, hδ, hloc⟩ :=
      thm1569FlowSmoothLocal R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl t (hts left_mem_uIcc)
    have h0 : |t - t| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact hloc t t h0 h0 c₁ ha q₁ c hc q hq₁ hq
  have hall : P s := by
    refine isPreconnected_uIcc.induction₂' (fun a b => P a → P b) ?_
      (fun _ _ _ _ _ _ h1 h2 hp => h2 (h1 hp)) left_mem_uIcc right_mem_uIcc hbase
    intro σ hσ
    obtain ⟨δ, hδ, hst⟩ := hstep σ hσ
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds σ hδ)] with s' hs' hb'
    have hb'' : |s' - σ| < δ := by rw [Metric.mem_ball, Real.dist_eq] at hb'; exact hb'
    have h0 : |σ - σ| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact ⟨hst σ hσ s' hs' h0 hb'', hst s' hs' σ hσ hb'' h0⟩
  exact hall c₂ hb q₂ hq₂

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(FM-s) `Thm1569FlowMapSmoothStatement`, proved.** At `z = ι₁ q₁` (`ι₁ = c₁(·, t)` a slice
map) and `Φ z = ι₂ q₂`, (fs-3) along the flow line through `z` gives a `C^∞` chart flow map `Ψ`
near `q₁`; by uniqueness of flow lines `Φ ∘ ι₁ = ι₂ ∘ Ψ` near `q₁`, so `Φ` is smooth at `z`. -/
theorem thm1569FlowMapSmooth {n Δ : ℕ} : Thm1569FlowMapSmoothStatement.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ _ _ _ _ _ _ t s ht hs Φ hΦ
  have hT : R.times = Iic 0 := hZ.2.1
  have hK : (thm1569Neg R).times = Iio 0 := by
    change Iio 0 ∩ R.times = Iio 0
    rw [hT]
    exact inter_eq_left.mpr Iio_subset_Iic_self
  have hcompat : ∀ c d : R.flow.RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hts : uIcc t s ⊆ Iio 0 := by
    intro σ hσ
    rcases le_total t s with h | h
    · rw [uIcc_of_le h] at hσ; exact lt_of_le_of_lt hσ.2 hs
    · rw [uIcc_of_ge h] at hσ; exact lt_of_le_of_lt hσ.2 ht
  intro z
  obtain ⟨c₁, ⟨ha, hn₁⟩, q₁, rfl⟩ := z.exists_eq_toSliceManifold
  obtain ⟨c₂, ⟨hb, hn₂⟩, q₂, hq₂⟩ := (Φ (c₁.toSliceManifold ha hn₁ q₁)).exists_eq_toSliceManifold
  obtain ⟨γ, hγt, hγs, hγfl⟩ := hΦ (c₁.toSliceManifold ha hn₁ q₁)
  rw [hK] at hγfl
  have hγt' : c₁.toSpaceTime (q₁, ⟨t, ha.1⟩) = γ t := hγt.symm
  have hγs' : c₂.toSpaceTime (q₂, ⟨s, hb.1⟩) = γ s := by
    rw [hγs, ← hq₂]
    rfl
  obtain ⟨O, Ψ, hOo, hq₁O, -, hΨs, hΨfl⟩ :=
    thm1569FlowSmoothBetween_of_flowLine hT hx₀ hcompat isOpen_Iio subset_rfl hγfl hts
      c₁ ha q₁ hγt' c₂ hb q₂ hγs'
  refine SliceManifold.contMDiffAt_of_comp_toSliceManifold c₁ ha hn₁ ?_
  have hsm : ContMDiffAt (𝓡 c₁.dim) (𝓡 n) ∞ (c₂.toSliceManifold hb hn₂ ∘ Ψ) q₁ :=
    (c₂.contMDiff_toSliceManifold hb hn₂ (Ψ q₁)).comp q₁
      (hΨs.contMDiffAt (hOo.mem_nhds hq₁O))
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [hOo.mem_nhds hq₁O] with q hq
  obtain ⟨l, h, γ', hsub, hneg, hγ'a, hγ'b, hγ'fl⟩ := hΨfl q hq
  obtain ⟨γ'', hγ''t, hγ''s, hγ''fl⟩ := hΦ (c₁.toSliceManifold ha hn₁ q)
  rw [hK] at hγ''fl
  have heq : EqOn γ' γ'' (Ioo l h) :=
    thm1569_flowLine_eqOn hT hx₀ isOpen_Ioo hneg hγ'fl (hγ''fl.mono hneg) isPreconnected_Ioo
      subset_rfl (σ₀ := t) (hsub left_mem_uIcc) (hγ'a.trans hγ''t.symm)
  apply SliceManifold.ext
  apply Subtype.ext
  change ((Φ (c₁.toSliceManifold ha hn₁ q) : R.flow.regularPart) : R.flow.SpaceTime) =
    c₂.toSpaceTime (Ψ q, ⟨s, hb.1⟩)
  rw [← hγ''s, ← heq (hsub right_mem_uIcc), hγ'b]

end RicciFlow.Bamler.Structure
