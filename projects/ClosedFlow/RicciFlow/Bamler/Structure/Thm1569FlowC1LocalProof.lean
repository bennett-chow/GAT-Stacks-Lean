/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowBoxForwardFlowC1Proof
import RicciFlow.Bamler.Structure.Thm1569SurvivorsOpenProof

/-! # (E1-a-i) the one-chart `C¹` local flow with chart changes (Theorem 15.69), proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
This file proves the frozen child `Thm1569FlowC1LocalStatement`
(`Thm1569FlowBoxForwardFlowC1Proof.lean`) as `thm1569FlowC1Local`, with no open children, and
hence (E1-a) `Thm1569FlowBoxForwardFlowC1Statement'` (`thm1569FlowBoxForwardFlowC1'`).

## Proof

Take a regular chart `c` at `β σ`, its window `(a₀, b₀)` (`thm1569_chartWindow`) and the jointly
smooth local flow `Φ` of `-∇f` on `W × (-ε, ε)`, `W ∋ (σ, κ(β σ))`
(`exists_smooth_timeDependent_localFlow_fd`), as in `thm1569_localFlowBox_joint`. Choose `δ` so
that `β τ` lies in the chart neighbourhood `U` of `W`, `τ ∈ J ∩ (a₀, b₀)` for `|τ - σ| < δ`, and
`δ ≤ ε / 2`. For `a, b` within `δ` of `σ`, `Ψ = χ₂ ∘ Φ((a, ·), b - a) ∘ χ₁` with `χ₁ : c₁ → c`
at time `a` and `χ₂ : c → c₂` at time `b` the transitions of `hcompat`; `Ψ` is `C^∞` near `q₁`,
the chart curves `τ ↦ c(Φ((a, χ₁ q), τ - a), τ)` are flow lines (`thm1569_isFlowLine_of_chart`),
and `Ψ q₁ = q₂` since the curve through `β a` follows `β` up to time `b`
(`thm1569_flowLine_eqOn`).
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

/-- **(E1-a-i) `Thm1569FlowC1LocalStatement`, proved.** One chart `c` at `β σ` with its jointly
smooth local flow `Φ`; `Ψ = χ₂ ∘ Φ((a, ·), b - a) ∘ χ₁` with the chart transitions `χ₁, χ₂`. -/
theorem thm1569FlowC1Local : Thm1569FlowC1LocalStatement.{u} := by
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
  · exact (hχ₂s.comp (hgs.mono inter_subset_left) fun q (hq : q ∈ O) => hq.2).of_le (by simp)
  · have hqW : (a, χ₁' q) ∈ W := hq.1.2
    refine ⟨a - ε, a + ε, γf (χ₁' q), fun τ hτ => (hsubK hτ).1,
      fun τ hτ => (hIv _ hqW τ hτ).2.2, ?_, ?_, hline _ hqW⟩
    · rw [hγf _ a hac.1, sub_self, hΦ0 _ hqW]
      exact (congrArg Subtype.val (htr₁ q hq.1.1 a ha₁ hac haJ₁)).symm
    · rw [hγf _ b hbc.1]
      exact congrArg Subtype.val (htr₂ (g q) hq.2 b hbc hb₂ hbJ₂)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(E1-a) `Thm1569FlowBoxForwardFlowC1Statement'`, proved**:
`thm1569FlowBoxForwardFlowC1'_of_local` with (E1-a-i) `thm1569FlowC1Local`. -/
theorem thm1569FlowBoxForwardFlowC1' {n Δ : ℕ} :
    Thm1569FlowBoxForwardFlowC1Statement'.{u} E n Δ :=
  thm1569FlowBoxForwardFlowC1'_of_local E thm1569FlowC1Local

end RicciFlow.Bamler.Structure
