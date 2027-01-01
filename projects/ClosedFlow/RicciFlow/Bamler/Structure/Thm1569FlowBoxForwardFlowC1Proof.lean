/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowBoxForwardContractionProof

/-! # (E1-a) the `C¹` forward flow map of a chart flow box (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
(E1-a) `Thm1569FlowBoxForwardFlowC1Statement'` (`Thm1569FlowBoxForwardContractionProof.lean`) is
closed here over two named children (`thm1569FlowBoxForwardFlowC1'_of_children`), both phrased
with the reusable relation `Thm1569FlowC1Between` (a `C¹` chart flow map between two chart times,
with a prescribed value at the base point):

* (E1-a-i) `Thm1569FlowC1LocalStatement`: near each time `σ` of a flow line `β`, any two chart
  points of `β` at times `a, b` close to `σ` are joined by a `C¹` chart flow map (one chart at
  `β σ` with its jointly smooth local flow, composed with the chart transitions at `a` and `b`);
* (E1-a-ii) `Thm1569FlowC1TransStatement`: `C¹` chart flow maps compose (composition of `C¹`
  maps; concatenation of flow lines, glued by uniqueness). PROVED here (`thm1569FlowC1Trans`),
  so (E1-a) rests on (E1-a-i) alone (`thm1569FlowBoxForwardFlowC1'_of_local`).

The glue (proved here) is the continuity method along the connected interval `[t, t₂]`
(`IsPreconnected.induction₂'`): the property "every chart point of `β s` is reached from
`(c', Φ p, t)` by a `C¹` chart flow map" holds at `t` by (E1-a-i) and is locally constant by
(E1-a-i) and (E1-a-ii).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A `C¹` chart flow map of `∂_𝔱 - ∇f` from `(c₁, a)` to `(c₂, b)` sending `q₁` to `q₂`.**
On an open `O ∋ q₁` a map `Ψ : M'_{c₁} → M'_{c₂}`, `C¹` on `O`, with `Ψ q₁ = q₂`, such that for
every `q ∈ O` a flow line `γ` of `∂_𝔱 - ∇f` on an open interval `⊇ [a, b]` (either order) of
negative times passes through `c₁(q, a)` and `c₂(Ψ q, b)`. -/
def Thm1569FlowC1Between (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ) (x₀ : R.flow.SpaceTime)
    (c₁ : R.flow.RegularChart) (a : ℝ) (ha : a ∈ c₁.openTimes) (c₂ : R.flow.RegularChart)
    (b : ℝ) (hb : b ∈ c₂.openTimes) (q₁ : c₁.Carrier) (q₂ : c₂.Carrier) : Prop :=
  ∃ (O : Set c₁.Carrier) (Ψ : c₁.Carrier → c₂.Carrier), IsOpen O ∧ q₁ ∈ O ∧ Ψ q₁ = q₂ ∧
    ContMDiffOn (𝓡 c₁.dim) (𝓡 c₂.dim) 1 Ψ O ∧
    ∀ q ∈ O, ∃ (l h : ℝ) (γ : ℝ → R.flow.SpaceTime), uIcc a b ⊆ Ioo l h ∧ Ioo l h ⊆ Iio 0 ∧
      γ a = c₁.toSpaceTime (q, ⟨a, ha.1⟩) ∧ γ b = c₂.toSpaceTime (Ψ q, ⟨b, hb.1⟩) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (Ioo l h)

/-- **(E1-a-i) one-chart `C¹` local flow, with chart changes** (TeX l.5722–5724). Let `β` be a
flow line of `∂_𝔱 - ∇f` on an open `J` of negative times and `σ ∈ J`. There is `δ > 0` such that
for all times `a, b` within `δ` of `σ` (either order), all regular charts `c₁ ∋ a`, `c₂ ∋ b` and
chart points `c₁(q₁, a) = β a`, `c₂(q₂, b) = β b`, there is a `C¹` chart flow map from `(c₁, a)`
to `(c₂, b)` sending `q₁` to `q₂`.

*Why true.* Take a regular chart `c` at `β σ` and its window (`thm1569_chartWindow`); the field
`-∇_{g_s} f(·, s)` is jointly smooth there (`thm1569_negGradient_contMDiffOn`), so
`exists_smooth_timeDependent_localFlow_fd` gives a jointly smooth local flow `Φ` on
`W × (-ε, ε)`, `W ∋ (σ, κ(β σ))`. For `δ ≤ ε/2` small, `(a, κ(β a)) ∈ W` (continuity of `β`,
`thm1569IsFlowLine_continuousAt`). Then `Ψ = χ₂ ∘ Φ((a, ·), b - a) ∘ χ₁` with `χ₁, χ₂` the
smooth transitions `c₁ → c` at `a` and `c → c₂` at `b` (`hcompat`, `RegularPartChart.Compatible`)
is `C^∞` near `q₁`; its flow lines are those of `thm1569_isFlowLine_of_chart` on
`(a - ε/2, a + ε/2)`, and `Ψ q₁ = q₂` by uniqueness (`thm1569_flowLine_eqOn`) and injectivity of
`c₂`. Est. 120–180 lines. -/
def Thm1569FlowC1LocalStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
    (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (J : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J → J ⊆ Iio 0 →
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J → ∀ σ ∈ J, ∃ δ > (0 : ℝ),
        ∀ a b : ℝ, |a - σ| < δ → |b - σ| < δ →
          ∀ (c₁ : R.flow.RegularChart) (ha : a ∈ c₁.openTimes) (q₁ : c₁.Carrier)
            (c₂ : R.flow.RegularChart) (hb : b ∈ c₂.openTimes) (q₂ : c₂.Carrier),
            c₁.toSpaceTime (q₁, ⟨a, ha.1⟩) = β a → c₂.toSpaceTime (q₂, ⟨b, hb.1⟩) = β b →
            Thm1569FlowC1Between R n x₀ c₁ a ha c₂ b hb q₁ q₂

/-- **(E1-a-ii) `C¹` chart flow maps compose** (TeX l.5722–5724). A `C¹` chart flow map from
`(c₁, a)` to `(c₂, b)` sending `q₁ ↦ q₂`, followed by one from `(c₂, b)` to `(c₃, d)` sending
`q₂ ↦ q₃`, gives one from `(c₁, a)` to `(c₃, d)` sending `q₁ ↦ q₃`.

*Why true.* `O = O₁ ∩ Ψ₁⁻¹(O₂)` is open (`ContinuousOn.isOpen_inter_preimage`), `Ψ = Ψ₂ ∘ Ψ₁`
is `C¹` on `O` (`ContMDiffOn.comp`). For `q ∈ O` the two flow lines meet at `c₂(Ψ₁ q, b)`, hence
agree on the intersection of their intervals (`thm1569_flowLine_eqOn`, an interval containing
`b`); the concatenation (`if σ ∈ I₁ then γ₁ else γ₂`, as in `thm1569_isOpen_survivors`) is a flow
line on the union interval `⊇ [a, b] ∪ [b, d] ⊇ [a, d]` (`thm1569IsFlowLine_congr`).
Est. 60–80 lines. -/
def Thm1569FlowC1TransStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
    ∀ (c₁ : R.flow.RegularChart) (a : ℝ) (ha : a ∈ c₁.openTimes) (c₂ : R.flow.RegularChart)
      (b : ℝ) (hb : b ∈ c₂.openTimes) (c₃ : R.flow.RegularChart) (d : ℝ)
      (hd : d ∈ c₃.openTimes) (q₁ : c₁.Carrier) (q₂ : c₂.Carrier) (q₃ : c₃.Carrier),
      Thm1569FlowC1Between R n x₀ c₁ a ha c₂ b hb q₁ q₂ →
      Thm1569FlowC1Between R n x₀ c₂ b hb c₃ d hd q₂ q₃ →
      Thm1569FlowC1Between R n x₀ c₁ a ha c₃ d hd q₁ q₃

/-- **(E1-a-ii) `Thm1569FlowC1TransStatement`, proved.** `Ψ₂ ∘ Ψ₁` on `O₁ ∩ Ψ₁⁻¹(O₂)`; the flow
lines meet at time `b`, agree on the intersection of their intervals (`thm1569_flowLine_eqOn`),
and their concatenation is a flow line on the union interval (`thm1569IsFlowLine_congr`). -/
theorem thm1569FlowC1Trans : Thm1569FlowC1TransStatement.{u} := by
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(E1-a) over (E1-a-i) and (E1-a-ii).** Along the flow line `β` from `c'(Φ p, t)` to
`c(p, t₂)`, let `P s` say that every chart point of `β s` (time `s` open in its chart) is reached
from `(c', Φ p, t)` by a `C¹` chart flow map. `P t` holds by (E1-a-i) with `a = b = t`; near each
`s ∈ [t, t₂]`, `P` passes between nearby times by (E1-a-i) and (E1-a-ii) (every `β s` is regular,
so it has a chart point); `[t, t₂]` is connected, so `P t₂` holds, and its instance at
`(c, p, t₂)` is (E1-a). -/
theorem thm1569FlowBoxForwardFlowC1'_of_children {n Δ : ℕ}
    (hL : Thm1569FlowC1LocalStatement.{u}) (hTr : Thm1569FlowC1TransStatement.{u}) :
    Thm1569FlowBoxForwardFlowC1Statement'.{u} E n Δ := by
  intro _ _ _ _ _ _ _ _ R _ hZ _ x₀ hx₀ _ _ _ _ _ hcompat t t₂ htt _ c h₂ c' h₁ V Φ _ _ hflow
    p hp
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨J, β, hJo, hJc, hJ0, hβt₂, hβt, hfl⟩ := hflow p hp
  let P : ℝ → Prop := fun s => ∀ (c₂ : R.flow.RegularChart) (hb : s ∈ c₂.openTimes)
    (q₂ : c₂.Carrier), c₂.toSpaceTime (q₂, ⟨s, hb.1⟩) = β s →
      Thm1569FlowC1Between R n x₀ c' t h₁ c₂ s hb (Φ p) q₂
  -- every point of the flow line has a chart point at an open chart time
  have hchart : ∀ s ∈ J, ∃ (c₁ : R.flow.RegularChart) (ha : s ∈ c₁.openTimes)
      (q₁ : c₁.Carrier), c₁.toSpaceTime (q₁, ⟨s, ha.1⟩) = β s := by
    intro s hs
    obtain ⟨hst, hr, -⟩ := hfl s hs
    obtain ⟨c₁, hcN, ⟨q, σ⟩, hq⟩ := hr
    have hσ : (σ : ℝ) = s := by rw [← hst, ← hq]; rfl
    have ha : s ∈ c₁.openTimes := ⟨by rw [← hσ]; exact σ.2, by rw [← hst]; exact hcN⟩
    refine ⟨c₁, ha, q, ?_⟩
    have e : (⟨s, ha.1⟩ : c₁.times) = σ := Subtype.ext hσ.symm
    rw [e]
    exact hq
  have hstep : ∀ s ∈ Icc t t₂, ∃ δ > (0 : ℝ), ∀ s₁ ∈ Icc t t₂, ∀ s₂ ∈ Icc t t₂,
      |s₁ - s| < δ → |s₂ - s| < δ → P s₁ → P s₂ := by
    intro s hs
    obtain ⟨δ, hδ, hloc⟩ := hL R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl s (hJc hs)
    refine ⟨δ, hδ, fun s₁ hs₁ s₂ _ h1 h2 hP c₂ hb q₂ hq₂ => ?_⟩
    obtain ⟨c₁, ha, q₁, hq₁⟩ := hchart s₁ (hJc hs₁)
    exact hTr R hT n x₀ hx₀ c' t h₁ c₁ s₁ ha c₂ s₂ hb (Φ p) q₁ q₂ (hP c₁ ha q₁ hq₁)
      (hloc s₁ s₂ h1 h2 c₁ ha q₁ c₂ hb q₂ hq₁ hq₂)
  have hbase : P t := by
    intro c₂ hb q₂ hq₂
    obtain ⟨δ, hδ, hloc⟩ := hL R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl t (hJc ⟨le_rfl, htt⟩)
    have h0 : |t - t| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact hloc t t h0 h0 c' h₁ (Φ p) c₂ hb q₂ hβt.symm hq₂
  have hall : P t₂ := by
    refine isPreconnected_Icc.induction₂' (fun a b => P a → P b) ?_
      (fun _ _ _ _ _ _ h1 h2 hp => h2 (h1 hp)) (left_mem_Icc.2 htt) (right_mem_Icc.2 htt)
      hbase
    intro s hs
    obtain ⟨δ, hδ, hst⟩ := hstep s hs
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with s' hs' hb
    have hb' : |s' - s| < δ := by rw [Metric.mem_ball, Real.dist_eq] at hb; exact hb
    have h0 : |s - s| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact ⟨hst s hs s' hs' h0 hb', hst s' hs' s hs hb' h0⟩
  obtain ⟨O, Ψ, hOo, hpO, -, hΨs, hΨfl⟩ := hall c h₂ p hβt₂.symm
  refine ⟨O, Ψ, hOo, hpO, hΨs, fun q hq => ?_⟩
  obtain ⟨l, h, γ, hsub, hneg, hγt, hγt₂, hγfl⟩ := hΨfl q hq
  exact ⟨Ioo l h, γ, isOpen_Ioo, by rw [← uIcc_of_le htt]; exact hsub, hneg, hγt₂, hγt, hγfl⟩

variable (E) in
/-- **(E1-a) over (E1-a-i) alone**, with (E1-a-ii) proved (`thm1569FlowC1Trans`). -/
theorem thm1569FlowBoxForwardFlowC1'_of_local {n Δ : ℕ}
    (hL : Thm1569FlowC1LocalStatement.{u}) : Thm1569FlowBoxForwardFlowC1Statement'.{u} E n Δ :=
  thm1569FlowBoxForwardFlowC1'_of_children E hL thm1569FlowC1Trans

end RicciFlow.Bamler.Structure
