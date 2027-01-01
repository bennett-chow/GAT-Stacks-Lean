/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CutoffTransportSplit
import RicciFlow.Bamler.Structure.Thm1569SurvivorsOpenProof
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren
import RicciFlow.Bamler.Structure.Thm1569CompletenessProof

/-! # CT-M and CT-1 of the `∂_𝔱 - ∇f` cutoff transport (Theorem 15.69), over flow children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (TeX l.5559–5566),
transplanted to `∂_𝔱 - ∇f` at TeX l.5722–5724. This file closes two children of
`thm1569BackwardCutoffMass'_of_transportChildren` (`Thm1569CutoffTransportSplit.lean`):

* CT-M `Thm1569CutoffGraphMeasurableStatement'` (`thm1569CutoffGraphMeasurable'_of_jointFlow`),
  over `Thm1569FlowMapJointContinuityStatement` (joint continuity of the backward flow map);
* CT-1 `Thm1569CutoffFlowLineFTCStatement'` (`thm1569CutoffFlowLineFTC'_of_children`), over
  `Thm1569MaximalFlowLineStatement` (maximal flow lines through regular points) and
  `Thm1569CutoffAlongFlowLineDerivStatement'` (`|d/dt η_r(β t)| ≤ Cst/r²` along flow lines with
  `f ≤ L`, at times `≤ T₀ < 0`).

`Thm1569MaximalFlowLineStatement` is proved here (`thm1569MaximalFlowLine`, Zorn as in
`thm1569_exists_flowLine_Iio`). So `hmass′` (`Thm1569BackwardCutoffMassStatement'`) follows over
the joint-continuity and derivative children, CT-2/3 and `hP`
(`thm1569BackwardCutoffMass'_of_flowDeriv`).

## CT-M

`G = O ∩ (A × [t₁, t₂])` with `A = {y ∈ ℛ_{t₂} : f(y) < L + 1}` Borel (`K(x₀; ·)` continuous on the
open set `ℛ_{t₂}`, `log` measurable) and `O` the pairs `(y, t)` such that `y` flows back to `t`
with `0 < η_r(β_y(t)) < 1`; `O` is open by the joint continuity child.

## CT-1

For `y` in the mass set take the maximal flow line `β` through `y` on `W`. If `t ≤ t₁` lay in `W`,
`y` would survive until `t₁`; so `W` is bounded below by `t₁`, and (b6) for `∂_𝔱 - ∇f`
(`Thm1569FlowLineCutoff`) gives `η_r(β u) = 0` for some `u ∈ W`, `u < t₂`. The derivative child and
`one_le_mul_measureReal_of_deriv_bound` on `[u, t₂]` give `1 ≤ (Cst/r²) |{0 < η_r ∘ β < 1}|`, and
that set lies in the section `G_y`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

open Classical in
/-- The cutoff `η_r` read along a curve `β` (`0` off the regular part). -/
def thm1569CutoffAlong {I : Set ℝ} (F : MetricFlow.{u} I) (η : ℝ → F.regularPart → ℝ) (r : ℝ)
    (β : ℝ → F.SpaceTime) (t : ℝ) : ℝ :=
  if hb : β t ∈ F.regularPart then η r ⟨β t, hb⟩ else 0

/-! ## The children -/

/-- **Joint continuity of the backward flow map of `∂_𝔱 - ∇f`.** If `y₀ ∈ 𝒳_s` flows (along a
flow line `β₀` on an open `J' ⊇ [s, s₀]` of negative times) to time `s₀`, then near `(y₀, s₀)`
every `(y, t)` flows to time `t`, and `(y, t) ↦ β_y(t)` is continuous at `(y₀, s₀)`.

*Why true.* Continuous dependence of ODE solutions on initial data and time. As in
`thm1569_isOpen_survivors` (continuity method along `[s, s₀]`, gluing by `thm1569_flowLine_eqOn`),
with the local flow box `thm1569_localFlowBox` upgraded to joint continuity in `(x', r)`: its
chart flow `Φ` (`exists_smooth_timeDependent_localFlow_fd`) is jointly smooth, and
`(q, r) ↦ c(q, r)` is continuous. Size: 200–300 lines. -/
def Thm1569FlowMapJointContinuityStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
  ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
  (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
  ∀ (s : ℝ) (hs : s ∈ R.times) (y₀ : R.flow.Slice ⟨s, hs⟩) (s₀ : ℝ) (J' : Set ℝ)
    (β₀ : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s s₀ ⊆ J' → J' ⊆ Iio 0 →
    β₀ s = ⟨⟨s, hs⟩, y₀⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β₀ J' →
    ∃ N ∈ 𝓝 (y₀, s₀), ∃ G : R.flow.Slice ⟨s, hs⟩ × ℝ → R.flow.SpaceTime,
      ContinuousAt G (y₀, s₀) ∧ G (y₀, s₀) = β₀ s₀ ∧
      ∀ p ∈ N, ∃ (J'' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J'' ∧ uIcc s p.2 ⊆ J'' ∧
        J'' ⊆ Iio 0 ∧ β s = ⟨⟨s, hs⟩, p.1⟩ ∧
        Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J'' ∧ β p.2 = G p

/-- **Maximal flow lines of `∂_𝔱 - ∇f`.** Through every regular `y` with `𝔱(y) < 0` passes a
flow line on an open interval `W ∋ 𝔱(y)` of negative times that cannot be continued past
`sInf W` (in the form used by `Thm1569FlowLineCutoff`).

*Why true.* Local existence (`thm1569_localFlowBox`) and Zorn's lemma on flow-line pieces through
`y`, ordered by extension, exactly as in `thm1569_exists_flowLine_Iio` (unions of chains are
pieces, `thm1569IsFlowLine_congr`). A maximal piece `(W, γ)` has no continuation `(W', γ')`
with `sInf W ∈ W'`: if `W` is bounded below, `sInf W ∉ W` (`W` open), so `W ⊊ W'` contradicts
maximality; if not, `sInf W = 0 ∉ W' ⊆ (-∞, 0)`. Size: 120–180 lines. -/
def Thm1569MaximalFlowLineStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
  ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
  (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
  ∀ y ∈ R.flow.regularPart, (y.time : ℝ) < 0 →
    ∃ (W : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen W ∧ W.OrdConnected ∧ (y.time : ℝ) ∈ W ∧
      W ⊆ Iio 0 ∧ γ y.time = y ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ W ∧
      ¬ ∃ (W' : Set ℝ) (γ' : ℝ → R.flow.SpaceTime), IsOpen W' ∧ W'.OrdConnected ∧ W ⊆ W' ∧
        sInf W ∈ W' ∧ W' ⊆ Iio 0 ∧ EqOn γ' γ W ∧
        Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' W'

/-! ## Maximal flow lines -/

/-- **Maximal flow lines exist (`Thm1569MaximalFlowLineStatement`).** Local existence from the
flow box `thm1569_localFlowBox`, Zorn's lemma on pieces (`Thm1569Piece`) as in
`thm1569_exists_flowLine_Iio`; a continuation past `sInf W` contradicts maximality. -/
theorem thm1569MaximalFlowLine : Thm1569MaximalFlowLineStatement.{u} := by
  classical
  intro R hT n x₀ hx₀ hcompat x hx hx0
  set f := thm1569Potential R.flow n x₀ with hf
  obtain ⟨U, -, hxU, ε, hε, Ψ, hΨ, -⟩ := thm1569_localFlowBox hT hx₀ hcompat hx hx0
  obtain ⟨h1, h2, h3⟩ := hΨ x hxU
  let p₀ : Thm1569Piece R.flow f x := ⟨Ioo ((x.time : ℝ) - ε) (x.time + ε), Ψ x, isOpen_Ioo,
    ordConnected_Ioo, ⟨by linarith, by linarith⟩, h2, h1, h3⟩
  let r : Thm1569Piece R.flow f x → Thm1569Piece R.flow f x → Prop :=
    fun p q => p.J ⊆ q.J ∧ EqOn p.γ q.γ p.J
  have htrans : ∀ {a b c}, r a b → r b c → r a c := fun hab hbc =>
    ⟨hab.1.trans hbc.1, fun σ hσ => (hab.2 hσ).trans (hbc.2 (hab.1 hσ))⟩
  have hchain : ∀ c, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let J : Set ℝ := ⋃ p ∈ c, p.J
      let γ : ℝ → R.flow.SpaceTime := fun σ => if h : ∃ p ∈ c, σ ∈ p.J then h.choose.γ σ else x
      have key : ∀ p ∈ c, ∀ σ ∈ p.J, γ σ = p.γ σ := by
        intro p hp σ hσ
        have h : ∃ p ∈ c, σ ∈ p.J := ⟨p, hp, hσ⟩
        simp only [γ, dite_eq_left h]
        obtain ⟨hq, hσq⟩ := h.choose_spec
        rcases eq_or_ne h.choose p with e | e
        · rw [e]
        rcases hc hq hp e with h1 | h1
        · exact h1.2 hσq
        · exact (h1.2 hσ).symm
      obtain ⟨p₁, hp₁⟩ := hne
      have hflow : Thm1569IsFlowLine R.flow f γ J := by
        intro σ hσ
        obtain ⟨p, hp, hσp⟩ := mem_iUnion₂.1 hσ
        refine thm1569IsFlowLine_congr p.flow (fun σ' hσ' => ?_) σ hσp
        filter_upwards [p.isOpen.mem_nhds hσ'] with τ hτ using key p hp τ hτ
      have hord : J.OrdConnected := by
        refine ⟨fun a ha b hb => ?_⟩
        obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 ha
        obtain ⟨q, hq, hbq⟩ := mem_iUnion₂.1 hb
        have hsub : ∀ s ∈ c, a ∈ s.J → b ∈ s.J → Icc a b ⊆ J := fun s hs has hbs =>
          (s.ordConnected.out has hbs).trans (subset_iUnion₂ (s := fun p _ => p.J) s hs)
        rcases eq_or_ne p q with e | e
        · exact hsub q hq (e ▸ hap) hbq
        rcases hc hp hq e with h1 | h1
        · exact hsub q hq (h1.1 hap) hbq
        · exact hsub p hp hap (h1.1 hbq)
      refine ⟨⟨J, γ, isOpen_biUnion fun p _ => p.isOpen, hord,
        subset_iUnion₂ (s := fun p _ => p.J) p₁ hp₁ p₁.mem,
        iUnion₂_subset fun p _ => p.sub, (key p₁ hp₁ _ p₁.mem).trans p₁.start, hflow⟩,
        fun p hp => ⟨subset_iUnion₂ (s := fun p _ => p.J) p hp,
          fun σ hσ => (key p hp σ hσ).symm⟩⟩
    · exact ⟨p₀, fun a ha => absurd ⟨a, ha⟩ hne⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain htrans
  refine ⟨m.J, m.γ, m.isOpen, m.ordConnected, m.mem, m.sub, m.start, m.flow, ?_⟩
  rintro ⟨W', γ', hW'o, hW'c, hsub, hinf, hW'0, heq, hfl⟩
  have hbdd : BddBelow m.J := by
    by_contra hnb
    have h0 : sInf m.J = 0 := Real.sInf_of_not_bddBelow hnb
    have h' := hW'0 hinf
    rw [h0] at h'
    exact lt_irrefl (0 : ℝ) (mem_Iio.1 h')
  have hnot : sInf m.J ∉ m.J := fun h => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 m.isOpen _ h
    have hm' : sInf m.J - δ / 2 ∈ m.J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [csInf_le hbdd hm']
  let q : Thm1569Piece R.flow f x :=
    ⟨W', γ', hW'o, hW'c, hsub m.mem, hW'0, (heq m.mem).trans m.start, hfl⟩
  exact hnot ((hm q ⟨hsub, fun σ hσ => (heq hσ).symm⟩).1 hinf)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The cutoff along flow lines of `∂_𝔱 - ∇f` has derivative `O(r⁻²)`** (Bamler III,
TeX l.5559–5560 for `∂_𝔱 - ∇f`). In the setting of `Thm1569CutoffTransportStatement'`, for
`T₀ < 0` and `L` there is `Cst ≥ 0` such that for `0 < r < 1` and every flow line `β` of
`∂_𝔱 - ∇f` on an open interval `W'` of negative times with `f(β σ) ≤ L` at one time,
`h = η_r ∘ β` is differentiable on `W'` with `|h'| ≤ Cst/r²` at times `≤ T₀`.

*Why true.* `h` is smooth along `β` (chart lifts of `β` are differentiable, `η_r` is smooth,
(b3)), with `h' = ∂_𝔱 η_r - ⟨∇η_r, ∇f⟩`. By (15.70) `f` is constant along `β` (`∂_𝔱 f = |∇f|²`,
`R + Δf = n/2τ`), so `f ≤ L` on `W'`, and `τ(|∇f|² + R) = f - W` (trace of the first line in the
second). Where `η_r(β t) > 0`, (b1) gives `Rad ≥ r`, hence `R ≥ -C(n) r⁻²` (Lemma 15.16(g); or
`R ≥ 0` on the ancient limit), so `|∇f| ≤ √(max(L - W, 0)/|T₀|) + √C(n)/r` for `t ≤ T₀`, and
`|h'| ≤ C₀ r⁻² + C₀ r⁻¹ |∇f| ≤ Cst r⁻²` (`r < 1`). Where `η_r(β t) = 0`, `h` has an interior
minimum, so `h' = 0`. Size: 250–350 lines (chart computation of `h'`, the gradient bound). -/
def Thm1569CutoffAlongFlowLineDerivStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
          Thm1569FlowLineCutoff R.flow (thm1569Potential R.flow n x₀) η →
        ∀ T₀ : ℝ, T₀ < 0 → ∀ L : ℝ, ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ r : ℝ, 0 < r → r < 1 →
          ∀ (W' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen W' → W'.OrdConnected →
            W' ⊆ Iio 0 → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β W' →
            (∃ σ ∈ W', thm1569Potential R.flow n x₀ (β σ) ≤ L) →
            ∀ t ∈ W', DifferentiableAt ℝ (thm1569CutoffAlong R.flow η r β) t ∧
              (t ≤ T₀ → |deriv (thm1569CutoffAlong R.flow η r β) t| ≤ Cst / r ^ 2)

/-! ## CT-M -/

/-- **CT-M over the joint continuity of the flow map.** -/
theorem thm1569CutoffGraphMeasurable'_of_jointFlow {n Δ : ℕ}
    (hJF : Thm1569FlowMapJointContinuityStatement.{u}) :
    Thm1569CutoffGraphMeasurableStatement'.{u} E n Δ := by
  classical
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat C₀ Rad η hcd
    hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L r hr hr1
  have hI0 : R.times = Iic 0 := hZ.2.1
  set f := thm1569Potential R.flow n x₀ with hf
  set t₁ : ℝ := ((γ σ₂).time : ℝ) - a * -σ₂ with ht₁
  set t₂ : ℝ := ((γ σ₁).time : ℝ) - a * -σ₁ with ht₂
  have ht₂0 : t₂ < 0 := by
    have h1 : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
    have h2 : σ₁ < 0 := hJs hσ₁
    rw [ht₂, h1]
    nlinarith
  have hηc : Continuous (η r) := (hcd.2.2 r hr).2.2.2.1.continuous
  let ι : R.flow.Slice ⟨t₂, hs⟩ → R.flow.SpaceTime := fun y => ⟨⟨t₂, hs⟩, y⟩
  have hι : Continuous ι := continuous_sliceInclusion _ _
    (isLeftAccumulationTime_of_leftOpen (thm1569_ordConnected_times hI0)
      (thm1569_exists_lt_times hI0) hs)
  set O : Set (R.flow.Slice ⟨t₂, hs⟩ × ℝ) :=
    {p | ∃ (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J' ∧ uIcc t₂ p.2 ⊆ J' ∧
      J' ⊆ Iio 0 ∧ β t₂ = ι p.1 ∧ Thm1569IsFlowLine R.flow f β J' ∧
      ∃ hb : β p.2 ∈ R.flow.regularPart, 0 < η r ⟨_, hb⟩ ∧ η r ⟨_, hb⟩ < 1} with hOdef
  set U : Set (R.flow.Slice ⟨t₂, hs⟩) := ι ⁻¹' R.flow.regularPart with hUdef
  set A : Set (R.flow.Slice ⟨t₂, hs⟩) :=
    Subtype.val '' ((U.domRestrict fun y => f (ι y)) ⁻¹' Iio ((L : ℝ) + 1)) with hAdef
  have hG : thm1569CutoffGraph R.flow f (γ σ₁) (a * -σ₁) t₁ hs η ((L : ℝ) + 1) r =
      O ∩ (A ×ˢ Icc t₁ t₂) := by
    ext ⟨y', t⟩
    constructor
    · rintro ⟨hy, hfy, ht, J', β, hJ'o, hsub, hJ'0, hβ, hβfl, hb, h0, h1⟩
      exact ⟨⟨J', β, hJ'o, by rw [uIcc_of_ge ht.2]; exact hsub, hJ'0, hβ, hβfl, hb, h0, h1⟩,
        ⟨⟨y', hy⟩, hfy, rfl⟩, ht⟩
    · rintro ⟨⟨J', β, hJ'o, hsub, hJ'0, hβ, hβfl, hb, h0, h1⟩, ⟨⟨y, hy⟩, hfy, rfl⟩, ht⟩
      exact ⟨hy, hfy, ht, J', β, hJ'o, by rw [← uIcc_of_ge ht.2]; exact hsub, hJ'0, hβ, hβfl,
        hb, h0, h1⟩
  -- `A` is Borel
  have hk : ContinuousOn (fun y => R.flow.regularPartHeatKernel x₀ (ι y)) U := by
    intro y hy
    refine (ContinuousAt.comp (g := fun w : R.flow.SpaceTime =>
      R.flow.regularPartHeatKernel x₀ w) (f := ι) (x := y)
      (thm1560_continuousAt_kernel_regular hI (thm1560_exists_lt_of_Iic hI0) x₀ ⟨ι y, hy⟩ ?_)
      hι.continuousAt).continuousWithinAt
    change t₂ < (x₀.time : ℝ)
    rw [hx₀]
    exact ht₂0
  have hAm : MeasurableSet A := by
    have hU : IsOpen U := R.flow.isOpen_regularPart.preimage hι
    have h1 : Measurable (U.domRestrict fun y => R.flow.regularPartHeatKernel x₀ (ι y)) :=
      hk.domRestrict.measurable
    have h2 : Measurable (U.domRestrict fun y => f (ι y)) :=
      (Real.measurable_log.comp h1).neg.sub_const
        ((n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - t₂)))
    exact hU.measurableSet.subtype_image (h2 measurableSet_Iio)
  -- `O` is open
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨y₀, s₀⟩ ⟨J', β₀, hJ'o, hsub, hJ'0, hβ₀, hfl₀, hb₀, h0, h1⟩
    obtain ⟨N, hN, G, hGc, hG0, hNG⟩ :=
      hJF R hI0 n x₀ hx₀ hcompat t₂ hs y₀ s₀ J' β₀ hJ'o hsub hJ'0 hβ₀ hfl₀
    set V : Set R.flow.SpaceTime :=
      {x | ∃ hx : x ∈ R.flow.regularPart, 0 < η r ⟨x, hx⟩ ∧ η r ⟨x, hx⟩ < 1} with hVdef
    have hVo : IsOpen V := by
      have hVe : V = Subtype.val '' {x : R.flow.regularPart | 0 < η r x ∧ η r x < 1} := by
        ext x
        constructor
        · rintro ⟨hx, hx0, hx1⟩
          exact ⟨⟨x, hx⟩, ⟨hx0, hx1⟩, rfl⟩
        · rintro ⟨⟨x, hx⟩, ⟨hx0, hx1⟩, rfl⟩
          exact ⟨hx, hx0, hx1⟩
      rw [hVe]
      exact R.flow.isOpen_regularPart.isOpenMap_subtype_val _
        ((isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const))
    have hV0 : G (y₀, s₀) ∈ V := by
      rw [hG0]
      exact ⟨hb₀, h0, h1⟩
    filter_upwards [hN, hGc.preimage_mem_nhds (hVo.mem_nhds hV0)] with p hp hpV
    obtain ⟨J'', β, hJo'', hsub'', hJ0'', hβs, hβfl, hβG⟩ := hNG p hp
    refine ⟨J'', β, hJo'', hsub'', hJ0'', hβs, hβfl, ?_⟩
    rw [hβG]
    exact hpV
  rw [hG]
  exact hO.measurableSet.inter (hAm.prod measurableSet_Icc)

/-! ## CT-1 -/

/-- **CT-1 over maximal flow lines and the derivative bound along flow lines.** -/
theorem thm1569CutoffFlowLineFTC'_of_children {n Δ : ℕ}
    (hMax : Thm1569MaximalFlowLineStatement.{u})
    (hDer : Thm1569CutoffAlongFlowLineDerivStatement'.{u} E n Δ) :
    Thm1569CutoffFlowLineFTCStatement'.{u} E n Δ := by
  classical
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat C₀ Rad η hcd
    hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  have hI0 : R.times = Iic 0 := hZ.2.1
  set f := thm1569Potential R.flow n x₀ with hf
  set t₁ : ℝ := ((γ σ₂).time : ℝ) - a * -σ₂ with ht₁
  set t₂ : ℝ := ((γ σ₁).time : ℝ) - a * -σ₁ with ht₂
  have e1 : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
  have e2 : ((γ σ₂).time : ℝ) = σ₂ := (hfl σ₂ hσ₂).1
  have hσ0 : σ₁ < 0 := hJs hσ₁
  have ht₂0 : t₂ < 0 := by rw [ht₂, e1]; nlinarith
  have ht₁₂ : t₁ ≤ t₂ := by rw [ht₁, ht₂, e1, e2]; nlinarith
  obtain ⟨Cst, hCst0, hD⟩ := hDer hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI
    hIn hcompat C₀ Rad η hcd hfc t₂ ht₂0 (L : ℝ)
  refine ⟨Cst, hCst0, fun r hr hr1 y hy => ?_⟩
  obtain ⟨⟨-, hysurv⟩, hyR, hfy, hηy⟩ := hy
  obtain ⟨Wm, β, hWo, hWc, hyW, hW0, hβy, hfl', hnc⟩ :=
    hMax R hI0 n x₀ hx₀ hcompat ⟨⟨t₂, hs⟩, y⟩ hyR (by exact ht₂0)
  have hyW' : t₂ ∈ Wm := hyW
  have hβy' : β t₂ = ⟨⟨t₂, hs⟩, y⟩ := hβy
  -- the flow line starts after `t₁`
  have hWt₁ : ∀ t ∈ Wm, t₁ < t := by
    intro t ht
    by_contra hcon
    replace hcon := not_lt.1 hcon
    exact hysurv ⟨Wm, β, hWo, by
      rw [uIcc_of_ge ht₁₂]; exact (Icc_subset_Icc_left hcon).trans (hWc.out ht hyW'),
      hW0, hβy', hfl'⟩
  have hbdd : BddBelow Wm := ⟨t₁, fun t ht => (hWt₁ t ht).le⟩
  obtain ⟨δ, hδ, hη0⟩ := hfc r hr β Wm hfl' hWo hWc ⟨t₂, hyW'⟩ hW0 hbdd hnc
  have hinf : sInf Wm < t₂ := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo t₂ hyW'
    have hm : t₂ - ε / 2 ∈ Wm := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact (csInf_le hbdd hm).trans_lt (by linarith)
  obtain ⟨u, huW, hu⟩ := exists_lt_of_csInf_lt (⟨t₂, hyW'⟩ : Wm.Nonempty)
    (lt_min (lt_add_of_pos_right (sInf Wm) hδ) hinf)
  have hu1 : u < sInf Wm + δ := hu.trans_le (min_le_left _ _)
  have hu2 : u < t₂ := hu.trans_le (min_le_right _ _)
  set k := thm1569CutoffAlong R.flow η r β with hkdef
  have hk01 : ∀ t, k t ∈ Icc (0 : ℝ) 1 := by
    intro t
    simp only [hkdef, thm1569CutoffAlong]
    split_ifs with hb
    · exact (hcd.2.2 r hr).1 _
    · exact ⟨le_rfl, zero_le_one⟩
  have hku : k u = 0 := by
    simp only [hkdef, thm1569CutoffAlong, dite_eq_left (hfl' u huW).2.1]
    exact hη0 u huW hu1
  have hkt₂ : k t₂ = 1 := by
    have hb : β t₂ ∈ R.flow.regularPart := (hfl' t₂ hyW').2.1
    simp only [hkdef, thm1569CutoffAlong, dite_eq_left hb]
    have e : (⟨β t₂, hb⟩ : R.flow.regularPart) = ⟨_, hyR⟩ := Subtype.ext hβy'
    rw [e]
    exact hηy
  have hfβ : ∃ σ ∈ Wm, f (β σ) ≤ (L : ℝ) := ⟨t₂, hyW', by rw [hβy']; exact hfy⟩
  have hDk := hD r hr hr1 Wm β hWo hWc hW0 hfl' hfβ
  have hIccW : Icc u t₂ ⊆ Wm := hWc.out huW hyW'
  have hmain : 1 ≤ Cst / r ^ 2 * volume.real (Ioo u t₂ ∩ k ⁻¹' Ioo 0 1) :=
    one_le_mul_measureReal_of_deriv_bound (h := k) hu2
      (fun t ht => (hDk t (hIccW ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (hDk t (hIccW (Ioo_subset_Icc_self ht))).1)
      (fun t ht => (hDk t (hIccW (Ioo_subset_Icc_self ht))).2 ht.2.le)
      (fun t _ => hk01 t) hku hkt₂
  have hsub : Ioo u t₂ ∩ k ⁻¹' Ioo 0 1 ⊆ Prod.mk y ⁻¹'
      thm1569CutoffGraph R.flow f (γ σ₁) (a * -σ₁) t₁ hs η ((L : ℝ) + 1) r := by
    rintro t ⟨ht, hkt⟩
    have htW : t ∈ Wm := hIccW (Ioo_subset_Icc_self ht)
    have hb : β t ∈ R.flow.regularPart := (hfl' t htW).2.1
    have hkt' : η r ⟨β t, hb⟩ ∈ Ioo (0 : ℝ) 1 := by
      have e : k t = η r ⟨β t, hb⟩ := by simp only [hkdef, thm1569CutoffAlong, dite_eq_left hb]
      rw [← e]
      exact hkt
    exact ⟨hyR, lt_of_le_of_lt hfy (lt_add_one _),
      ⟨(hWt₁ u huW).le.trans ht.1.le, ht.2.le⟩, Wm, β, hWo, hWc.out htW hyW', hW0, hβy',
      hfl', hb, hkt'.1, hkt'.2⟩
  have hfin : volume (Ioo u t₂ ∩ k ⁻¹' Ioo 0 1) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (Cst / r ^ 2 * volume.real (Ioo u t₂ ∩ k ⁻¹' Ioo 0 1)) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (Cst / r ^ 2) * volume (Ioo u t₂ ∩ k ⁻¹' Ioo 0 1) := by
        rw [ENNReal.ofReal_mul (div_nonneg hCst0 (sq_nonneg r)), measureReal_def,
          ENNReal.ofReal_toReal hfin]
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono hsub)

/-! ## `hmass′` -/

/-- **`hmass′` over the flow children, CT-2/3 and the `P*` inclusion.** -/
theorem thm1569BackwardCutoffMass'_of_flowChildren {n Δ : ℕ}
    (hJF : Thm1569FlowMapJointContinuityStatement.{u})
    (hMax : Thm1569MaximalFlowLineStatement.{u})
    (hDer : Thm1569CutoffAlongFlowLineDerivStatement'.{u} E n Δ)
    (hSec : Thm1569CutoffSectionVolumeStatement'.{u} E n Δ)
    (hP : Thm1569PotentialSublevelPStarStatement.{u} E n) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_transportChildren
    (thm1569CutoffFlowLineFTC'_of_children hMax hDer)
    (thm1569CutoffGraphMeasurable'_of_jointFlow hJF) hSec hP


/-- **`hmass′` over the joint flow continuity, the derivative bound, CT-2/3 and `hP`** (maximal
flow lines proved, `thm1569MaximalFlowLine`). -/
theorem thm1569BackwardCutoffMass'_of_flowDeriv {n Δ : ℕ}
    (hJF : Thm1569FlowMapJointContinuityStatement.{u})
    (hDer : Thm1569CutoffAlongFlowLineDerivStatement'.{u} E n Δ)
    (hSec : Thm1569CutoffSectionVolumeStatement'.{u} E n Δ)
    (hP : Thm1569PotentialSublevelPStarStatement.{u} E n) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_flowChildren hJF thm1569MaximalFlowLine hDer hSec hP

end RicciFlow.Bamler.Structure
