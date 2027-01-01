/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowBoxForwardFlowC1Proof

/-! # (E1-b) a `C¹` forward flow map contracts the metric (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). (E1-b) `Thm1569FlowBoxForwardMetricLeStatement'`
(`Thm1569FlowBoxForwardContractionProof.lean`) is closed here
(`thm1569FlowBoxForwardMetricLe'_of_children`) over two named children:

* (E1-a-i) `Thm1569FlowC1LocalStatement` (`Thm1569FlowBoxForwardFlowC1Proof.lean`, already a
  node of (E1-a)): `C¹` chart flow maps exist between chart points of a flow line at nearby
  times;
* (E1-b-i) `Thm1569FlowMetricLocalStatement` (new, here): such a map between nearby times
  scales the metric at its base point by `b / a`, `g_b(dΨ w, dΨ w) = (b/a) g_a(w, w)` (the
  one-chart metric ODE `∂_s(Φ_s^* g_s) = Φ_s^* g_s / s`).

Proved here: the relation `Thm1569FlowMetricBetween` (a `C¹` chart flow map with the scaling at
the base point), its composition `thm1569FlowMetricTrans` (via J283's `thm1569FlowC1Trans`
pointwise and the chain rule), the continuity method along `[t, t₂]` (as in
`thm1569FlowBoxForwardFlowC1'_of_children`), and the comparison with the given `Ψ`: two chart
flow maps from `t` to `t₂` agree near `q` (uniqueness of flow lines, injectivity of the chart),
so they have the same derivative at `q`, and `t₂ / t ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A `C¹` chart flow map from `(c₁, a)` to `(c₂, b)` sending `q₁ ↦ q₂` that scales the metric at
`q₁` by `b / a`**: the data of `Thm1569FlowC1Between` together with
`g_b(dΨ_{q₁} w, dΨ_{q₁} w) = (b/a) g_a(w, w)` for `w ∈ T_{q₁} M'_{c₁}`. -/
def Thm1569FlowMetricBetween (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ)
    (x₀ : R.flow.SpaceTime) (c₁ : R.flow.RegularChart) (a : ℝ) (ha : a ∈ c₁.openTimes)
    (c₂ : R.flow.RegularChart) (b : ℝ) (hb : b ∈ c₂.openTimes) (q₁ : c₁.Carrier)
    (q₂ : c₂.Carrier) : Prop :=
  ∃ (O : Set c₁.Carrier) (Ψ : c₁.Carrier → c₂.Carrier), IsOpen O ∧ q₁ ∈ O ∧ Ψ q₁ = q₂ ∧
    ContMDiffOn (𝓡 c₁.dim) (𝓡 c₂.dim) 1 Ψ O ∧
    (∀ q ∈ O, ∃ (l h : ℝ) (γ : ℝ → R.flow.SpaceTime), uIcc a b ⊆ Ioo l h ∧ Ioo l h ⊆ Iio 0 ∧
      γ a = c₁.toSpaceTime (q, ⟨a, ha.1⟩) ∧ γ b = c₂.toSpaceTime (Ψ q, ⟨b, hb.1⟩) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (Ioo l h)) ∧
    ∀ w : TangentSpace (𝓡 c₁.dim) q₁,
      (c₂.metric b).inner (Ψ q₁) (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ q₁ w)
          (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ q₁ w) =
        b / a * (c₁.metric a).inner q₁ w w

/-- **(E1-b-i) one-chart metric scaling of a `C¹` chart flow map between nearby times** (TeX
l.5722–5724 with (15.70), TeX l.5585). Let `β` be a flow line of `∂_𝔱 - ∇f` on an open `J` of
negative times and `σ ∈ J`. There is `δ > 0` such that for all times `a, b` within `δ` of `σ`
(either order), all regular charts `c₁ ∋ a`, `c₂ ∋ b`, every chart point `c₁(q₁, a) = β a` and
every map `Ψ : M'_{c₁} → M'_{c₂}`, `C¹` on an open `O ∋ q₁`, such that each `c₁(q, a)`, `q ∈ O`,
lies on a flow line through `c₂(Ψ q, b)` (on an open interval `⊇ [a, b]` of negative times),
`g_b(dΨ_{q₁} w, dΨ_{q₁} w) = (b/a) g_a(w, w)` for `w ∈ T_{q₁} M'_{c₁}`.

*Why true.* Take a regular chart `c` at `β σ` with its window (`thm1569_chartWindow`); the field
`X_s = -∇_{g_s} f(·, s)` is jointly smooth there (`thm1569_negGradient_contMDiffOn`, the metric
is jointly smooth by `IsRicciFlowOn.locallySmooth`), with jointly smooth local flow `Φ_{a→s}`
(`exists_smooth_timeDependent_localFlow_fd`). For `δ` small, near `q₁` the map `Ψ` equals
`χ₂ ∘ Φ_{a→b} ∘ χ₁` (uniqueness of flow lines `thm1569_flowLine_eqOn`, injectivity of `c₂`),
with `χ₁, χ₂` the chart transitions at `a`, `b`, which are isometries of `g_s` for all nearby `s`
(`hcompat`, `SpacetimeChart.Compatible`). For `V_s = dΦ_{a→s} w` (variational equation
`V' = DX_s V`), `∂_s[g_s(V_s, V_s)] = (∂_s g_s + L_{X_s} g_s)(V_s, V_s)` with `∂_s g = -2 Ric`
(`RegularChart.isRicciFlowOn`) and `L_{-∇f} g = -2∇²f`, so by (15.70)
(`Thm1569SolitonEq`, `τ = -s` as `𝔱(x₀) = 0`) it equals `-2(Ric + ∇²f)(V, V) = g_s(V, V)/s`;
hence `g_s(V_s, V_s)/s` is constant and `g_b(V_b, V_b) = (b/a) g_a(w, w)`. Est. 200–300 lines
(coordinate computation of `∂_s g + L_X g` ~120, ODE + chart transitions ~100); split into the
coordinate identity and the scalar ODE if needed. -/
def Thm1569FlowMetricLocalStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
    Thm1569SolitonEq R.flow n x₀ →
    (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (J : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J → J ⊆ Iio 0 →
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J → ∀ σ ∈ J, ∃ δ > (0 : ℝ),
        ∀ a b : ℝ, |a - σ| < δ → |b - σ| < δ →
          ∀ (c₁ : R.flow.RegularChart) (ha : a ∈ c₁.openTimes) (q₁ : c₁.Carrier)
            (c₂ : R.flow.RegularChart) (hb : b ∈ c₂.openTimes)
            (O : Set c₁.Carrier) (Ψ : c₁.Carrier → c₂.Carrier), IsOpen O → q₁ ∈ O →
            ContMDiffOn (𝓡 c₁.dim) (𝓡 c₂.dim) 1 Ψ O →
            (∀ q ∈ O, ∃ (l h : ℝ) (γ : ℝ → R.flow.SpaceTime), uIcc a b ⊆ Ioo l h ∧
              Ioo l h ⊆ Iio 0 ∧ γ a = c₁.toSpaceTime (q, ⟨a, ha.1⟩) ∧
              γ b = c₂.toSpaceTime (Ψ q, ⟨b, hb.1⟩) ∧
              Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (Ioo l h)) →
            c₁.toSpaceTime (q₁, ⟨a, ha.1⟩) = β a →
            ∀ w : TangentSpace (𝓡 c₁.dim) q₁,
              (c₂.metric b).inner (Ψ q₁) (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ q₁ w)
                  (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ q₁ w) =
                b / a * (c₁.metric a).inner q₁ w w

/-- **Metric-scaling chart flow maps compose.** The composite of J283's
`thm1569FlowC1Trans` is `Ψ₂ ∘ Ψ₁`; its flow lines come pointwise from `thm1569FlowC1Trans`, and
the chain rule gives the factor `(d/b)(b/a) = d/a` at `q₁` (`b < 0`). -/
theorem thm1569FlowMetricTrans {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hT : R.times = Iic 0)
    {n : ℕ} {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    {c₁ : R.flow.RegularChart} {a : ℝ} {ha : a ∈ c₁.openTimes} {c₂ : R.flow.RegularChart}
    {b : ℝ} {hb : b ∈ c₂.openTimes} {c₃ : R.flow.RegularChart} {d : ℝ}
    {hd : d ∈ c₃.openTimes} {q₁ : c₁.Carrier} {q₂ : c₂.Carrier} {q₃ : c₃.Carrier}
    (h₁ : Thm1569FlowMetricBetween R n x₀ c₁ a ha c₂ b hb q₁ q₂)
    (h₂ : Thm1569FlowMetricBetween R n x₀ c₂ b hb c₃ d hd q₂ q₃) :
    Thm1569FlowMetricBetween R n x₀ c₁ a ha c₃ d hd q₁ q₃ := by
  obtain ⟨O₁, Ψ₁, hO₁, hq₁, rfl, hs₁, hf₁, hm₁⟩ := h₁
  obtain ⟨O₂, Ψ₂, hO₂, hq₂, rfl, hs₂, hf₂, hm₂⟩ := h₂
  refine ⟨O₁ ∩ Ψ₁ ⁻¹' O₂, Ψ₂ ∘ Ψ₁, hs₁.continuousOn.isOpen_inter_preimage hO₁ hO₂,
    ⟨hq₁, hq₂⟩, rfl, hs₂.comp (hs₁.mono inter_subset_left) (fun q hq => hq.2),
    fun q hq => ?_, fun w => ?_⟩
  · have e₁ : Thm1569FlowC1Between R n x₀ c₁ a ha c₂ b hb q (Ψ₁ q) :=
      ⟨O₁, Ψ₁, hO₁, hq.1, rfl, hs₁, hf₁⟩
    have e₂ : Thm1569FlowC1Between R n x₀ c₂ b hb c₃ d hd (Ψ₁ q) (Ψ₂ (Ψ₁ q)) :=
      ⟨O₂, Ψ₂, hO₂, hq.2, rfl, hs₂, hf₂⟩
    obtain ⟨O₃, Ψ₃, -, hqO₃, hΨ₃, -, hf₃⟩ :=
      thm1569FlowC1Trans R hT n x₀ hx₀ c₁ a ha c₂ b hb c₃ d hd q (Ψ₁ q) (Ψ₂ (Ψ₁ q)) e₁ e₂
    obtain ⟨l, k, γ, hsub, hneg, hγa, hγd, hfl⟩ := hf₃ q hqO₃
    exact ⟨l, k, γ, hsub, hneg, hγa, by rw [hγd, hΨ₃]; rfl, hfl⟩
  · have hb0 : b < 0 := by
      obtain ⟨l, k, -, hsub, hneg, -⟩ := hf₁ q₁ hq₁
      exact hneg (hsub right_mem_uIcc)
    have hd₁ : MDifferentiableAt (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ₁ q₁ :=
      (hs₁.contMDiffAt (hO₁.mem_nhds hq₁)).mdifferentiableAt one_ne_zero
    have hd₂ : MDifferentiableAt (𝓡 c₂.dim) (𝓡 c₃.dim) Ψ₂ (Ψ₁ q₁) :=
      (hs₂.contMDiffAt (hO₂.mem_nhds hq₂)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp_apply (x := q₁) hd₂ hd₁ w, Function.comp_apply, hm₂, hm₁, ← mul_assoc,
      div_mul_div_cancel₀ hb0.ne]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(E1-b) over (E1-a-i) and (E1-b-i).** Along the flow line `β` from `c'(q, t)` to
`c(Ψ q, t₂)`, every chart point of `β s` is reached from `(c', q, t)` by a metric-scaling `C¹`
chart flow map (continuity method on `[t, t₂]`, with (E1-a-i) + (E1-b-i) locally and
`thm1569FlowMetricTrans`). At `(c, Ψ q, t₂)` this map `Ψ'` agrees with `Ψ` near `q` (uniqueness of
flow lines and injectivity of `c`), so `dΨ_q = dΨ'_q`, and `g_{t₂}(dΨ w, dΨ w) =
(t₂/t) g_t(w, w) ≤ g_t(w, w)` as `t ≤ t₂ < 0`. -/
theorem thm1569FlowBoxForwardMetricLe'_of_children {n Δ : ℕ}
    (hL : Thm1569FlowC1LocalStatement.{u}) (hM : Thm1569FlowMetricLocalStatement.{u}) :
    Thm1569FlowBoxForwardMetricLeStatement'.{u} E n Δ := by
  intro _ _ _ _ _ _ _ _ R _ hZ _ x₀ hx₀ _ _ hsol _ _ hcompat t t₂ htt ht₂ c h₂ c' h₁ _ _ _ _ _
    O Ψ hOo hΨs hΨfl q hq w
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨J, β, hJo, hJc, hJ0, hβt₂, hβt, hfl⟩ := hΨfl q hq
  let P : ℝ → Prop := fun s => ∀ (c₂ : R.flow.RegularChart) (hb : s ∈ c₂.openTimes)
    (q₂ : c₂.Carrier), c₂.toSpaceTime (q₂, ⟨s, hb.1⟩) = β s →
      Thm1569FlowMetricBetween R n x₀ c' t h₁ c₂ s hb q q₂
  -- every point of the flow line has a chart point at an open chart time
  have hchart : ∀ s ∈ J, ∃ (c₁ : R.flow.RegularChart) (ha : s ∈ c₁.openTimes)
      (q₁ : c₁.Carrier), c₁.toSpaceTime (q₁, ⟨s, ha.1⟩) = β s := by
    intro s hs
    obtain ⟨hst, hr, -⟩ := hfl s hs
    obtain ⟨c₁, hcN, ⟨p, σ⟩, hp⟩ := hr
    have hσ : (σ : ℝ) = s := by rw [← hst, ← hp]; rfl
    have ha : s ∈ c₁.openTimes := ⟨by rw [← hσ]; exact σ.2, by rw [← hst]; exact hcN⟩
    refine ⟨c₁, ha, p, ?_⟩
    have e : (⟨s, ha.1⟩ : c₁.times) = σ := Subtype.ext hσ.symm
    rw [e]
    exact hp
  -- (E1-a-i) + (E1-b-i): metric-scaling chart flow maps between nearby times
  have hLM : ∀ σ ∈ J, ∃ δ > (0 : ℝ), ∀ a b : ℝ, |a - σ| < δ → |b - σ| < δ →
      ∀ (c₁ : R.flow.RegularChart) (ha : a ∈ c₁.openTimes) (q₁ : c₁.Carrier)
        (c₂ : R.flow.RegularChart) (hb : b ∈ c₂.openTimes) (q₂ : c₂.Carrier),
        c₁.toSpaceTime (q₁, ⟨a, ha.1⟩) = β a → c₂.toSpaceTime (q₂, ⟨b, hb.1⟩) = β b →
        Thm1569FlowMetricBetween R n x₀ c₁ a ha c₂ b hb q₁ q₂ := by
    intro σ hσ
    obtain ⟨δ₁, hδ₁, hloc⟩ := hL R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl σ hσ
    obtain ⟨δ₂, hδ₂, hmet⟩ := hM R hT n x₀ hx₀ hsol hcompat J β hJo hJ0 hfl σ hσ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a b h1 h2 c₁ ha q₁ c₂ hb q₂ hq₁ hq₂ => ?_⟩
    obtain ⟨O₁, Ψ₁, hO₁, hqO₁, hΨ₁, hs₁, hf₁⟩ :=
      hloc a b (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _)) c₁ ha q₁ c₂ hb
        q₂ hq₁ hq₂
    exact ⟨O₁, Ψ₁, hO₁, hqO₁, hΨ₁, hs₁, hf₁,
      hmet a b (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) c₁ ha q₁ c₂ hb
        O₁ Ψ₁ hO₁ hqO₁ hs₁ hf₁ hq₁⟩
  have hstep : ∀ s ∈ Icc t t₂, ∃ δ > (0 : ℝ), ∀ s₁ ∈ Icc t t₂, ∀ s₂ ∈ Icc t t₂,
      |s₁ - s| < δ → |s₂ - s| < δ → P s₁ → P s₂ := by
    intro s hs
    obtain ⟨δ, hδ, hloc⟩ := hLM s (hJc hs)
    refine ⟨δ, hδ, fun s₁ hs₁ s₂ _ h1 h2 hP c₂ hb q₂ hq₂ => ?_⟩
    obtain ⟨c₁, ha, q₁, hq₁⟩ := hchart s₁ (hJc hs₁)
    exact thm1569FlowMetricTrans hT hx₀ (hP c₁ ha q₁ hq₁)
      (hloc s₁ s₂ h1 h2 c₁ ha q₁ c₂ hb q₂ hq₁ hq₂)
  have hbase : P t := by
    intro c₂ hb q₂ hq₂
    obtain ⟨δ, hδ, hloc⟩ := hLM t (hJc ⟨le_rfl, htt⟩)
    have h0 : |t - t| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact hloc t t h0 h0 c' h₁ q c₂ hb q₂ hβt.symm hq₂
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
  obtain ⟨O', Ψ', hO', hqO', hΨ'q, -, hf', hm'⟩ := hall c h₂ (Ψ q) hβt₂.symm
  -- `Ψ = Ψ'` near `q`
  have hev : Ψ =ᶠ[𝓝 q] Ψ' := by
    filter_upwards [hOo.mem_nhds hq, hO'.mem_nhds hqO'] with q' h1 h2
    obtain ⟨J₁, β₁, hJ₁o, hJ₁c, hJ₁0, hβ₁t₂, hβ₁t, hfl₁⟩ := hΨfl q' h1
    obtain ⟨l, k, γ, hsub, -, hγt, hγt₂, hγfl⟩ := hf' q' h2
    have hC : Icc t t₂ ⊆ J₁ ∩ Ioo l k :=
      subset_inter hJ₁c (by rw [← uIcc_of_le htt]; exact hsub)
    have e := thm1569_flowLine_eqOn hT hx₀ (hJ₁o.inter isOpen_Ioo)
      (fun σ hσ => hJ₁0 hσ.1) (fun σ hσ => hfl₁ σ hσ.1) (fun σ hσ => hγfl σ hσ.2)
      isPreconnected_Icc hC (σ₀ := t) ⟨le_rfl, htt⟩ (hβ₁t.trans hγt.symm)
    have e₂ := e ⟨htt, le_rfl⟩
    rw [hβ₁t₂, hγt₂] at e₂
    exact congrArg Prod.fst (c.injective_toSpaceTime e₂)
  have hle : t₂ / t ≤ 1 := (div_le_one_of_neg (htt.trans_lt ht₂)).2 htt
  -- transport the scaling of `Ψ'` at `q` to `Ψ` (dependent tangent spaces: generalize the base)
  have hgen : ∀ (y : c.Carrier) (L : TangentSpace (𝓡 c'.dim) q →L[ℝ] TangentSpace (𝓡 c.dim) y),
      Ψ' q = y → HEq (mfderiv (𝓡 c'.dim) (𝓡 c.dim) Ψ' q) L →
      (c.metric t₂).inner y (L w) (L w) = t₂ / t * (c'.metric t).inner q w w := by
    rintro y L rfl hL
    obtain rfl := eq_of_heq hL
    exact hm' w
  rw [hgen (Ψ q) (mfderiv (𝓡 c'.dim) (𝓡 c.dim) Ψ q) hΨ'q (heq_of_eq hev.mfderiv_eq.symm)]
  exact mul_le_of_le_one_left (metric_inner_self_nonneg _ _ _) hle

variable (E) in
/-- **(E1) over (E1-a-i) and (E1-b-i)**: J281's glue with (E1-a) from J283's
`thm1569FlowBoxForwardFlowC1'_of_local` and (E1-b) from
`thm1569FlowBoxForwardMetricLe'_of_children`. -/
theorem thm1569FlowBoxForwardContraction'_of_local {n Δ : ℕ}
    (hL : Thm1569FlowC1LocalStatement.{u}) (hM : Thm1569FlowMetricLocalStatement.{u}) :
    Thm1569FlowBoxForwardContractionStatement'.{u} E n Δ :=
  thm1569FlowBoxForwardContraction'_of_children (thm1569FlowBoxForwardFlowC1'_of_local E hL)
    (thm1569FlowBoxForwardMetricLe'_of_children E hL hM)

variable (E) in
/-- **(b-ii) volume over (E1-a-i), (E1-b-i), (E2) and (b-ii-3).** -/
theorem thm1569FlowBoxVolume'_of_localFlowChildren {n Δ : ℕ}
    (hL : Thm1569FlowC1LocalStatement.{u}) (hM : Thm1569FlowMetricLocalStatement.{u})
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{u})
    (hCoV : RiemannianVolumeLeImageOfLocallyExpandingStatement.{u}) :
    Thm1569FlowBoxVolumeStatement'.{u} E n Δ :=
  thm1569FlowBoxVolume'_of_flowChildren (thm1569FlowBoxForwardFlowC1'_of_local E hL)
    (thm1569FlowBoxForwardMetricLe'_of_children E hL hM) hE2 hCoV

end RicciFlow.Bamler.Structure
