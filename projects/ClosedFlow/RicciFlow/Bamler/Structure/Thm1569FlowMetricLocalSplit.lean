/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowBoxForwardMetricLeProof
import RicciFlow.Bamler.Structure.Thm1569FlowC1LocalProof
import RicciFlow.Bamler.Structure.RiemannianVolumeDimZeroProof
import RicciFlow.Bamler.Structure.ConeALEBoxesSweep

/-! # (E1-b-i) one-chart metric scaling of chart flow maps (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). The frozen child (E1-b-i) `Thm1569FlowMetricLocalStatement`
(`Thm1569FlowBoxForwardMetricLeProof.lean`) is closed here
(`thm1569FlowMetricLocal_of_oneChart`) over one named child:

* (E1-b-i-1) `Thm1569FlowMetricOneChartStatement`: around `σ` there are one regular chart `c`
  and `δ > 0` such that for `a, b` within `δ` of `σ` the chart points of `β a`, `β b` in `c`
  exist and are joined by a metric-scaling `C¹` chart flow map from `(c, a)` to `(c, b)` (the
  metric ODE `∂_s(Φ_s^* g_s) = Φ_s^* g_s / s` for the local flow `Φ` of `-∇f` in `c`).

Proved here, with no open children:

* `thm1569FlowMetricChartChange`: at one time `a ∈ J`, two chart points of `β a` are joined by a
  metric-scaling chart flow map (factor `a / a = 1`): the `C¹` map of (E1-a-i)
  `thm1569FlowC1Local` (with `a = b`) agrees near `q₁` with the transition `χ` of `hcompat`
  (injectivity of `c₂`), and `χ` is an isometry of `g_a`;
* the glue: compose chart change at `a`, the one-chart map, chart change at `b`
  (`thm1569FlowMetricTrans`), and transfer the scaling to the given `Ψ` (it agrees with the
  composite near `q₁` by uniqueness of flow lines, `thm1569_flowLine_eqOn`).

Corollaries over (E1-b-i-1): (E1-b), (b-ii) and `hmass′` (Theorem 15.69 backward cutoff mass).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(E1-b-i-1) one chart: metric-scaling chart flow maps between nearby times** (TeX
l.5722–5724 with (15.70), TeX l.5585). Let `β` be a flow line of `∂_𝔱 - ∇f` on an open `J` of
negative times and `σ ∈ J`. There are a regular chart `c` and `δ > 0` such that for all times
`a, b` within `δ` of `σ` (either order), `a, b` are open times of `c`, `β a = c(q_a, a)`,
`β b = c(q_b, b)`, and a `C¹` chart flow map from `(c, a)` to `(c, b)` sends `q_a ↦ q_b` and
scales the metric at `q_a` by `b / a`.

*Why true.* Take `c` at `β σ` with its window (`thm1569_chartWindow`) and the jointly smooth
local flow `Φ` of `X_s = -∇_{g_s} f(·, s)` (`exists_smooth_timeDependent_localFlow_fd`), as in
`thm1569FlowC1Local` with `c₁ = c₂ = c` (so `χ₁ = χ₂ = id`): the map is `Φ((a, ·), b - a)`. For
`V_s = dΦ_{a→s} w` (variational equation `V' = DX_s V`),
`∂_s[g_s(V_s, V_s)] = (∂_s g_s + L_{X_s} g_s)(V_s, V_s)` with `∂_s g = -2 Ric`
(`RegularChart.isRicciFlowOn`) and `L_{-∇f} g = -2∇²f`, so by (15.70) (`Thm1569SolitonEq`,
`τ = -s` as `𝔱(x₀) = 0`) it equals `-2(Ric + ∇²f)(V, V) = g_s(V, V)/s`; hence
`g_s(V_s, V_s)/s` is constant on `[a, b]` and `g_b(V_b, V_b) = (b/a) g_a(w, w)`.
Est. 200–280 lines: (i) variational equation for `dΦ` (~80), (ii) `∂_s g + L_X g` in the chart
via (15.70) (~100), (iii) scalar ODE `(u/s)' = 0` (~30) and assembly. -/
def Thm1569FlowMetricOneChartStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
    Thm1569SolitonEq R.flow n x₀ →
    (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (J : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J → J ⊆ Iio 0 →
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J → ∀ σ ∈ J,
        ∃ (c : R.flow.RegularChart) (δ : ℝ), 0 < δ ∧
          ∀ a b : ℝ, |a - σ| < δ → |b - σ| < δ →
            ∃ (ha : a ∈ c.openTimes) (hb : b ∈ c.openTimes) (qa qb : c.Carrier),
              c.toSpaceTime (qa, ⟨a, ha.1⟩) = β a ∧ c.toSpaceTime (qb, ⟨b, hb.1⟩) = β b ∧
              Thm1569FlowMetricBetween R n x₀ c a ha c b hb qa qb

/-- **Chart change at one time is a metric-scaling chart flow map** (factor `a / a = 1`).
Two chart points of `β a`, `a ∈ J`, are joined by the `C¹` map of (E1-a-i) with `a = b`; it agrees
near `q₁` with the transition `χ` of `hcompat` (both land on `c₁(q, a)`, `c₂` injective), and `χ`
pulls `g_a` back to `g_a`. -/
theorem thm1569FlowMetricChartChange {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {J : Set ℝ} {β : ℝ → R.flow.SpaceTime} (hJo : IsOpen J) (hJ0 : J ⊆ Iio 0)
    (hfl : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J) {a : ℝ} (haJ : a ∈ J)
    {c₁ : R.flow.RegularChart} (ha₁ : a ∈ c₁.openTimes) {c₂ : R.flow.RegularChart}
    (ha₂ : a ∈ c₂.openTimes) {q₁ : c₁.Carrier} {q₂ : c₂.Carrier}
    (hq₁ : c₁.toSpaceTime (q₁, ⟨a, ha₁.1⟩) = β a) (hq₂ : c₂.toSpaceTime (q₂, ⟨a, ha₂.1⟩) = β a) :
    Thm1569FlowMetricBetween R n x₀ c₁ a ha₁ c₂ a ha₂ q₁ q₂ := by
  have ha0 : a < 0 := hJ0 haJ
  obtain ⟨δ, hδ, hloc⟩ := thm1569FlowC1Local R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl a haJ
  have h0 : |a - a| < δ := by rw [sub_self, abs_zero]; exact hδ
  obtain ⟨O, Ψ, hO, hqO, hΨq, hs, hf⟩ := hloc a a h0 h0 c₁ ha₁ q₁ c₂ ha₂ q₂ hq₁ hq₂
  obtain ⟨χ, U, J', hU, hq₁U, hχq, hJ', -, -, -, hiso, htr⟩ :=
    hcompat c₁ c₂ (q₁, ⟨a, ha₁⟩) (q₂, ⟨a, ha₂⟩) (Subtype.ext (hq₁.trans hq₂.symm))
  have haJ' : a ∈ J' := by
    have h : J' ∈ 𝓝 a := by
      rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT ha0)]; exact hJ'
    exact mem_of_mem_nhds h
  let χ' : c₁.Carrier → c₂.Carrier := χ
  let U' : Set c₁.Carrier := U
  have hU' : IsOpen U' := hU
  have hev : Ψ =ᶠ[𝓝 q₁] χ' := by
    filter_upwards [hO.mem_nhds hqO, hU'.mem_nhds hq₁U] with q h1 h2
    obtain ⟨l, k, γ, -, -, hγa, hγb, -⟩ := hf q h1
    have e : c₂.toSpaceTime (Ψ q, ⟨a, ha₂.1⟩) = c₂.toSpaceTime (χ' q, ⟨a, ha₂.1⟩) :=
      hγb.symm.trans (hγa.trans (congrArg Subtype.val (htr q h2 a ha₁ ha₂ haJ')))
    exact congrArg Prod.fst (c₂.injective_toSpaceTime e)
  refine ⟨O, Ψ, hO, hqO, hΨq, hs, hf, fun w => ?_⟩
  have hgen : ∀ (y : c₂.Carrier) (L : TangentSpace (𝓡 c₁.dim) q₁ →L[ℝ] TangentSpace (𝓡 c₂.dim) y),
      χ' q₁ = y → HEq (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) χ' q₁) L →
      (c₂.metric a).inner y (L w) (L w) = (c₁.metric a).inner q₁ w w := by
    rintro y L rfl hL
    obtain rfl := eq_of_heq hL
    exact hiso a haJ' q₁ hq₁U w w
  rw [div_self ha0.ne, one_mul]
  exact hgen (Ψ q₁) (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ q₁) (by rw [hΨq]; exact hχq)
    (heq_of_eq hev.mfderiv_eq.symm)

/-- **(E1-b-i) over (E1-b-i-1).** For `a, b` near `σ`, compose the chart change at `a`
(`c₁ → c`), the one-chart map of (E1-b-i-1) and the chart change at `b` (`c → c₂`, onto
`c₂(Ψ q₁, b) = β b`, by uniqueness of flow lines); the composite scales the metric at `q₁` by
`(a/a)(b/a)(b/b) = b/a` and agrees with the given `Ψ` near `q₁` (uniqueness of flow lines and
injectivity of `c₂`), so `dΨ_{q₁}` is its derivative. -/
theorem thm1569FlowMetricLocal_of_oneChart (hC : Thm1569FlowMetricOneChartStatement.{u}) :
    Thm1569FlowMetricLocalStatement.{u} := by
  intro R hT n x₀ hx₀ hsol hcompat J β hJo hJ0 hfl σ hσ
  obtain ⟨c, δ₁, hδ₁, hone⟩ := hC R hT n x₀ hx₀ hsol hcompat J β hJo hJ0 hfl σ hσ
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.1 hJo σ hσ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro a b ha hb c₁ ha₁ q₁ c₂ hb₂ O Ψ hO hq₁ hs hf hβa w
  have hmem : ∀ τ, |τ - σ| < min δ₁ δ₂ → τ ∈ Metric.ball σ δ₂ := fun τ h => by
    rw [Metric.mem_ball, Real.dist_eq]; exact h.trans_le (min_le_right _ _)
  have huJ : uIcc a b ⊆ J := by
    refine Subset.trans ?_ hball
    rw [Real.ball_eq_Ioo]
    rw [Real.ball_eq_Ioo] at hmem
    exact ordConnected_Ioo.uIcc_subset (hmem a ha) (hmem b hb)
  have haJ : a ∈ J := huJ left_mem_uIcc
  have hbJ : b ∈ J := huJ right_mem_uIcc
  obtain ⟨hac, hbc, qa, qb, hqa, hqb, hab⟩ :=
    hone a b (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _))
  -- the given flow line through `q₁` reaches `β b` at `c₂(Ψ q₁, b)`
  obtain ⟨l, k, γ, hsub, hneg, hγa, hγb, hγfl⟩ := hf q₁ hq₁
  have e := thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter hJo) (fun τ hτ => hneg hτ.1)
    (hγfl.mono inter_subset_left) (hfl.mono inter_subset_right) isPreconnected_uIcc
    (subset_inter hsub huJ) (σ₀ := a) left_mem_uIcc (hγa.trans hβa)
  have hΨb : c₂.toSpaceTime (Ψ q₁, ⟨b, hb₂.1⟩) = β b := hγb.symm.trans (e right_mem_uIcc)
  -- the composite metric-scaling chart flow map
  have href : Thm1569FlowMetricBetween R n x₀ c₁ a ha₁ c₂ b hb₂ q₁ (Ψ q₁) :=
    thm1569FlowMetricTrans hT hx₀
      (thm1569FlowMetricTrans hT hx₀
        (thm1569FlowMetricChartChange hT hx₀ hcompat hJo hJ0 hfl haJ ha₁ hac hβa hqa) hab)
      (thm1569FlowMetricChartChange hT hx₀ hcompat hJo hJ0 hfl hbJ hbc hb₂ hqb hΨb)
  obtain ⟨O', Ψ', hO', hqO', hΨ'q, -, hf', hm'⟩ := href
  -- `Ψ = Ψ'` near `q₁`
  have hev : Ψ =ᶠ[𝓝 q₁] Ψ' := by
    filter_upwards [hO.mem_nhds hq₁, hO'.mem_nhds hqO'] with q h1 h2
    obtain ⟨l₁, k₁, γ₁, hsub₁, hneg₁, hγ₁a, hγ₁b, hfl₁⟩ := hf q h1
    obtain ⟨l₂, k₂, γ₂, hsub₂, -, hγ₂a, hγ₂b, hfl₂⟩ := hf' q h2
    have e' := thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter isOpen_Ioo)
      (fun τ hτ => hneg₁ hτ.1) (hfl₁.mono inter_subset_left) (hfl₂.mono inter_subset_right)
      isPreconnected_uIcc (subset_inter hsub₁ hsub₂) (σ₀ := a) left_mem_uIcc
      (hγ₁a.trans hγ₂a.symm)
    have e₂ := e' right_mem_uIcc
    rw [hγ₁b, hγ₂b] at e₂
    exact congrArg Prod.fst (c₂.injective_toSpaceTime e₂)
  -- transport the scaling of `Ψ'` at `q₁` to `Ψ` (dependent tangent spaces: generalize the base)
  have hgen : ∀ (y : c₂.Carrier) (L : TangentSpace (𝓡 c₁.dim) q₁ →L[ℝ] TangentSpace (𝓡 c₂.dim) y),
      Ψ' q₁ = y → HEq (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ' q₁) L →
      (c₂.metric b).inner y (L w) (L w) = b / a * (c₁.metric a).inner q₁ w w := by
    rintro y L rfl hL
    obtain rfl := eq_of_heq hL
    exact hm' w
  exact hgen (Ψ q₁) (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) Ψ q₁) hΨ'q
    (heq_of_eq hev.mfderiv_eq.symm)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(E1-b) over (E1-b-i-1)**: `thm1569FlowBoxForwardMetricLe'_of_children` with (E1-a-i)
`thm1569FlowC1Local` and (E1-b-i) from `thm1569FlowMetricLocal_of_oneChart`. -/
theorem thm1569FlowBoxForwardMetricLe'_of_oneChart {n Δ : ℕ}
    (hC : Thm1569FlowMetricOneChartStatement.{u}) :
    Thm1569FlowBoxForwardMetricLeStatement'.{u} E n Δ :=
  thm1569FlowBoxForwardMetricLe'_of_children E thm1569FlowC1Local
    (thm1569FlowMetricLocal_of_oneChart hC)

variable (E) in
/-- **(b-ii) volume over (E1-b-i-1)**: J297's `thm1569FlowBoxVolume'_of_localFlowChildren` with
(E1-a-i) `thm1569FlowC1Local`, (E2) `riemannianEDistLocallyNonexpandingOfMetricLe` and (b-ii-3)
`riemannianVolumeLeImageOfLocallyExpanding`. -/
theorem thm1569FlowBoxVolume'_of_oneChart {n Δ : ℕ}
    (hC : Thm1569FlowMetricOneChartStatement.{u}) :
    Thm1569FlowBoxVolumeStatement'.{u} E n Δ :=
  thm1569FlowBoxVolume'_of_localFlowChildren E thm1569FlowC1Local
    (thm1569FlowMetricLocal_of_oneChart hC) riemannianEDistLocallyNonexpandingOfMetricLe
    riemannianVolumeLeImageOfLocallyExpanding

/-- **`hmass′` (Theorem 15.69 backward cutoff mass) over (E1-b-i-1) alone**:
`thm1569BackwardCutoffMass'_coneALE` with (E1-b) from `thm1569FlowBoxForwardMetricLe'_of_oneChart`
and (E2) `riemannianEDistLocallyNonexpandingOfMetricLe`. -/
theorem thm1569BackwardCutoffMass'_of_oneChart {n Δ : ℕ}
    (hC : Thm1569FlowMetricOneChartStatement.{u}) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_coneALE (thm1569FlowBoxForwardMetricLe'_of_oneChart E hC)
    riemannianEDistLocallyNonexpandingOfMetricLe

end RicciFlow.Bamler.Structure
