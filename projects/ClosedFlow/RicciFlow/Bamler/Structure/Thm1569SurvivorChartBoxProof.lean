/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorVolumeLocalProof
import RicciFlow.Bamler.Structure.Thm1569FlowBoxForwardMetricLeProved

/-! # Theorem 15.69, (L-1): the survivor flow map in a chart flow box, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724,
"again as in the proof of Theorem 15.60"), with (15.70) (TeX l.5585).

Target: (L-1) `Thm1569SurvivorChartBoxStatement'` (`Thm1569SurvivorVolumeLocalProof.lean`),
PROVED here as `thm1569SurvivorChartBox'`, with no open children. The glue
`thm1569SurvivorChartBox'_of_children` uses two children, stated for a general pair `R` with
times `(-∞, 0]`, compatible regular charts and a pinned survivor flow map `e`:

* (L-1a) `Thm1569SurvivorChartFlowBoxStatement` (PROVED here, `thm1569SurvivorChartFlowBox`):
  every survivor `y` has charts `c ∋ s₁`, `c' ∋ s₂`, an open `V`, `Φ` and an open `O ∋ y` with
  `O ⊆ c_{s₁}(V)` and `e(c_{s₁} p) = c'_{s₂}(Φ p)` for `p ∈ V`. No flow box is needed: the
  survivors are open (`thm1569_isOpen_survivors`), `e` is continuous
  (`thm1569_survivorFlow_continuous`), and `Φ = pr₁ ∘ (c')⁻¹ ∘ e ∘ c_{s₁}`; this works for both
  orders of `s₁`, `s₂`.
* (L-1b) `Thm1569SurvivorChartMetricStatement` (PROVED here,
  `thm1569SurvivorChartMetric_of_between thm1569FlowMetricBetweenAlong`): on such a box, `Φ` is
  differentiable at every `p ∈ V` with `g'_{s₂}(dΦ v, dΦ w) = (s₂/s₁) g_{s₁}(v, w)`. Its input
  (L-1b-i) `thm1569FlowMetricBetweenAlong` is the continuity method of J297 along `[s₁, s₂]`
  (either order) over the proved J547 chain; then `Φ` agrees near `p` with the metric-scaling
  `C¹` map (pinning, injectivity of `c'`) and the quadratic identity is polarized.

The glue reads the chart dimensions from `thm1569_regularChart_dim_eq` and rewrites
`s₂/s₁ = (a(-σ₂))/(a(-σ₁))` from `𝔱(γ σ) = σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(L-1a) The survivor flow map read in two charts.** Let `R` have times `(-∞, 0]` and
compatible regular charts, `𝔱(x₀) = 0`, and let `e : S₁ → X_{s₂}` be the pinned flow map of
`∂_𝔱 - ∇f` on the survivors `S₁ ⊆ X_{s₁}` until `s₂` (every flow line through `y` at `s₁`, on an
open set of negative times containing `[s₁, s₂]` or `[s₂, s₁]`, passes through `e y` at `s₂`).
Then every `y ∈ S₁` has regular charts `c ∋ s₁`, `c' ∋ s₂` (open chart times), an open
`V ⊆ M'_c`, a map `Φ : M'_c → M'_{c'}` and an open `O ∋ y` of the slice with `O ⊆ c_{s₁}(V)`,
such that for `p ∈ V`, `c_{s₁}(p) ∈ S₁` and `e(c_{s₁} p) = c'_{s₂}(Φ p)`. -/
def Thm1569SurvivorChartFlowBoxStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
    ∀ (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ R.times) (hs₂ : s₂ ∈ R.times)
      (e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ →
        R.flow.Slice ⟨s₂, hs₂⟩),
      (∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂) (J' : Set ℝ)
        (β : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s₁ s₂ ⊆ J' → J' ⊆ Iio 0 →
        β s₁ = ⟨⟨_, hs₁⟩, y⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
        β s₂ = ⟨⟨_, hs₂⟩, e y⟩) →
      ∀ y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂,
        ∃ (c : R.flow.RegularChart) (h₁ : s₁ ∈ c.openTimes) (c' : R.flow.RegularChart)
          (h₂ : s₂ ∈ c'.openTimes) (O : Set (R.flow.Slice ⟨_, hs₁⟩)) (V : Set c.Carrier)
          (Φ : c.Carrier → c'.Carrier),
          IsOpen O ∧ (y : R.flow.Slice ⟨_, hs₁⟩) ∈ O ∧ O ⊆ c.slice ⟨_, h₁.1⟩ '' V ∧ IsOpen V ∧
          ∀ p ∈ V, ∃ hp : c.slice ⟨_, h₁.1⟩ p ∈
              thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂,
            e ⟨_, hp⟩ = c'.slice ⟨_, h₂.1⟩ (Φ p)

/-- **(L-1a) is proved.** `S₁` is open (`thm1569_isOpen_survivors`) and `e` is continuous
(`thm1569_survivorFlow_continuous`). Take `c` through `y` at `s₁` and `c'` through `e y` at `s₂`,
`W ⊆ S₁` the open set of survivors whose image lies in the open range of `c'`,
`V = c_{s₁}⁻¹(W)`, `O = W ∩ range c_{s₁}` (open, `isOpenEmbedding_slice`) and
`Φ = pr₁ ∘ (c')⁻¹ ∘ (s₂, e ·) ∘ c_{s₁}`. -/
theorem thm1569SurvivorChartFlowBox : Thm1569SurvivorChartFlowBoxStatement.{u} := by
  classical
  intro R hT hcompat n x₀ hx₀ s₁ s₂ hs₁ hs₂ e he y
  have hSo : IsOpen (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂) :=
    thm1569_isOpen_survivors hT hx₀ hcompat hs₁
  have hec : Continuous e := thm1569_survivorFlow_continuous hT hx₀ hcompat hs₁ hs₂ e he
  have hacc : ∀ {s : ℝ} (hs : s ∈ R.times), IsLeftAccumulationTime R.times s := fun hs =>
    isLeftAccumulationTime_of_leftOpen (thm1569_ordConnected_times hT)
      (thm1569_exists_lt_times hT) hs
  have hι₂ : Continuous fun z : R.flow.Slice ⟨s₂, hs₂⟩ => (⟨⟨s₂, hs₂⟩, z⟩ : R.flow.SpaceTime) :=
    continuous_sliceInclusion _ _ (hacc hs₂)
  obtain ⟨J', β, hJ'o, hJ', hJ'0, hβs, hfl⟩ := y.2
  have hβ₂ := he y J' β hJ'o hJ' hJ'0 hβs hfl
  have hreg₁ : (⟨⟨s₁, hs₁⟩, y.1⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    rw [← hβs]; exact (hfl s₁ (hJ' left_mem_uIcc)).2.1
  have hreg₂ : (⟨⟨s₂, hs₂⟩, e y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    rw [← hβ₂]; exact (hfl s₂ (hJ' right_mem_uIcc)).2.1
  -- the chart `c` at `y`
  obtain ⟨c, hcN, ⟨p₀, σ⟩, hp₀⟩ := hreg₁
  have hσ : (σ : ℝ) = s₁ := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hp₀
  have h₁ : s₁ ∈ c.openTimes := ⟨by rw [← hσ]; exact σ.2, hcN⟩
  have hσe : σ = ⟨s₁, h₁.1⟩ := Subtype.ext hσ
  subst hσe
  have hy₀ : c.slice ⟨s₁, h₁.1⟩ p₀ = y.1 :=
    (c.eq_slice_of_toSpaceTime_eq (p := (p₀, ⟨s₁, h₁.1⟩)) (t := ⟨s₁, h₁.1⟩) hp₀).2
  -- the chart `c'` at `e y`
  obtain ⟨c', hc'N, ⟨q₀, σ'⟩, hq₀⟩ := hreg₂
  have hσ' : (σ' : ℝ) = s₂ := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq₀
  have h₂ : s₂ ∈ c'.openTimes := ⟨by rw [← hσ']; exact σ'.2, hc'N⟩
  have : Nonempty (c'.Carrier × c'.times) := ⟨(q₀, σ')⟩
  set H := c'.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c'.toSpaceTime with hH
  -- the open set `W ⊆ S₁` and the box
  set W : Set (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂) :=
    (fun z => (⟨⟨s₂, hs₂⟩, e z⟩ : R.flow.SpaceTime)) ⁻¹' range c'.toSpaceTime with hWdef
  have hWo : IsOpen W := (hι₂.comp hec).isOpen_preimage _ c'.isOpen_range_toSpaceTime
  have hWo' : IsOpen (Subtype.val '' W) := hSo.isOpenMap_subtype_val _ hWo
  have hyW : y ∈ W := ⟨_, hq₀⟩
  refine ⟨c, h₁, c', h₂, Subtype.val '' W ∩ range (c.slice ⟨s₁, h₁.1⟩),
    c.slice ⟨s₁, h₁.1⟩ ⁻¹' (Subtype.val '' W),
    fun p => if hp : c.slice ⟨s₁, h₁.1⟩ p ∈
        thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ then
      (H.symm ⟨⟨s₂, hs₂⟩, e ⟨_, hp⟩⟩).1 else q₀,
    hWo'.inter (c.isOpenEmbedding_slice h₁.1 (hacc hs₁)).isOpen_range,
    ⟨⟨y, hyW, rfl⟩, p₀, hy₀⟩, ?_, hWo'.preimage (c.continuous_slice _), fun p hp => ?_⟩
  · rintro z ⟨hzW, p, rfl⟩
    exact ⟨p, hzW, rfl⟩
  · obtain ⟨w, hw, hwp⟩ := hp
    have hpS : c.slice ⟨s₁, h₁.1⟩ p ∈
        thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ := hwp ▸ w.2
    have hwe : w = ⟨_, hpS⟩ := Subtype.ext hwp
    subst hwe
    refine ⟨hpS, ?_⟩
    simp only [dite_eq_left hpS]
    have hr : c'.toSpaceTime (H.symm ⟨⟨s₂, hs₂⟩, e ⟨_, hpS⟩⟩) = ⟨⟨s₂, hs₂⟩, e ⟨_, hpS⟩⟩ :=
      c'.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c'.toSpaceTime hw
    exact (c'.eq_slice_of_toSpaceTime_eq (t := ⟨s₂, h₂.1⟩) hr).2.symm

/-- **(L-1b) The survivor flow map scales the metric by `s₂/s₁`** (TeX l.5722–5724 with (15.70),
TeX l.5585). In the setting of (L-1a), with the soliton identity (15.70) at `x₀`: if `V ⊆ M'_c`
is open and `Φ : M'_c → M'_{c'}` satisfies `c_{s₁}(p) ∈ S₁`, `e(c_{s₁} p) = c'_{s₂}(Φ p)` for
`p ∈ V`, then for `p ∈ V`, `Φ` is differentiable at `p` and
`g'_{s₂}(dΦ_p v, dΦ_p w) = (s₂/s₁) g_{s₁}(v, w)`.

*Why true.* Fix `p ∈ V`; the survivor `c_{s₁}(p)` has a flow line `β` through it, which passes
through `c'(Φ p, s₂)` by pinning. Along `β`, the continuity method on `[s₁, s₂]` (either order)
with the proved local maps of J547 (`thm1569FlowC1Local`, `thm1569FlowMetricLocal_of_oneChart`
over `thm1569FlowMetricOneChart_of_lie ...`) and `thm1569FlowMetricTrans` gives
`Thm1569FlowMetricBetween R n x₀ c s₁ h₁ c' s₂ h₂ p (Φ p)` (the same induction as inside
`thm1569FlowBoxForwardMetricLe'_of_children`, with `uIcc` for `Icc`): a `C¹` map `Ψ` on an open
`O ∋ p`, `Ψ p = Φ p`, carrying `c(q, s₁)` along flow lines to `c'(Ψ q, s₂)`, with
`g'_{s₂}(dΨ w, dΨ w) = (s₂/s₁) g_{s₁}(w, w)`. For `q ∈ V ∩ O` pinning gives
`c'(Ψ q, s₂) = c'(Φ q, s₂)`, so `Φ = Ψ` near `p` (injectivity of `c'`), hence `Φ` is
differentiable at `p` with `dΦ_p = dΨ_p`; polarization turns the quadratic identity into the
bilinear one. *Size.* 120–180 lines; split as (L-1b-i) the continuity method (a standalone
`Thm1569FlowMetricBetween` along any flow line, ~70) and (L-1b-ii) agreement + polarization. -/
def Thm1569SurvivorChartMetricStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → Thm1569SolitonEq R.flow n x₀ →
    ∀ (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ R.times) (hs₂ : s₂ ∈ R.times)
      (e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ →
        R.flow.Slice ⟨s₂, hs₂⟩),
      (∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂) (J' : Set ℝ)
        (β : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s₁ s₂ ⊆ J' → J' ⊆ Iio 0 →
        β s₁ = ⟨⟨_, hs₁⟩, y⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
        β s₂ = ⟨⟨_, hs₂⟩, e y⟩) →
      ∀ (c : R.flow.RegularChart) (h₁ : s₁ ∈ c.openTimes) (c' : R.flow.RegularChart)
        (h₂ : s₂ ∈ c'.openTimes) (V : Set c.Carrier) (Φ : c.Carrier → c'.Carrier), IsOpen V →
        (∀ p ∈ V, ∃ hp : c.slice ⟨_, h₁.1⟩ p ∈
            thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂,
          e ⟨_, hp⟩ = c'.slice ⟨_, h₂.1⟩ (Φ p)) →
        ∀ p ∈ V, MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) Φ p ∧
          ∀ v w : TangentSpace (𝓡 c.dim) p,
            (c'.metric s₂).inner (Φ p) (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ p v)
                (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ p w) =
              s₂ / s₁ * (c.metric s₁).inner p v w

/-- **(L-1b-i) Metric-scaling chart flow maps along a whole flow line** (TeX l.5722–5724 with
(15.70)). Along a flow line `β` of `∂_𝔱 - ∇f` on an open `J` of negative times, for any two times
`a, b` with `[a, b] ⊆ J` (either order) and chart points `c₁(q₁, a) = β a`, `c₂(q₂, b) = β b`,
there is a metric-scaling `C¹` chart flow map from `(c₁, a)` to `(c₂, b)` sending `q₁ ↦ q₂`.
This is the continuity method of `thm1569FlowBoxForwardMetricLe'_of_children` with `uIcc`. -/
def Thm1569FlowMetricBetweenAlongStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    (∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → Thm1569SolitonEq R.flow n x₀ →
    ∀ (J : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J → J ⊆ Iio 0 →
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J →
      ∀ a b : ℝ, uIcc a b ⊆ J →
      ∀ (c₁ : R.flow.RegularChart) (ha : a ∈ c₁.openTimes) (q₁ : c₁.Carrier)
        (c₂ : R.flow.RegularChart) (hb : b ∈ c₂.openTimes) (q₂ : c₂.Carrier),
        c₁.toSpaceTime (q₁, ⟨a, ha.1⟩) = β a → c₂.toSpaceTime (q₂, ⟨b, hb.1⟩) = β b →
        Thm1569FlowMetricBetween R n x₀ c₁ a ha c₂ b hb q₁ q₂

/-- **(L-1b-i) is proved**: the induction of `thm1569FlowBoxForwardMetricLe'_of_children` on the
connected `[a, b]`, with the proved local maps (`thm1569FlowC1Local`, and
`Thm1569FlowMetricLocalStatement` from the J547 chain) composed by `thm1569FlowMetricTrans`. -/
theorem thm1569FlowMetricBetweenAlong : Thm1569FlowMetricBetweenAlongStatement.{u} := by
  intro R hT hcompat n x₀ hx₀ hsol J β hJo hJ0 hfl a b hab c₁ ha q₁ c₂ hb q₂ hq₁ hq₂
  have hL : Thm1569FlowC1LocalStatement.{u} := thm1569FlowC1Local
  have hM : Thm1569FlowMetricLocalStatement.{u} :=
    thm1569FlowMetricLocal_of_oneChart (thm1569FlowMetricOneChart_of_lie
      (thm1569FlowMetricLie_of_children thm1569FlowMetricJointDiff
        (thm1569FrozenMetricLie_of_symmetry thm1569FlowSymmetryLemma)))
  let P : ℝ → Prop := fun s => ∀ (c : R.flow.RegularChart) (hs : s ∈ c.openTimes)
    (q : c.Carrier), c.toSpaceTime (q, ⟨s, hs.1⟩) = β s →
      Thm1569FlowMetricBetween R n x₀ c₁ a ha c s hs q₁ q
  have hchart : ∀ s ∈ J, ∃ (c : R.flow.RegularChart) (hs : s ∈ c.openTimes)
      (q : c.Carrier), c.toSpaceTime (q, ⟨s, hs.1⟩) = β s := by
    intro s hs
    obtain ⟨hst, hr, -⟩ := hfl s hs
    obtain ⟨c, hcN, ⟨p, σ⟩, hp⟩ := hr
    have hσ : (σ : ℝ) = s := by rw [← hst, ← hp]; rfl
    have hs' : s ∈ c.openTimes := ⟨by rw [← hσ]; exact σ.2, by rw [← hst]; exact hcN⟩
    refine ⟨c, hs', p, ?_⟩
    have e : (⟨s, hs'.1⟩ : c.times) = σ := Subtype.ext hσ.symm
    rw [e]
    exact hp
  have hLM : ∀ σ ∈ J, ∃ δ > (0 : ℝ), ∀ a' b' : ℝ, |a' - σ| < δ → |b' - σ| < δ →
      ∀ (d₁ : R.flow.RegularChart) (ha' : a' ∈ d₁.openTimes) (r₁ : d₁.Carrier)
        (d₂ : R.flow.RegularChart) (hb' : b' ∈ d₂.openTimes) (r₂ : d₂.Carrier),
        d₁.toSpaceTime (r₁, ⟨a', ha'.1⟩) = β a' → d₂.toSpaceTime (r₂, ⟨b', hb'.1⟩) = β b' →
        Thm1569FlowMetricBetween R n x₀ d₁ a' ha' d₂ b' hb' r₁ r₂ := by
    intro σ hσ
    obtain ⟨δ₁, hδ₁, hloc⟩ := hL R hT n x₀ hx₀ hcompat J β hJo hJ0 hfl σ hσ
    obtain ⟨δ₂, hδ₂, hmet⟩ := hM R hT n x₀ hx₀ hsol hcompat J β hJo hJ0 hfl σ hσ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a' b' h1 h2 d₁ ha' r₁ d₂ hb' r₂ hr₁ hr₂ => ?_⟩
    obtain ⟨O₁, Ψ₁, hO₁, hqO₁, hΨ₁, hs₁, hf₁⟩ :=
      hloc a' b' (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _)) d₁ ha' r₁ d₂
        hb' r₂ hr₁ hr₂
    exact ⟨O₁, Ψ₁, hO₁, hqO₁, hΨ₁, hs₁, hf₁,
      hmet a' b' (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) d₁ ha' r₁ d₂
        hb' O₁ Ψ₁ hO₁ hqO₁ hs₁ hf₁ hr₁⟩
  have hstep : ∀ s ∈ uIcc a b, ∃ δ > (0 : ℝ), ∀ s₁ ∈ uIcc a b, ∀ s₂ ∈ uIcc a b,
      |s₁ - s| < δ → |s₂ - s| < δ → P s₁ → P s₂ := by
    intro s hs
    obtain ⟨δ, hδ, hloc⟩ := hLM s (hab hs)
    refine ⟨δ, hδ, fun s₁ hs₁ s₂ _ h1 h2 hP c hc q hq => ?_⟩
    obtain ⟨d, hd, r, hr⟩ := hchart s₁ (hab hs₁)
    exact thm1569FlowMetricTrans hT hx₀ (hP d hd r hr) (hloc s₁ s₂ h1 h2 d hd r c hc q hr hq)
  have hbase : P a := by
    intro c hc q hq
    obtain ⟨δ, hδ, hloc⟩ := hLM a (hab left_mem_uIcc)
    have h0 : |a - a| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact hloc a a h0 h0 c₁ ha q₁ c hc q hq₁ hq
  have hall : P b := by
    refine isPreconnected_uIcc.induction₂' (fun x y => P x → P y) ?_
      (fun _ _ _ _ _ _ h1 h2 hp => h2 (h1 hp)) left_mem_uIcc right_mem_uIcc hbase
    intro s hs
    obtain ⟨δ, hδ, hst⟩ := hstep s hs
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with s' hs' hb
    have hb' : |s' - s| < δ := by rw [Metric.mem_ball, Real.dist_eq] at hb; exact hb
    have h0 : |s - s| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact ⟨hst s hs s' hs' h0 hb', hst s' hs' s hs hb' h0⟩
  exact hall c₂ hb q₂ hq₂

/-- Polarization: a linear map scaling one symmetric bilinear form's quadratic form to `λ` times
another's scales the bilinear forms. -/
theorem bilin_comp_eq_smul_of_quadratic {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : W →L[ℝ] W →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (L : V →L[ℝ] W) (lam : ℝ) (hB : ∀ x y, B x y = B y x)
    (hA : ∀ x y, A x y = A y x) (h : ∀ w, B (L w) (L w) = lam * A w w) (v w : V) :
    B (L v) (L w) = lam * A v w := by
  have h1 := h (v + w)
  simp only [map_add, add_apply] at h1
  rw [h v, h w, hB (L w) (L v), hA w v] at h1
  linear_combination h1 / 2

/-- **(L-1b) over (L-1b-i).** At `p ∈ V` the flow line of the survivor `c_{s₁}(p)` reaches
`c'(Φ p, s₂)` (pinning); (L-1b-i) gives a metric-scaling `C¹` map `Ψ` with `Ψ p = Φ p`, and
`Ψ = Φ` near `p` (pinning on `V` and injectivity of `c'`), so `dΦ_p = dΨ_p`; polarize. -/
theorem thm1569SurvivorChartMetric_of_between
    (hB : Thm1569FlowMetricBetweenAlongStatement.{u}) :
    Thm1569SurvivorChartMetricStatement.{u} := by
  intro R hT hcompat n x₀ hx₀ hsol s₁ s₂ hs₁ hs₂ e he c h₁ c' h₂ V Φ hV hpin p hp
  obtain ⟨hpS, hpe⟩ := hpin p hp
  obtain ⟨J', β, hJ'o, hJ', hJ'0, hβs, hfl⟩ := id hpS
  have hβ₂ := he ⟨_, hpS⟩ J' β hJ'o hJ' hJ'0 hβs hfl
  have k₁ : c.toSpaceTime (p, ⟨s₁, h₁.1⟩) = β s₁ := by rw [hβs]; rfl
  have k₂ : c'.toSpaceTime (Φ p, ⟨s₂, h₂.1⟩) = β s₂ := by rw [hβ₂, hpe]; rfl
  obtain ⟨O, Ψ, hO, hpO, hΨp, hΨs, hΨfl, hΨm⟩ :=
    hB R hT hcompat n x₀ hx₀ hsol J' β hJ'o hJ'0 hfl s₁ s₂ hJ' c h₁ p c' h₂ (Φ p) k₁ k₂
  have hev : Ψ =ᶠ[𝓝 p] Φ := by
    filter_upwards [hO.mem_nhds hpO, hV.mem_nhds hp] with q hqO hqV
    obtain ⟨l, k, γ, hsub, hneg, hγa, hγb, hγfl⟩ := hΨfl q hqO
    obtain ⟨hqS, hqe⟩ := hpin q hqV
    have k₃ := he ⟨_, hqS⟩ (Ioo l k) γ isOpen_Ioo hsub hneg hγa hγfl
    rw [hqe] at k₃
    have k₄ : c'.toSpaceTime (Ψ q, ⟨s₂, h₂.1⟩) = c'.toSpaceTime (Φ q, ⟨s₂, h₂.1⟩) :=
      hγb.symm.trans k₃
    exact congrArg Prod.fst (c'.injective_toSpaceTime k₄)
  have hdΨ : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) Ψ p :=
    (hΨs.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt one_ne_zero
  refine ⟨hdΨ.congr_of_eventuallyEq hev.symm, fun v w => ?_⟩
  have hgen : ∀ (z : c'.Carrier)
      (L : TangentSpace (𝓡 c.dim) p →L[ℝ] TangentSpace (𝓡 c'.dim) z),
      Ψ p = z → HEq (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Ψ p) L →
      (c'.metric s₂).inner z (L v) (L w) = s₂ / s₁ * (c.metric s₁).inner p v w := by
    rintro z L rfl hL
    obtain rfl := eq_of_heq hL
    exact bilin_comp_eq_smul_of_quadratic ((c'.metric s₂).inner (Ψ p))
      ((c.metric s₁).inner p) (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Ψ p) _
      ((c'.metric s₂).symm _) ((c.metric s₁).symm _) hΨm v w
  exact hgen (Φ p) (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ p) hΨp (heq_of_eq hev.mfderiv_eq)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(L-1) `Thm1569SurvivorChartBoxStatement'` over (L-1a) and (L-1b).** The pair's times are
`(-∞, 0]` and its charts are compatible (`thm1560_compat`); (L-1a) gives the box for the pinned
map `y ↦ e y`, the chart dimensions are `n` at the negative times
`s_i = 𝔱(γ σ_i) - a(-σ_i) = (1 + a) σ_i` (`thm1569_regularChart_dim_eq`), and (L-1b) gives the
scaling `s₂/s₁ = (a(-σ₂))/(a(-σ₁))`. -/
theorem thm1569SurvivorChartBox'_of_children {n Δ : ℕ}
    (hbox : Thm1569SurvivorChartFlowBoxStatement.{u})
    (hmet : Thm1569SurvivorChartMetricStatement.{u}) :
    Thm1569SurvivorChartBoxStatement'.{u} E n Δ := by
  intro _ hn _ _ _ _ hZ _ R _ hR hW x₀ hx₀ _ _ hSol _ _ J γ _ _ hJneg hγ a ha
    σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ _ hs₂ _ _ e he _ y
  have hT : R.times = Iic 0 := hR.2.1
  have hcompat := thm1560_compat hR
  obtain ⟨c, h₁, c', h₂, O, V, Φ, hO, hyO, hOV, hV, hpin⟩ :=
    hbox R hT hcompat n x₀ hx₀ _ _ hs₁ hs₂ (fun z => (e z : R.flow.Slice _)) he y
  have ht₁ : ((γ σ₁).time : ℝ) = σ₁ := (hγ σ₁ hσ₁).1
  have ht₂ : ((γ σ₂).time : ℝ) = σ₂ := (hγ σ₂ hσ₂).1
  have hσ₁0 : σ₁ < 0 := hJneg hσ₁
  have hσ₂0 : σ₂ < 0 := hJneg hσ₂
  have hneg₁ : ((γ σ₁).time : ℝ) - a * -σ₁ < 0 := by rw [ht₁]; nlinarith
  have hneg₂ : ((γ σ₂).time : ℝ) - a * -σ₂ < 0 := by rw [ht₂]; nlinarith
  obtain ⟨p₀, hp₀, -⟩ := hOV hyO
  have hc : c.dim = n := by
    rw [← hn]
    exact thm1569_regularChart_dim_eq hZ hR hW c (p₀, ⟨_, h₁.1⟩) (c.isRegularPoint _ h₁.2)
      hneg₁
  have hc' : c'.dim = n := by
    rw [← hn]
    exact thm1569_regularChart_dim_eq hZ hR hW c' (Φ p₀, ⟨_, h₂.1⟩) (c'.isRegularPoint _ h₂.2)
      hneg₂
  have hlam : (((γ σ₂).time : ℝ) - a * -σ₂) / (((γ σ₁).time : ℝ) - a * -σ₁) =
      (a * -σ₂) / (a * -σ₁) := by
    rw [div_eq_div_iff hneg₁.ne hτ₁.ne', ht₁, ht₂]
    ring
  refine ⟨c, h₁, c', h₂, O, V, Φ, hO, hyO, hOV, hV, hc, hc', hpin, fun p hp => ?_⟩
  obtain ⟨hd, hm⟩ := hmet R hT hcompat n x₀ hx₀ hSol _ _ hs₁ hs₂
    (fun z => (e z : R.flow.Slice _)) he c h₁ c' h₂ V Φ hV hpin p hp
  exact ⟨hd, fun v w => by rw [hm, hlam]⟩

variable (E) in
/-- **(L-1) `Thm1569SurvivorChartBoxStatement'` is proved**: the glue over (L-1a)
`thm1569SurvivorChartFlowBox` and (L-1b) over (L-1b-i) `thm1569FlowMetricBetweenAlong`. -/
theorem thm1569SurvivorChartBox' {n Δ : ℕ} : Thm1569SurvivorChartBoxStatement'.{u} E n Δ :=
  thm1569SurvivorChartBox'_of_children E thm1569SurvivorChartFlowBox
    (thm1569SurvivorChartMetric_of_between thm1569FlowMetricBetweenAlong)

end RicciFlow.Bamler.Structure
