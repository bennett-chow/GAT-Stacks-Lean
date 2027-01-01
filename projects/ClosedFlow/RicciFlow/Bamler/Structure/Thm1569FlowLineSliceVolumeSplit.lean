/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CutoffSectionVolumeSplit
import RicciFlow.Bamler.Structure.Thm1569SurvivorsOpenProof

/-! # CT-3: kernel mass against slice volume along flow lines of `∂_𝔱 - ∇f`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (TeX l.5530–5541,
l.5559–5566), transplanted to the field `∂_𝔱 - ∇f` at TeX l.5722–5724 (proof of Theorem 15.69).
This file closes CT-3, `Thm1569FlowLineSliceVolumeStatement'`
(`Thm1569CutoffSectionVolumeSplit.lean`), over two named children:

* **(a) FlowBox** `Thm1569FlowBoxChartStatement'` (open): a regular point `y` at time `t₂` whose
  flow line of `∂_𝔱 - ∇f` reaches time `t ≤ t₂` has a *chart flow box*: regular charts `c` at
  `t₂` and `c'` at `t`, an open `V ⊆ M'_c` containing a preimage of `y`, and `Φ : M'_c → M'_{c'}`
  continuous on `V` with `c(p, t₂)` flowing to `c'(Φ p, t)` for `p ∈ V`.
* **(b) Liouville** `Thm1569FlowBoxLiouvilleStatement'` (open): on every chart flow box,
  `|D|_{g_{t₂}} ≤ |Φ(D)|_{g_t}` for Borel `D ⊆ V` (and `Φ(D)` is Borel).
* **(c) the packing glue** `thm1569FlowLineSliceVolume'_of_children` (PROVED here): the port of
  `thm1560SurvivalSliceVolume` with the static flow box replaced by (a) and (b), and the
  survival-map injectivity replaced by uniqueness of flow lines (`thm1569_flowLine_eqOn`).

The open support `f < L + 1` of J212 is kept: `S` is any open subset of `ℛ_t`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Flowing from `t₂` to `t` -/

section FlowsTo

/-- **`x` (at time `t₂`) flows to `x'` (at time `t`) along `∂_𝔱 - ∇f`**: a flow line `β` of
`∂_𝔱 - ∇f` on an open set `J ⊇ [t, t₂]` of negative times with `β t₂ = x` and `β t = x'`. -/
def Thm1569FlowsTo {I : Set ℝ} (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) (t t₂ : ℝ)
    (x x' : F.SpaceTime) : Prop :=
  ∃ (J : Set ℝ) (β : ℝ → F.SpaceTime), IsOpen J ∧ Icc t t₂ ⊆ J ∧ J ⊆ Iio 0 ∧ β t₂ = x ∧
    β t = x' ∧ Thm1569IsFlowLine F f β J

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- **Flowing is injective and single-valued** (uniqueness of flow lines,
`thm1569_flowLine_eqOn`, on the intersection of the two open time sets, along `[t, t₂]`): if
`x ↦ x'` and `y ↦ y'` and either the starts or the ends agree, both agree. -/
theorem thm1569FlowsTo_eq (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0) {t t₂ : ℝ} (htt : t ≤ t₂) {x x' y y' : R.flow.SpaceTime}
    (hx : Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂ x x')
    (hy : Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂ y y')
    (h : x = y ∨ x' = y') : x = y ∧ x' = y' := by
  obtain ⟨J₁, β₁, hJ₁, hc₁, hn₁, hb₁, he₁, hf₁⟩ := hx
  obtain ⟨J₂, β₂, hJ₂, hc₂, -, hb₂, he₂, hf₂⟩ := hy
  have hK : IsOpen (J₁ ∩ J₂) := hJ₁.inter hJ₂
  have hK0 : J₁ ∩ J₂ ⊆ Iio 0 := inter_subset_left.trans hn₁
  have hC : Icc t t₂ ⊆ J₁ ∩ J₂ := subset_inter hc₁ hc₂
  have g₁ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β₁ (J₁ ∩ J₂) :=
    fun σ hσ => hf₁ σ hσ.1
  have g₂ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β₂ (J₁ ∩ J₂) :=
    fun σ hσ => hf₂ σ hσ.2
  have ht : t ∈ Icc t t₂ := ⟨le_rfl, htt⟩
  have ht₂ : t₂ ∈ Icc t t₂ := ⟨htt, le_rfl⟩
  rcases h with h | h
  · have e := thm1569_flowLine_eqOn hT hx₀ hK hK0 g₁ g₂ isPreconnected_Icc hC ht₂
      (by rw [hb₁, hb₂, h])
    exact ⟨h, by rw [← he₁, ← he₂]; exact e ht⟩
  · have e := thm1569_flowLine_eqOn hT hx₀ hK hK0 g₁ g₂ isPreconnected_Icc hC ht
      (by rw [he₁, he₂, h])
    exact ⟨by rw [← hb₁, ← hb₂]; exact e ht₂, h⟩

end FlowsTo

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **(a) FlowBox: chart flow boxes of `∂_𝔱 - ∇f` along `[t, t₂]`** (TeX l.5722–5724; the
15.69 analogue of the static flow box `thm1560_exists_flowBox`). In the setting of CT-3, let
`t ≤ t₂ < 0` and `y ∈ ℛ_{t₂}` flow to time `t` along `∂_𝔱 - ∇f`. Then there are regular charts
`c` (with `t₂` an open chart time) and `c'` (with `t` an open chart time), an open `V ⊆ M'_c`
with `c(p, t₂) = y` for some `p ∈ V`, and `Φ : M'_c → M'_{c'}` continuous on `V` such that
`c(p, t₂)` flows to `c'(Φ p, t)` for every `p ∈ V`.

*Why true.* By the survivors-open continuity method (`thm1569_isOpen_survivors`) and the joint
continuity of the flow map (`thm1569FlowMapJointContinuity`, `thm1569_flowMap_continuousAt`,
built from `thm1569_localFlowBox_joint` and the gluing of flow lines), the points of `ℛ_{t₂}`
near `y` flow to time `t` (maximal flow lines, `thm1569MaximalFlowLine`), and the time-`t` flow
map is continuous there. Take `c` a regular chart through `y` with `t₂` an open chart time, `c'`
one through `β t` with `t` an open chart time, `V` the `c`-preimage of the (open) set of nearby
points whose time-`t` image lies in the (open) range of `c'_t`, and `Φ = (c'_t)⁻¹ ∘ Φ_t`.
Est. 150–250 lines. -/
def Thm1569FlowBoxChartStatement' (n Δ : ℕ) : Prop :=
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
        ∀ (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (t t₂ : ℝ), t ≤ t₂ → t₂ < 0 →
          ∀ (y y' : R.flow.SpaceTime), y ∈ R.flow.regularPart → (y.time : ℝ) = t₂ →
          Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂ y y' →
          ∃ (c : R.flow.RegularChart) (h₂ : t₂ ∈ c.openTimes) (c' : R.flow.RegularChart)
            (h₁ : t ∈ c'.openTimes) (V : Set c.Carrier) (Φ : c.Carrier → c'.Carrier),
            IsOpen V ∧ (∃ p ∈ V, c.toSpaceTime (p, ⟨t₂, h₂.1⟩) = y) ∧ ContinuousOn Φ V ∧
            ∀ p ∈ V, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
              (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩))

variable (E) in
/-- **(b) Liouville: the flow of `∂_𝔱 - ∇f` does not decrease volume backwards in time**
(TeX l.5722–5724 with (15.70), TeX l.5585). In the setting of CT-3, let `t ≤ t₂ < 0`, `c`, `c'`
regular charts with open chart times `t₂`, `t`, `V ⊆ M'_c` open and `Φ : M'_c → M'_{c'}`
continuous on `V` with `c(p, t₂)` flowing to `c'(Φ p, t)` for `p ∈ V`. Then for every Borel
`D ⊆ V`, `Φ(D)` is Borel and `|D|_{c^* g_{t₂}} ≤ |Φ(D)|_{c'^* g_t}`.

*Why true.* `Φ` is injective on `V` (uniqueness of flow lines, `thm1569FlowsTo_eq`, and
injectivity of `c_{t₂}`), so `Φ(D)` is Borel (Lusin–Souslin,
`MeasurableSet.image_of_continuousOn_injOn`). In charts `Φ` is the time-`t` map of the smooth
time-dependent field `-∇f` (`exists_smooth_timeDependent_localFlow_fd`), a diffeomorphism onto its
image, so `|Φ(D)|_{g_t} = ∫_D J`, `J` the Jacobian of `Φ^* g_t` against `g_{t₂}`. With
`∂_𝔱 g = -2 Ric` and (15.70) `Ric + ∇²f = g/(2τ)`, `τ_s = -s` (chart dimension `n`,
`thm1569_regularChart_dim_eq`), `h_s = Φ_s^* g_s` solves `∂_s h_s = -2 Φ_s^*(Ric + ∇²f) = h_s / s`,
so `h_t = (t/t₂) h_{t₂}` and `J = (t/t₂)^{n/2} ≥ 1` as `t ≤ t₂ < 0`. Est. 250–350 lines; split
(b-i) injectivity + Borel image, (b-ii) metric ODE `h_t = (t/t₂) h_{t₂}` and change of variables. -/
def Thm1569FlowBoxLiouvilleStatement' (n Δ : ℕ) : Prop :=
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
        ∀ (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (t t₂ : ℝ), t ≤ t₂ → t₂ < 0 →
          ∀ (c : R.flow.RegularChart) (h₂ : t₂ ∈ c.openTimes) (c' : R.flow.RegularChart)
            (h₁ : t ∈ c'.openTimes) (V : Set c.Carrier) (Φ : c.Carrier → c'.Carrier),
            IsOpen V → ContinuousOn Φ V →
            (∀ p ∈ V, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
              (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩))) →
            ∀ D : Set c.Carrier, D ⊆ V → MeasurableSet[borel c.Carrier] D →
              MeasurableSet[borel c'.Carrier] (Φ '' D) ∧
              riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t₂) D ≤
                riemannianVolumeMeasure (𝓡 c'.dim) c'.Carrier (c'.metric t) (Φ '' D)

/-! ## (c) The packing glue -/

/-- **CT-3 over (a) FlowBox and (b) Liouville.** The port of `thm1560SurvivalSliceVolume`: near
every `y ∈ Q` a chart flow box `(c, c', V, Φ)` (a); countably many of the open sets `c_{t₂}(V)`
cover `Q` (Lindelöf); the pieces `A_k = {p ∈ V : c'(Φ p, t) ∈ S, K(z; c(p, t₂)) ≤ Kmax}` are Borel
(`Φ` continuous on `V`) and their disjointed images `J_k` cover `Q` (uniqueness of flow lines
carries `β t ∈ S` to `c'(Φ p, t)`). On `J_k`, `ν = K(z; ·) dg_{t₂} ≤ Kmax dg_{t₂}`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), and (b) moves `|D_k|_{t₂}` to
`|Φ_k(D_k)|_t`. The time-`t` pieces have disjoint images in `S` (flow lines agreeing at `t` agree at
`t₂`), so `tsum_chart_volume_le_sliceVolume_of_isOpen` closes. -/
theorem thm1569FlowLineSliceVolume'_of_children {n Δ : ℕ}
    (hFB : Thm1569FlowBoxChartStatement'.{u} E n Δ)
    (hLv : Thm1569FlowBoxLiouvilleStatement'.{u} E n Δ) :
    Thm1569FlowLineSliceVolumeStatement'.{u} E n Δ := by
  classical
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat z τ hτ hs hz0
    t ht₂ Kmax S hS Q hQ
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  set t₂ : ℝ := (z.time : ℝ) - τ with ht₂def
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have ht₂0 : t₂ < 0 := by rw [ht₂def]; linarith
  have hsx : t₂ < (z.time : ℝ) := by rw [ht₂def]; linarith
  have hacc : IsLeftAccumulationTime R.times t₂ := isLeftAccumulationTime_of_leftOpen hI hIl hs
  set ν := thm1560NashMeasure R.flow z hτ hs with hν
  -- the flow of a point of `Q`
  have hQf : ∀ y ∈ Q, ∃ hy : (⟨⟨t₂, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
      R.flow.regularPartHeatKernel z ⟨⟨t₂, hs⟩, y⟩ ≤ Kmax ∧ ∃ y' : R.flow.SpaceTime,
        Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂ ⟨⟨t₂, hs⟩, y⟩ y' ∧
        ∃ hb : y' ∈ R.flow.regularPart, (⟨y', hb⟩ : R.flow.regularPart) ∈ S := by
    intro y hy
    obtain ⟨hy', hyK, J', β, hJ'o, hJ'sub, hJ'neg, hβ, hβfl, hb, hbS⟩ := hQ y hy
    exact ⟨hy', hyK, β t, ⟨J', β, hJ'o, hJ'sub, hJ'neg, hβ, rfl, hβfl⟩, hb, hbS⟩
  -- a chart flow box through every point of `Q`
  have hch : ∀ y : Q, ∃ (c : R.flow.RegularChart) (h₂ : t₂ ∈ c.openTimes)
      (c' : R.flow.RegularChart) (h₁ : t ∈ c'.openTimes) (V : Set c.Carrier)
      (Φ : c.Carrier → c'.Carrier),
      IsOpen V ∧ (y : R.flow.Slice ⟨t₂, hs⟩) ∈ c.slice ⟨t₂, h₂.1⟩ '' V ∧ ContinuousOn Φ V ∧
      ∀ p ∈ V, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
        (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩)) := by
    intro y
    obtain ⟨hy, -, y', hfl, -⟩ := hQf y y.2
    obtain ⟨c, h₂, c', h₁, V, Φ, hVo, ⟨p, hpV, hp⟩, hΦc, hflow⟩ :=
      hFB hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ ht₂ ht₂0
        _ y' hy rfl hfl
    exact ⟨c, h₂, c', h₁, V, Φ, hVo, ⟨p, hpV, thm1560_point_eq_of_mk_eq hp⟩, hΦc, hflow⟩
  choose c h₂ c' h₁ V Φ hVo hrange hΦc hflow using hch
  -- countably many chart pieces cover `Q`
  let O : Q → Set (R.flow.Slice ⟨t₂, hs⟩) := fun y => (c y).slice ⟨t₂, (h₂ y).1⟩ '' V y
  have hO : ∀ y, IsOpen (O y) := fun y =>
    ((c y).isOpenEmbedding_slice_of_leftAccumulation ⟨t₂, (h₂ y).1⟩ hacc).isOpenMap _ (hVo y)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · rw [hQe, measure_empty]
    exact zero_le
  have hcovT : ∀ y ∈ Q, ∃ i ∈ T, (y : R.flow.Slice ⟨t₂, hs⟩) ∈ O i := by
    intro y hy
    have h : y ∈ ⋃ i ∈ T, O i := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hrange ⟨y, hy⟩⟩
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 h
    exact ⟨i, hiT, hi⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hQne
    obtain ⟨i, hiT, -⟩ := hcovT y hy
    exact ⟨i, hiT⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  have hregc : ∀ (k : ℕ) (p : (c (f k)).Carrier),
      (c (f k)).toSpaceTime (p, ⟨t₂, (h₂ (f k)).1⟩) ∈ R.flow.regularPart :=
    fun k p => (c (f k)).isRegularPoint _ (h₂ (f k)).2
  -- the measurable chart pieces
  let A : ∀ k, Set (c (f k)).Carrier := fun k =>
    V (f k) ∩ Φ (f k) ⁻¹' {q | (c' (f k)).toRegularPartChart (q, ⟨t, h₁ (f k)⟩) ∈ S} ∩
      {p | R.flow.regularPartHeatKernel z ((c (f k)).toSpaceTime (p, ⟨t₂, (h₂ (f k)).1⟩)) ≤
        Kmax}
  have hemb := fun k =>
    (c (f k)).measurableEmbedding_slice_of_leftAccumulation ⟨t₂, (h₂ (f k)).1⟩ hacc
  have hA : ∀ k, MeasurableSet[borel (c (f k)).Carrier] (A k) := by
    intro k
    let _ : MeasurableSpace (c (f k)).Carrier := borel _
    have _ : BorelSpace (c (f k)).Carrier := ⟨rfl⟩
    have hopenS : IsOpen {q : (c' (f k)).Carrier |
        (c' (f k)).toRegularPartChart (q, ⟨t, h₁ (f k)⟩) ∈ S} :=
      hS.preimage (𝓢.isOpenEmbedding_chartSliceMap (φ := (c' (f k)).toRegularPartChart)
        (h₁ (f k))).continuous
    have hVS := (hΦc (f k)).isOpen_inter_preimage (hVo (f k)) hopenS
    have hcont : Continuous fun p => R.flow.regularPartHeatKernel z
        ((c (f k)).toSpaceTime (p, ⟨t₂, (h₂ (f k)).1⟩)) := by
      refine continuous_iff_continuousAt.2 fun p => ?_
      exact ContinuousAt.comp (g := fun x : R.flow.SpaceTime =>
        R.flow.regularPartHeatKernel z x)
        (thm1560_continuousAt_kernel_regular hI hIl _ ⟨_, hregc k p⟩ hsx)
        ((c (f k)).isOpenEmbedding_toSpaceTime.continuous.comp
          (Continuous.prodMk_left _)).continuousAt
    exact hVS.measurableSet.inter (measurableSet_le hcont.measurable measurable_const)
  let Iₖ : ℕ → Set (R.flow.Slice ⟨t₂, hs⟩) := fun k =>
    (c (f k)).slice ⟨t₂, (h₂ (f k)).1⟩ '' A k
  have hIm : ∀ k, MeasurableSet (Iₖ k) := fun k => (hemb k).measurableSet_image.2 (hA k)
  have hQsub : Q ⊆ ⋃ k, Iₖ k := by
    intro y hy
    obtain ⟨i, hiT, p, hpV, hp⟩ := hcovT y hy
    rw [hf] at hiT
    obtain ⟨k, rfl⟩ := hiT
    obtain ⟨hy', hyK, y', hfl, hb, hbS⟩ := hQf y hy
    have hpt : (c (f k)).toSpaceTime (p, ⟨t₂, (h₂ (f k)).1⟩) = ⟨⟨t₂, hs⟩, y⟩ := by
      change (⟨⟨t₂, _⟩, (c (f k)).slice ⟨t₂, (h₂ (f k)).1⟩ p⟩ : R.flow.SpaceTime) = _
      rw [hp]
    have he := (thm1569FlowsTo_eq hI0 hx₀ ht₂ (hflow (f k) p hpV) hfl (Or.inl hpt)).2
    refine mem_iUnion.2 ⟨k, p, ⟨⟨hpV, ?_⟩, ?_⟩, hp⟩
    · change (c' (f k)).toRegularPartChart (Φ (f k) p, ⟨t, h₁ (f k)⟩) ∈ S
      have hw : (c' (f k)).toRegularPartChart (Φ (f k) p, ⟨t, h₁ (f k)⟩) = ⟨y', hb⟩ :=
        Subtype.ext he
      rw [hw]
      exact hbS
    · change R.flow.regularPartHeatKernel z
        ((c (f k)).toSpaceTime (p, ⟨t₂, (h₂ (f k)).1⟩)) ≤ Kmax
      rw [hpt]
      exact hyK
  -- disjointed images and their chart pieces
  let J := disjointed Iₖ
  have hJm : ∀ k, MeasurableSet (J k) := MeasurableSet.disjointed hIm
  have hJdisj : Pairwise (Function.onFun Disjoint J) := disjoint_disjointed Iₖ
  let D : ∀ k, Set (c (f k)).Carrier := fun k => (c (f k)).slice ⟨t₂, (h₂ (f k)).1⟩ ⁻¹' J k
  have hDA : ∀ k, D k ⊆ A k := by
    intro k p hp
    obtain ⟨p', hp', he⟩ := disjointed_subset Iₖ k hp
    rwa [← (c (f k)).injective_slice ⟨t₂, (h₂ (f k)).1⟩ he]
  have hDm : ∀ k, MeasurableSet[borel (c (f k)).Carrier] (D k) := fun k => by
    let _ : MeasurableSpace (c (f k)).Carrier := borel _
    exact (hemb k).measurable (hJm k)
  have hJD : ∀ k, J k = (c (f k)).slice ⟨t₂, (h₂ (f k)).1⟩ '' D k := fun k =>
    (image_preimage_eq_of_subset ((disjointed_subset Iₖ k).trans (image_subset_range _ _))).symm
  have hLvk := fun k => hLv hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t
    t₂ ht₂ ht₂0 (c (f k)) (h₂ (f k)) (c' (f k)) (h₁ (f k)) (V (f k)) (Φ (f k)) (hVo (f k))
    (hΦc (f k)) (hflow (f k)) (D k) (fun p hp => (hDA k hp).1.1) (hDm k)
  have hJν : ∀ k, ν (J k) ≤ ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c' (f k)).dim)
      (c' (f k)).Carrier ((c' (f k)).metric t) (Φ (f k) '' D k) := fun k => by
    rw [hJD k]
    have e1 := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl (c (f k)) z (h₂ (f k))
      hsx
    rw [hν, ← (hemb k).comap_apply]
    erw [e1]
    rw [withDensity_apply _ (hDm k)]
    calc ∫⁻ p in D k, ENNReal.ofReal (R.flow.regularPartHeatKernel z
          ((c (f k)).toSpaceTime (p, ⟨t₂, (h₂ (f k)).1⟩)))
          ∂riemannianVolumeMeasure (𝓡 (c (f k)).dim) (c (f k)).Carrier ((c (f k)).metric t₂)
        ≤ ∫⁻ _ in D k, ENNReal.ofReal Kmax
          ∂riemannianVolumeMeasure (𝓡 (c (f k)).dim) (c (f k)).Carrier
            ((c (f k)).metric t₂) :=
          setLIntegral_mono' (hDm k) fun p hp => ENNReal.ofReal_le_ofReal (hDA k hp).2
      _ = ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c (f k)).dim) (c (f k)).Carrier
            ((c (f k)).metric t₂) (D k) := setLIntegral_const _ _
      _ ≤ _ := by
          gcongr
          exact (hLvk k).2
  -- the pieces at time `t`
  have hvol := tsum_chart_volume_le_sliceVolume_of_isOpen 𝓢 hS
    (fun k => (c' (f k)).toRegularPartChart) (fun k => ⟨c' (f k), rfl⟩) (fun k => h₁ (f k))
    (fun k => Φ (f k) '' D k) (fun k => (hLvk k).1)
    (fun k => by
      rintro x ⟨q, ⟨p, hp, rfl⟩, ht', rfl⟩
      exact (hDA k hp).1.2)
    (fun k m hkm => by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨q, ⟨p, hp, rfl⟩, ht', rfl⟩ ⟨q', ⟨p', hp', rfl⟩, ht'', hx⟩
      have hx' : (c' (f m)).toSpaceTime (Φ (f m) p', ⟨t, (h₁ (f m)).1⟩) =
          (c' (f k)).toSpaceTime (Φ (f k) p, ⟨t, (h₁ (f k)).1⟩) := congrArg Subtype.val hx
      have h1 := (thm1569FlowsTo_eq hI0 hx₀ ht₂ (hflow (f m) p' (hDA m hp').1.1)
        (hflow (f k) p (hDA k hp).1.1) (Or.inr hx')).1
      have h3 : (c (f k)).slice ⟨t₂, (h₂ (f k)).1⟩ p =
          (c (f m)).slice ⟨t₂, (h₂ (f m)).1⟩ p' :=
        (thm1560_point_eq_of_mk_eq (i := ⟨t₂, hs⟩) h1).symm
      have hp'' : (c (f k)).slice ⟨t₂, (h₂ (f k)).1⟩ p ∈ J m := by
        rw [h3]
        exact hp'
      exact disjoint_left.1 (hJdisj hkm) hp hp'')
  calc ν Q ≤ ν (⋃ k, Iₖ k) := measure_mono hQsub
    _ = ν (⋃ k, J k) := by rw [iUnion_disjointed]
    _ = ∑' k, ν (J k) := measure_iUnion hJdisj hJm
    _ ≤ ∑' k, ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c' (f k)).dim)
          (c' (f k)).Carrier ((c' (f k)).metric t) (Φ (f k) '' D k) := ENNReal.tsum_le_tsum hJν
    _ = ENNReal.ofReal Kmax * ∑' k, riemannianVolumeMeasure (𝓡 (c' (f k)).dim)
          (c' (f k)).Carrier ((c' (f k)).metric t) (Φ (f k) '' D k) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal Kmax * 𝓢.sliceVolume t S := by
        gcongr
        exact hvol

/-- **CT-2/3 over CT-F and the two CT-3 children** (CT-2 and CT-O proved). -/
theorem thm1569CutoffSectionVolume'_of_flowBoxChildren {n Δ : ℕ}
    (hF : Thm1569FlowLinePotentialConstStatement'.{u} E n Δ)
    (hFB : Thm1569FlowBoxChartStatement'.{u} E n Δ)
    (hLv : Thm1569FlowBoxLiouvilleStatement'.{u} E n Δ) :
    Thm1569CutoffSectionVolumeStatement'.{u} E n Δ :=
  thm1569CutoffSectionVolume'_of_flowLineChildren hF
    (thm1569FlowLineSliceVolume'_of_children hFB hLv)

end RicciFlow.Bamler.Structure
