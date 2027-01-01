/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CutoffTransportSplit
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren
import RicciFlow.Bamler.Structure.LimitRowKernelTendstoFinalTimeProof

/-! # CT-2/3: the time sections of the cutoff graph for `∂_𝔱 - ∇f` (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (TeX l.5530–5541,
l.5559–5566), transplanted to the field `∂_𝔱 - ∇f` at TeX l.5722–5724 (proof of Theorem 15.69).
This file closes `Thm1569CutoffSectionVolumeStatement'` (CT-2/3 of
`Thm1569CutoffTransportSplit.lean`) over two named children, after proving two further pieces:

* **CT-2** `Thm1569KernelSliceUpperStatement` (PROVED, `thm1569KernelSliceUpper`): for a regular
  `z` at a negative time and `τ > 0`, `K(z; ·) ≤ Kmax` on `ℛ_{𝔱 z - τ}`. This is the density
  bound `ν_{z; 𝔱 z - τ} ≤ Kmax dg` on the regular part (`ν = K dg` chartwise,
  `comap_kernel_eq_withDensity_regularPartHeatKernel`): `Lem_limit_HK_bound`(a)
  (`thm1569LimitGaussianUpperPStarAnyBase`) at `d = 0`, with `z ∈ P*` from
  `thm1569PotentialSublevelPStar` (one-point sublevel set) and `parabolicNeighborhood_mono`.
* **CT-O** `Thm1569CutoffSupportLtOpenStatement` (PROVED, `thm1569CutoffSupportLtOpen`): the open
  support `{t₁ ≤ 𝔱 ≤ t₂, f < Lr, 0 < η_r < 1}` is open in each slice (`K(x₀; ·) > 0` continuous
  on `ℛ_t`, `t < 0`; `η_r` continuous).
* **CT-F** `Thm1569FlowLinePotentialConstStatement'` (open, child): `f` is constant along flow
  lines of `∂_𝔱 - ∇f`.
* **CT-3** `Thm1569FlowLineSliceVolumeStatement'` (open, child): the flow map `Φ_t : y ↦ β_y(t)`
  is injective and volume non-decreasing (`Φ_t^* dg_t = (τ_t/τ_{t₂})^{n/2} dg_{t₂}`), so with
  `ν = K dg ≤ Kmax dg` a set `Q ⊆ ℛ_{t₂}` carried into an open `S ⊆ ℛ_t` has
  `ν(Q) ≤ Kmax |S|_t`. The 15.69 analogue of `Thm1560SurvivalSliceVolumeStatement`.

The open support `f < L + 1` of J212 is kept (`sliceVolume` is an inner volume of open sets).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## CT-2: the kernel bound on a slice -/

variable (E) in
/-- **CT-2: `K(z; ·)` is bounded on `ℛ_{𝔱 z - τ}`** (Bamler III, `Lem_limit_HK_bound`(a), TeX
l.4659–4666, used at l.5561–5562; Bamler II Theorem 9.12(f)). For a regular `z` at a negative
time and `τ > 0` there is `Kmax ≥ 0` with `K(z; x) ≤ Kmax` for every regular `x` at time
`𝔱 z - τ`. With `ν_{z; 𝔱 z - τ} = K(z; ·) dg` on regular charts this is the density bound
`ν ≤ Kmax dg` on `ℛ_{𝔱 z - τ}`.

*Why true.* `thm1569LimitGaussianUpperPStarAnyBase` at `d = 0` gives
`K(z; x) ≤ C₁ τ^{-dim/2}` once `z ∈ P*(x₀; A, Tm)` with `-Tm ≤ 𝔱 z - τ`; `z ∈ P*(x₀; A, Tm)` for
some `A, Tm` by `thm1569PotentialSublevelPStar` (`t₁ = t₂ = 𝔱 z`, `L = f(z)`), and `Tm` is
enlarged by `parabolicNeighborhood_mono`. Proved below (`thm1569KernelSliceUpper`). -/
def Thm1569KernelSliceUpperStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) < 0 → ∀ τ : ℝ, 0 < τ →
        ∃ Kmax : ℝ, 0 ≤ Kmax ∧ ∀ x : R.flow.regularPart,
          ((x : R.flow.SpaceTime).time : ℝ) = (z.time : ℝ) - τ →
          R.flow.regularPartHeatKernel z x ≤ Kmax

/-- **CT-2, proved.** -/
theorem thm1569KernelSliceUpper : Thm1569KernelSliceUpperStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ z hz hz0 τ hτ
  have hI0 : R.times = Iic 0 := hZ.2.1
  obtain ⟨A, Tm, hbase, hPs⟩ := thm1569PotentialSublevelPStar (n := 0) Y Z hlim φ R C hZ x₀ hx₀
    (z.time : ℝ) (z.time : ℝ) hz0 (thm1569Potential R.flow 0 x₀ z)
  have hzP := hPs ⟨z, hz⟩ le_rfl le_rfl le_rfl
  set Tm' : ℝ≥0 := max Tm (Real.toNNReal (τ - (z.time : ℝ))) with hTm'
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s hs => by
    rw [hI0]
    exact hs
  have hbase' : (x₀.time : ℝ) - (Tm' : ℝ) ∈ R.times := hmem _ (by rw [hx₀]; simp)
  have hzP' := R.flow.parabolicNeighborhood_mono x₀ le_rfl (le_max_left Tm _) le_rfl hbase hbase'
    hzP
  obtain ⟨C₁, hC₁⟩ := thm1569LimitGaussianUpperPStarAnyBase Y Z hlim φ R C hZ x₀ hx₀ A Tm' hbase'
  refine ⟨max 0 (C₁ * τ ^ (-(Module.finrank ℝ E : ℝ) / 2)), le_max_left _ _, fun x hxt => ?_⟩
  have hTm2 : τ - (z.time : ℝ) ≤ (Tm' : ℝ) := by
    rw [hTm']
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast le_max_right Tm _)
  have hxz : (x : R.flow.SpaceTime).time ≤ z.time := by
    change ((x : R.flow.SpaceTime).time : ℝ) ≤ z.time
    rw [hxt]
    linarith
  have h1 : (x₀.time : ℝ) - (Tm' : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) := by
    rw [hxt, hx₀]
    linarith
  have h2 : ((x : R.flow.SpaceTime).time : ℝ) < (z.time : ℝ) := by
    rw [hxt]
    linarith
  have hb := hC₁ z hzP' x hxz h1 h2 0 le_rfl (by simp)
  rw [hxt] at hb
  have hsub : (z.time : ℝ) - ((z.time : ℝ) - τ) = τ := by ring
  rw [hsub] at hb
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one] at hb
  exact hb.trans (le_max_right _ _)

/-! ## CT-O: the open support is open in each slice -/

variable (E) in
/-- **CT-O: the open support set is open in each slice** (TeX l.5525–5528 for `∂_𝔱 - ∇f`).
In `ℛ_t`, `t ∈ [t₁, t₂]`, `t₂ < 0`, the time conditions are constant, `f = -log K(x₀; ·) - const`
with `K(x₀; ·) > 0` continuous (`regularPartHeatKernel_pos`,
`thm1560_continuousAt_kernel_regular`), and `η_r` is continuous ((b3)). Proved below. -/
def Thm1569CutoffSupportLtOpenStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (Δ : ℕ) (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
        ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
        ∀ t₁ t₂ : ℝ, t₂ < 0 → ∀ Lr r : ℝ, 0 < r → ∀ t : ℝ,
          IsOpen (((↑) : (thm1560Spacetime R.flow hI hIn hcompat).slice t →
            R.flow.regularPart) ⁻¹'
              thm1569CutoffSupportLt R.flow (thm1569Potential R.flow n x₀) t₁ t₂ η Lr r)

/-- **CT-O, proved.** -/
theorem thm1569CutoffSupportLtOpen : Thm1569CutoffSupportLtOpenStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat Δ C₀ Rad η hcd n x₀ hx₀ t₁ t₂ ht₂ Lr r hr t
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hηc : Continuous (η r) := (hcd.2.2 r hr).2.2.2.1.continuous
  have hηs : Continuous fun w : 𝓢.slice t => η r w.val := hηc.comp continuous_subtype_val
  by_cases hc : t₁ ≤ t ∧ t ≤ t₂
  · obtain ⟨h1, h2⟩ := hc
    have ht0 : t < 0 := by linarith
    have hfc : Continuous fun w : 𝓢.slice t =>
        thm1569Potential R.flow n x₀ ((w.val : R.flow.regularPart) : R.flow.SpaceTime) := by
      have heq : (fun w : 𝓢.slice t =>
          thm1569Potential R.flow n x₀ ((w.val : R.flow.regularPart) : R.flow.SpaceTime)) =
          fun w => -Real.log (R.flow.regularPartHeatKernel x₀
            ((w.val : R.flow.regularPart) : R.flow.SpaceTime)) -
            (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - t)) := by
        funext w
        have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t := w.2
        simp only [thm1569Potential, hwt]
      rw [heq]
      refine continuous_iff_continuousAt.2 fun w => ?_
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t := w.2
      have hlt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) < x₀.time := by
        rw [hwt, hx₀]
        exact ht0
      have hKc : ContinuousAt (fun w : 𝓢.slice t => R.flow.regularPartHeatKernel x₀
          ((w.val : R.flow.regularPart) : R.flow.SpaceTime)) w :=
        ContinuousAt.comp (g := fun x : R.flow.SpaceTime => R.flow.regularPartHeatKernel x₀ x)
          (thm1560_continuousAt_kernel_regular hI hIl x₀ w.val hlt)
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt
      have hpos : 0 < R.flow.regularPartHeatKernel x₀
          ((w.val : R.flow.regularPart) : R.flow.SpaceTime) :=
        R.regularPartHeatKernel_pos hI hIl w.val.2 hlt
      exact (hKc.log hpos.ne').neg.sub continuousAt_const
    have heq : ((↑) : 𝓢.slice t → R.flow.regularPart) ⁻¹'
        thm1569CutoffSupportLt R.flow (thm1569Potential R.flow n x₀) t₁ t₂ η Lr r =
        {w | thm1569Potential R.flow n x₀ ((w.val : R.flow.regularPart) : R.flow.SpaceTime) <
          Lr} ∩ {w | 0 < η r w.val} ∩ {w | η r w.val < 1} := by
      ext w
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t := w.2
      simp only [mem_preimage, thm1569CutoffSupportLt, mem_ofPred_eq, mem_inter_iff, hwt]
      tauto
    rw [heq]
    exact ((isOpen_lt hfc continuous_const).inter (isOpen_lt continuous_const hηs)).inter
      (isOpen_lt hηs continuous_const)
  · convert isOpen_empty
    ext w
    have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t := w.2
    simp only [mem_preimage, thm1569CutoffSupportLt, mem_ofPred_eq, hwt, mem_empty_iff_false,
      iff_false]
    exact fun ⟨h1, h2, _⟩ => hc ⟨h1, h2⟩

/-! ## The open children -/

variable (E) in
/-- **CT-F: the potential is constant along flow lines of `∂_𝔱 - ∇f`** (Bamler III, (15.70),
TeX l.5585; used at l.5722–5724). In the setting of `Thm1569CutoffTransportStatement'`, for a flow
line `β` of `∂_𝔱 - ∇f` on an open `J' ⊆ (-∞, 0)` and `s₁ ≤ s₂` with `[s₁, s₂] ⊆ J'`,
`f(β s₁) = f(β s₂)`.

*Why true.* `K = (4πτ)^{-n/2} e^{-f}`, `τ = -𝔱`, solves `□* K = 0` on `ℛ` (Bamler II
Theorem 9.12; `isConjugateHeatOn_kernelDensity` chartwise), so
`∂_𝔱 f = n/(2τ) + |∇f|² - Δf - R`; the trace of (15.70) (`Thm1569SolitonEq`, chart dimension `n`
by `thm1569_regularChart_dim_eq`) is `R + Δf = n/(2τ)`, hence `∂_𝔱 f = |∇f|²`. In a regular chart
the lift of `β` has `β' = -∇f`, so `(f ∘ β)' = ∂_𝔱 f + ⟨∇f, β'⟩ = 0` at every `σ ∈ J'`
(`thm1569_chartValue_potential_contMDiffOn`, chain rule), and `f ∘ β` is constant on the interval
`[s₁, s₂]` (continuity by `thm1569IsFlowLine_continuousAt`). Also the step "f is constant along
`γ_y`" of CT-1 (`Thm1569CutoffFlowLineFTCStatement'`). Est. 150–250 lines. -/
def Thm1569FlowLinePotentialConstStatement' (n Δ : ℕ) : Prop :=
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
        ∀ (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J' → J' ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
          ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → Icc s₁ s₂ ⊆ J' →
            thm1569Potential R.flow n x₀ (β s₁) = thm1569Potential R.flow n x₀ (β s₂)

variable (E) in
/-- **CT-3: kernel mass against slice volume along flow lines of `∂_𝔱 - ∇f`** (Bamler III,
TeX l.5530–5541 and l.5561–5566 for `∂_𝔱 - ∇f`, TeX l.5722–5724; Bamler II Theorem 9.12(f)). In
the setting of `Thm1569CutoffTransportStatement'`, let `z` be a point at a negative time, `τ > 0`,
`t₂ = 𝔱 z - τ`, `t ≤ t₂`, `S` open in `ℛ_t`, and `Q ⊆ 𝒳_{t₂}` a set of regular points `y` with
`K(z; y) ≤ Kmax` carried by a flow line `β` of `∂_𝔱 - ∇f` (on an open `J' ⊇ [t, t₂]` of negative
times, `β t₂ = y`) to `β t ∈ S`. Then `ν_{z; t₂}(Q) ≤ Kmax |S|_{g_t}`.

*Why true.* As `thm1560SurvivalSliceVolume`, with the static flow box replaced by a flow box of
`∂_𝔱 - ∇f`. (a) Flow boxes: near `y ∈ Q` a chart `c` over an open interval `⊇ [t, t₂]` whose lines
`s ↦ c(p, s)` are flow lines (`thm1569_localFlowBox`, composed along the compact `β([t, t₂])`;
injectivity of `Φ_t` by uniqueness `thm1569_flowLine_eqOn`). (b) Liouville: with
`∂_𝔱 g = -2 Ric` and (15.70), `∂_s (c^* g_s) = -2(Ric + ∇²f) = -c^* g_s / τ_s`, `τ_s = -s`, so
`c^* g_t = (t/t₂) c^* g_{t₂}` and `dg_t = (t/t₂)^{n/2} dg_{t₂} ≥ dg_{t₂}` in `c` (chart dimension
`n`, `thm1569_regularChart_dim_eq`; `t ≤ t₂ < 0`). The same Liouville factor as in
`Thm1569SurvivorVolumeTransportStatement'`. (c) `c_{t₂}^* ν = K(z; ·) dg_{t₂} ≤ Kmax dg_{t₂}`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), Lindelöf, disjointed chart pieces, and
`tsum_chart_volume_le_sliceVolume_of_isOpen` at time `t`. Est. 400+ lines; split (a) / (b) /
(c) first, (c) being a port of `thm1560SurvivalSliceVolume` (~230 lines). -/
def Thm1569FlowLineSliceVolumeStatement' (n Δ : ℕ) : Prop :=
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
          (z : R.flow.SpaceTime) (τ : ℝ) (hτ : 0 < τ) (hs : (z.time : ℝ) - τ ∈ R.times),
          (z.time : ℝ) < 0 → ∀ t : ℝ, t ≤ (z.time : ℝ) - τ →
          ∀ (Kmax : ℝ) (S : Set R.flow.regularPart),
            IsOpen (((↑) : (thm1560Spacetime R.flow hI hIn hcompat).slice t →
              R.flow.regularPart) ⁻¹' S) →
          ∀ Q : Set (R.flow.Slice ⟨_, hs⟩),
            (∀ y ∈ Q, ∃ _ : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
              R.flow.regularPartHeatKernel z ⟨⟨_, hs⟩, y⟩ ≤ Kmax ∧
              ∃ (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J' ∧
                Icc t ((z.time : ℝ) - τ) ⊆ J' ∧ J' ⊆ Iio 0 ∧
                β ((z.time : ℝ) - τ) = ⟨⟨_, hs⟩, y⟩ ∧
                Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' ∧
                ∃ hb : β t ∈ R.flow.regularPart, (⟨β t, hb⟩ : R.flow.regularPart) ∈ S) →
            thm1560NashMeasure R.flow z hτ hs Q ≤
              ENNReal.ofReal Kmax * (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t S

/-! ## The glue -/

/-- **CT-2/3 over its children**: `Kmax` from CT-2 at `z = γ σ₁`, `τ = a|σ₁|`; for
`t ∈ [t₁, t₂]` the section `G^t` is carried by its flow lines into the open support (CT-O, `f`
constant by CT-F, `𝔱(β t) = t`), and CT-3 bounds its mass. -/
theorem thm1569CutoffSectionVolume'_of_children {n Δ : ℕ}
    (hK : Thm1569KernelSliceUpperStatement.{u} E)
    (hO : Thm1569CutoffSupportLtOpenStatement.{u} E)
    (hF : Thm1569FlowLinePotentialConstStatement'.{u} E n Δ)
    (hV : Thm1569FlowLineSliceVolumeStatement'.{u} E n Δ) :
    Thm1569CutoffSectionVolumeStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat C₀ Rad η hcd
    hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  have hz := hfl σ₁ hσ₁
  have hz0 : ((γ σ₁).time : ℝ) < 0 := by
    rw [hz.1]
    exact hJs hσ₁
  obtain ⟨Kmax, hK0, hKb⟩ := hK Y Z hlim φ R C hZ x₀ hx₀ (γ σ₁) hz.2.1 hz0 (a * -σ₁) hτ
  refine ⟨Kmax, hK0, fun r hr hr1 t ht => ?_⟩
  have ht₂0 : ((γ σ₁).time : ℝ) - a * -σ₁ < 0 := by
    have : 0 < a * -σ₁ := hτ
    linarith
  refine hV hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat (γ σ₁)
    (a * -σ₁) hτ hs hz0 t ht.2 Kmax _ (hO Y Z hlim φ R C hZ hI hIn hcompat Δ C₀ Rad η hcd n x₀
      hx₀ _ _ ht₂0 ((L : ℝ) + 1) r hr t) _ ?_
  rintro y ⟨hy, hyf, -, J', β, hJ'o, hJ'sub, hJ'neg, hβ, hβfl, hb, hη0, hη1⟩
  refine ⟨hy, hKb ⟨_, hy⟩ rfl, J', β, hJ'o, hJ'sub, hJ'neg, hβ, hβfl, hb, ?_⟩
  have htime : ((β t).time : ℝ) = t := (hβfl t (hJ'sub ⟨le_rfl, ht.2⟩)).1
  have hfeq := hF hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J' β hJ'o hJ'neg
    hβfl t _ ht.2 hJ'sub
  rw [hβ] at hfeq
  refine ⟨?_, ?_, ?_, hη0, hη1⟩
  · change _ ≤ ((β t).time : ℝ)
    rw [htime]
    exact ht.1
  · change ((β t).time : ℝ) ≤ _
    rw [htime]
    exact ht.2
  · change thm1569Potential R.flow n x₀ (β t) < _
    rw [hfeq]
    exact hyf

/-- **CT-2/3 over CT-F and CT-3** (CT-2 and CT-O proved). -/
theorem thm1569CutoffSectionVolume'_of_flowLineChildren {n Δ : ℕ}
    (hF : Thm1569FlowLinePotentialConstStatement'.{u} E n Δ)
    (hV : Thm1569FlowLineSliceVolumeStatement'.{u} E n Δ) :
    Thm1569CutoffSectionVolumeStatement'.{u} E n Δ :=
  thm1569CutoffSectionVolume'_of_children thm1569KernelSliceUpper thm1569CutoffSupportLtOpen hF hV

/-- **`hmass′` (`Thm1569BackwardCutoffMassStatement'`) over CT-1, CT-M, CT-F and CT-3**, with
`hP` (`thm1569PotentialSublevelPStar`), CT-2 and CT-O proved. -/
theorem thm1569BackwardCutoffMass'_of_sectionChildren {n Δ : ℕ}
    (hFTC : Thm1569CutoffFlowLineFTCStatement'.{u} E n Δ)
    (hGm : Thm1569CutoffGraphMeasurableStatement'.{u} E n Δ)
    (hF : Thm1569FlowLinePotentialConstStatement'.{u} E n Δ)
    (hV : Thm1569FlowLineSliceVolumeStatement'.{u} E n Δ) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_transportChildren hFTC hGm
    (thm1569CutoffSectionVolume'_of_flowLineChildren hF hV) thm1569PotentialSublevelPStar

end RicciFlow.Bamler.Structure
