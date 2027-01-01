/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffMassMoving
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportProof
import RicciFlow.Bamler.Structure.Thm1560SurvivorTransportProof

/-! # The worldline/Fubini step of Claim 15.65 with the moving base point, over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5559–5566: "every trajectory of `-∂_𝔱` starting from
`ℛ_{t₂} ∖ S₂` leaves `{η_r > 0}` before it ceases to exist"). This file proves
`Thm1560CutoffTransportMovingStatement` (`Thm1560CutoffMassMoving.lean`) over four named
children.

## The graph

`G ⊆ ℛ_{t₂} × ℝ` is the set of `(y, t)` with `K(z; y) > e^{-(L+1)}`, `t ∈ [t₁, t₂]`, `y`
surviving until `t`, and `0 < η_r(y(t)) < 1`.

## The children

* `Thm1560WorldlineCutoffFTCStatement` (the FTC along a worldline, general spacetimes): a smooth
  `f ∈ [0, 1]` with `|∂_𝔱 f| ≤ Ct`, `f(y) = 1`, vanishing near the start of the survival interval
  of `y`, which lies above `t₁`, has `1 ≤ Ct · |{t ∈ [t₁, 𝔱(y)] : 0 < f(y(t)) < 1}|`.
* `Thm1560CutoffGraphMeasurableStatement`: `G` is measurable.
* `Thm1560SurvivalSliceVolumeStatement` (`ν = K dg` and the static flow boxes): if every
  `y ∈ Q ⊆ ℛ_{t₂}` has `K(z; y) ≤ Kmax` and `y(t) ∈ S`, `S` open in `ℛ_t`, then
  `ν_{z;t₂}(Q) ≤ Kmax |S|_t`.
* `Thm1560CutoffSupportMovingOpenStatement`: the moving support set is open in each slice.

## The proof

Layer cake (`measure_le_of_section_bound`) with `c = C₀/r²`. For `y` in the mass set, (b6) on
the maximal worldline of `y` (`isMaximalWorldlineOn_survivalPoint`, starting after `t₁` by
`lt_of_mem_survivalTimes_of_not_mem`) and the FTC child bound `|G_y|` below. For `t ∈ [t₁, t₂]`
the section `G^t` maps into the moving support set: `K(z(t + τ); y(t)) = K(z; y)`
(`thm1560_kernel_survivalPoint_eq`), which is where the moving base point is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The graph of the cutoff argument -/

/-- **The graph `G ⊆ ℛ_{t₂} × ℝ`** (`t₂ = 𝔱(z) - τ`): the pairs `(y, t)` with `y ∈ ℛ_{t₂}`,
`K(z; y) > e^{-(L+1)}`, `t ∈ [t₁, t₂]`, `y` surviving until `t`, and `0 < η_r(y(t)) < 1`. -/
def thm1560CutoffGraph {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (z : F.regularPart) (τ t₁ : ℝ) (hs : ((z : F.SpaceTime).time : ℝ) - τ ∈ I)
    (η : ℝ → F.regularPart → ℝ) (L : ℕ) (r : ℝ) : Set (F.Slice ⟨_, hs⟩ × ℝ) :=
  {p | ∃ hy : (⟨⟨_, hs⟩, p.1⟩ : F.SpaceTime) ∈ F.regularPart,
    Real.exp (-((L : ℝ) + 1)) < F.regularPartHeatKernel z ⟨⟨_, hs⟩, p.1⟩ ∧
    p.2 ∈ Icc t₁ (((z : F.SpaceTime).time : ℝ) - τ) ∧
    p.2 ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes ⟨_, hy⟩ ∧
    0 < η r ((thm1560Spacetime F hI hIn hcompat).survivalPoint ⟨_, hy⟩ p.2) ∧
    η r ((thm1560Spacetime F hI hIn hcompat).survivalPoint ⟨_, hy⟩ p.2) < 1}

/-! ## The children -/

/-- **Child: the FTC along a worldline** (Bamler III, l.5559–5560). On a Ricci flow spacetime,
let `f ∈ [0, 1]` be smooth with `|∂_𝔱 f| ≤ Ct` (`IsSmoothWithGradientTimeBounds`), `f(y) = 1`,
the survival interval `W` of `y` above `t₁ ≤ 𝔱(y)`, and `f(y(t)) = 0` for `t ∈ W`,
`t < inf W + δ`. Then `1 ≤ Ct · |{t ∈ [t₁, 𝔱(y)] ∩ W : 0 < f(y(t)) < 1}|`.

*Why true.* `h = f ∘ y` is differentiable at interior points of `W` with `|h'| ≤ Ct` (in a chart
along the worldline, `h(s) = w(p, s)` near `s`, both sides). Some `t₀ ∈ W` has `h(t₀) = 0`
(`W` is bounded below), so `1 = h(𝔱 y) - h(t₀) = ∫_{t₀}^{𝔱 y} h' ≤ Ct |{h' ≠ 0}|`, and `h' = 0`
wherever `h ∈ {0, 1}` (an interior extremum of `h ∈ [0, 1]`). -/
def Thm1560WorldlineCutoffFTCStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜) (f : 𝓜 → ℝ) (Cx Ct : ℝ),
    IsSmoothWithGradientTimeBounds 𝓢 f Cx Ct → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
    ∀ (y : 𝓜) (t₁ : ℝ), t₁ ≤ 𝓢.time y → ∀ δ : ℝ, 0 < δ →
      (∀ t ∈ 𝓢.survivalTimes y, t₁ < t) →
      (∀ t ∈ 𝓢.survivalTimes y, t < sInf (𝓢.survivalTimes y) + δ →
        f (𝓢.survivalPoint y t) = 0) →
      f y = 1 →
      1 ≤ ENNReal.ofReal Ct * volume {t : ℝ | t ∈ Icc t₁ (𝓢.time y) ∧
        t ∈ 𝓢.survivalTimes y ∧ 0 < f (𝓢.survivalPoint y t) ∧ f (𝓢.survivalPoint y t) < 1}

variable (E) in
/-- **Child: the graph is measurable.**

*Why true.* The survival domain `{(y, t) : y survives until t}` is open in `ℛ_{t₂} × I`
(flow boxes along the compact segment), `(y, t) ↦ η_r(y(t))` is continuous on it ((b3)),
`K(z; ·)` is continuous on `ℛ_{t₂}` (`τ > 0`), and `ℛ_{t₂}` is open in the slice; so `G` is
Borel in `𝒳_{t₂} × ℝ`, which is the product `σ`-algebra (both factors separable metric). -/
def Thm1560CutoffGraphMeasurableStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (Δ : ℕ) (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
        ∀ (z : R.flow.regularPart) (τ t₁ : ℝ), 0 < τ →
        ∀ (hs : ((z : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times) (L : ℕ) (r : ℝ), 0 < r →
          MeasurableSet (thm1560CutoffGraph R.flow hI hIn hcompat z τ t₁ hs η L r)

variable (E) in
/-- **Child: kernel mass against slice volume along survival** (Bamler II, Theorem 9.12(f), and
the static flow boxes of `Ric = 0`). For `a < t ≤ t₂ = 𝔱(z) - τ`, `𝔱(z) < 0`, an open subset
`S` of `ℛ_t` and `Q ⊆ ℛ_{t₂}` whose points `y` have `K(z; y) ≤ Kmax`, survive until `t` and have
`y(t) ∈ S`: `ν_{z;t₂}(Q) ≤ Kmax |S|_{g_t}`.

*Why true.* `Q ⊆ P = {y ∈ ℛ_{t₂} : y(t) ∈ S, K(z; y) ≤ Kmax}`, a Borel set. On `ℛ_{t₂}`,
`ν = K(z; ·) dg_{t₂}` (`comap_kernel_eq_withDensity_regularPartHeatKernel`), so
`ν(P) ≤ Kmax |P|_{g_{t₂}}`. The survival map `y ↦ y(t)` is injective and, in flow-box charts
with the static metric (`thm1560_metric_eq_of_ricciFlat`), volume preserving; its image of the
open set `{y : y(t) ∈ S}` is an open subset of `S`, whose volume is approximated by disjoint
compact chart packings (`sum_compact_chart_volume_le_sliceVolume_of_isOpen`). -/
def Thm1560SurvivalSliceVolumeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (z : R.flow.regularPart) (τ : ℝ) (hτ : 0 < τ)
        (hs : ((z : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times),
        a < ((z : R.flow.SpaceTime).time : ℝ) - τ → ((z : R.flow.SpaceTime).time : ℝ) < 0 →
        ∀ t : ℝ, a < t → t ≤ ((z : R.flow.SpaceTime).time : ℝ) - τ →
        ∀ (Kmax : ℝ) (S : Set R.flow.regularPart),
          IsOpen (((↑) : (thm1560Spacetime R.flow hI hIn hcompat).slice t →
            R.flow.regularPart) ⁻¹' S) →
        ∀ Q : Set (R.flow.Slice ⟨_, hs⟩),
          (∀ y ∈ Q, ∃ hy : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
            R.flow.regularPartHeatKernel z ⟨⟨_, hs⟩, y⟩ ≤ Kmax ∧
            t ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes ⟨_, hy⟩ ∧
            (thm1560Spacetime R.flow hI hIn hcompat).survivalPoint ⟨_, hy⟩ t ∈ S) →
          thm1560NashMeasure R.flow z hτ hs Q ≤
            ENNReal.ofReal Kmax * (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t S

variable (E) in
/-- **Child: the moving support set is open in each slice.**

*Why true.* In the slice `ℛ_t` the time conditions are constant, `x ↦ K(z(t + τ); x)` is
continuous on `ℛ_t` (`continuousAt_regularPartHeatKernel`, `t < t + τ`), and `η_r` is continuous
on `ℛ_t` (smooth in charts, (b3); chart slice maps are open embeddings). -/
def Thm1560CutoffSupportMovingOpenStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (Δ : ℕ) (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
        ∀ (z : R.flow.regularPart) (τ t₁ t₂ : ℝ), 0 < τ → ∀ (L : ℕ) (r : ℝ), 0 < r →
        ∀ t : ℝ, IsOpen (((↑) : (thm1560Spacetime R.flow hI hIn hcompat).slice t →
          R.flow.regularPart) ⁻¹'
            thm1560CutoffSupportMoving R.flow hI hIn hcompat z τ t₁ t₂ η L r)

/-! ## The real analysis -/

/-- `ofReal a · ofReal b ≤ ofReal (b a)` for all real `a, b`. -/
theorem ofReal_mul_ofReal_le_ofReal_mul (a b : ℝ) :
    ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal (b * a) := by
  rcases le_total 0 a with ha | ha
  · rw [mul_comm b a, ENNReal.ofReal_mul ha]
  · rw [ENNReal.ofReal_of_nonpos ha, zero_mul]
    exact zero_le

/-! ## The headline -/

/-- **The worldline/Fubini step with the moving base point
(`Thm1560CutoffTransportMovingStatement`), over its four children.** -/
theorem thm1560CutoffTransportMoving {n Δ : ℕ}
    (hFTC : Thm1560WorldlineCutoffFTCStatement.{u})
    (hGm : Thm1560CutoffGraphMeasurableStatement.{u} E)
    (hVol : Thm1560SurvivalSliceVolumeStatement.{u} E)
    (hOpen : Thm1560CutoffSupportMovingOpenStatement.{u} E) :
    Thm1560CutoffTransportMovingStatement.{u} E n Δ := by
  intro _ hn _ hL hCS h3 Y Z hlim hRE φ R C hZ a M hlt hSet hRic hK hI hIn hcompat C₀ Rad η hcd
    z τ s' hτ hsz hza hsa hz0 hs0 hle hs L r hr Kmax hKmax
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  have hI0 : R.times = Iic 0 := hZ.2.1
  have : IsProbabilityMeasure (thm1560NashMeasure R.flow (z : R.flow.SpaceTime) hτ hs) :=
    (R.flow.markov _ _ _).isProbabilityMeasure _
  have hcr := hcd.2.2 r hr
  have key := measure_le_of_section_bound
    (thm1560NashMeasure R.flow (z : R.flow.SpaceTime) hτ hs)
    (A := thm1560CutoffMassSet R.flow hI hIn hcompat z τ s' hs η L r)
    (hGm Y Z hlim φ R C hZ hI hIn hcompat Δ C₀ Rad η hcd z τ (s' - τ) hτ hs L r hr)
    (T := Icc (s' - τ) (((z : R.flow.SpaceTime).time : ℝ) - τ))
    (fun p ⟨_, _, h, _⟩ => h) (ENNReal.ofReal (C₀ / r ^ 2)) ?hA
    (fun t => ENNReal.ofReal Kmax * 𝓢.sliceVolume t
      (thm1560CutoffSupportMoving R.flow hI hIn hcompat z τ (s' - τ)
        (((z : R.flow.SpaceTime).time : ℝ) - τ) η L r)) ?hV
  case hA =>
    rintro y ⟨⟨-, hyns⟩, hy, hyK, hyη⟩
    set y' : R.flow.regularPart := ⟨_, hy⟩ with hy'
    have hns : s' - τ ∉ 𝓢.survivalTimes y' := fun h => hyns ⟨hy, h⟩
    have hyt : 𝓢.time y' = ((z : R.flow.SpaceTime).time : ℝ) - τ := rfl
    have ht₁le : s' - τ ≤ 𝓢.time y' := by rw [hyt]; linarith
    have ht₁lt : s' - τ < 𝓢.time y' := lt_of_le_of_ne ht₁le fun h =>
      hns (h ▸ 𝓢.time_mem_survivalTimes y')
    have hW : ∀ w ∈ 𝓢.survivalTimes y', s' - τ < w := fun w hw =>
      lt_of_mem_survivalTimes_of_not_mem ht₁lt hns hw
    have ht₁I : s' - τ ∈ R.times := by rw [hI0]; exact mem_Iic.2 (by linarith)
    obtain ⟨δ, hδ, hδη⟩ := hcr.2.2.2.2.2 (𝓢.survivalPoint y') (𝓢.survivalTimes y')
      (isMaximalWorldlineOn_survivalPoint y') ⟨s' - τ, ht₁I, hW⟩
    have h1 := hFTC 𝓢 (η r) (C₀ / r) (C₀ / r ^ 2) hcr.2.2.2.1 hcr.1 y' (s' - τ) ht₁le δ hδ hW
      hδη hyη
    refine h1.trans (mul_le_mul' le_rfl (measure_mono fun t ht => ?_))
    obtain ⟨htI, htW, hη0, hη1⟩ := ht
    refine ⟨hy, ?_, htI, htW, hη0, hη1⟩
    calc Real.exp (-((L : ℝ) + 1)) < Real.exp (-(L : ℝ)) := Real.exp_lt_exp.2 (by linarith)
      _ ≤ _ := hyK
  case hV =>
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    refine hVol Y Z hlim φ R C hZ a hRic hI hIn hcompat z τ hτ hs hza hz0 t (by linarith) ht2
      Kmax _ (hOpen Y Z hlim φ R C hZ hI hIn hcompat Δ C₀ Rad η hcd z τ (s' - τ)
        (((z : R.flow.SpaceTime).time : ℝ) - τ) hτ L r hr t) _ ?_
    rintro y ⟨hy, hyK, -, htW, hη0, hη1⟩
    set y' : R.flow.regularPart := ⟨_, hy⟩ with hy'
    have htime : ((𝓢.survivalPoint y' t : R.flow.SpaceTime).time : ℝ) = t :=
      𝓢.time_survivalPoint htW
    have hzs : t + τ ∈ 𝓢.survivalTimes z := (𝓢.ordConnected_survivalTimes z).out hsz
      (𝓢.time_mem_survivalTimes z) ⟨by linarith, by
        change t + τ ≤ ((z : R.flow.SpaceTime).time : ℝ); linarith⟩
    have hKeq := thm1560_kernel_survivalPoint_eq hI0 hI hIn hcompat hK z y' (t := t + τ)
      (σ' := t) (by change ((z : R.flow.SpaceTime).time : ℝ) - τ < _; linarith) hzs
      (by change t = ((z : R.flow.SpaceTime).time : ℝ) - τ + (t + τ - _); ring) htW
      (by change a < ((z : R.flow.SpaceTime).time : ℝ) - τ; exact hza) (by linarith) hz0
      (by linarith)
    refine ⟨hy, hKmax y' (by change s' - τ ≤ ((z : R.flow.SpaceTime).time : ℝ) - τ; linarith)
      le_rfl, htW, ?_⟩
    refine ⟨by rw [htime]; exact ht1, by rw [htime]; exact ht2, by rw [htime]; exact hzs, ?_,
      hη0, hη1⟩
    rw [htime, hKeq]
    exact hyK
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc] at key
  exact key.trans (mul_le_mul' (ofReal_mul_ofReal_le_ofReal_mul _ _) le_rfl)

/-! ## The cutoff mass bound over the moving children -/

/-- **`Thm1560BackwardCutoffMassStatement` over the uniform Gaussian bound, the worldline `P*`
containment and the four children of the moving transport step.** -/
theorem thm1560BackwardCutoffMass_of_transportChildren {n Δ : ℕ}
    (hGP : Thm1560LimitGaussianUpperPStarStatement.{u} E)
    (hWP : Thm1560WorldlinePStarStatement.{u} E)
    (hFTC : Thm1560WorldlineCutoffFTCStatement.{u})
    (hGm : Thm1560CutoffGraphMeasurableStatement.{u} E)
    (hVol : Thm1560SurvivalSliceVolumeStatement.{u} E)
    (hOpen : Thm1560CutoffSupportMovingOpenStatement.{u} E) :
    Thm1560BackwardCutoffMassStatement.{u} E n Δ :=
  thm1560BackwardCutoffMass_of_pStar hGP hWP (thm1560CutoffTransportMoving hFTC hGm hVol hOpen)

end RicciFlow.Bamler.Structure
