/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PrimeCutoffMassProof
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportMovingProof

/-! # The flow-line/Fubini step for `∂_𝔱 - ∇f` (Theorem 15.69), over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (TeX l.5559–5566),
transplanted to the field `∂_𝔱 - ∇f` at TeX l.5722–5724 (proof of Theorem 15.69). This file
closes the frozen parent `Thm1569BackwardCutoffMassStatement'` (the `hmass′` binder of the
2.18 / 2.18(e) boxes) over `Thm1569PotentialSublevelPStarStatement` and three new children,
through an **open-support** form of the transport step.

## Why an open support

`sliceVolume t S` (`RicciFlowSpacetime.sliceVolume`) is an *inner* volume: the supremum over
disjoint open chart packings inside `S`. The support set `thm1569CutoffSupport … L r` of the
frozen `Thm1569CutoffTransportStatement'` contains the closed condition `f ≤ L`, so its
`sliceVolume` misses `{f = L} ∖ int{f ≤ L}`. The frozen statement therefore needs this set to be
`dg_t`-null. At a.e. point of `{f = L}` one has `∇f = 0`, `∇²f = 0`, so by (15.70)
`Ric = g/2τ` and `L - W = n/2`; for that one level `L = W + n/2` the nullity needs unique
continuation (real analyticity of the soliton, Kotschwar's local Bando theorem), an input outside
the source argument. The parent only reads the support through the inclusion into
`{0 < Rad ≤ 2r} ∩ P*`, so here the support uses the open condition `f < L + 1`
(`thm1569CutoffSupportLt`), and `P*` is taken at level `L + 1`.

## The graph and the children

`G ⊆ 𝒳_{t₂} × ℝ` (`thm1569CutoffGraph`): pairs `(y, t)` with `y ∈ ℛ_{t₂}`, `f(y) < L + 1`,
`t ∈ [t₁, t₂]`, and a flow line `β` of `∂_𝔱 - ∇f` through `y` on an open `J' ⊇ [t, t₂]` of
negative times with `0 < η_r(β t) < 1`.

* `Thm1569CutoffFlowLineFTCStatement'` (CT-1): `1 ≤ (Cst/r²) |{t : (y, t) ∈ G}|` for `y` in the
  mass set (maximal flow line, `Thm1569FlowLineCutoff`, `f` constant, gradient bound, FTC);
* `Thm1569CutoffGraphMeasurableStatement'` (CT-M): `G` is measurable;
* `Thm1569CutoffSectionVolumeStatement'` (CT-2/3): `ν(G^t) ≤ Kmax |{f < L+1, 0 < η_r < 1}|_t`
  (`ν = K dg` with `K ≤ Kmax`; `y ↦ β_y(t)` injective, open, `dg_{t₂} ≤ dg_t`).

The glue is the Markov–Tonelli layer cake `measure_le_of_section_bound`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The open support and the graph -/

section Defs

variable {I : Set ℝ}

/-- **The open support set**: the regular points `x` with `t₁ ≤ 𝔱(x) ≤ t₂`, `f(x) < Lr` and
`0 < η_r(x) < 1`. -/
def thm1569CutoffSupportLt (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) (t₁ t₂ : ℝ)
    (η : ℝ → F.regularPart → ℝ) (Lr r : ℝ) : Set F.regularPart :=
  {x | t₁ ≤ ((x : F.SpaceTime).time : ℝ) ∧ ((x : F.SpaceTime).time : ℝ) ≤ t₂ ∧
    f (x : F.SpaceTime) < Lr ∧ 0 < η r x ∧ η r x < 1}

/-- **The graph `G ⊆ 𝒳_{t₂} × ℝ`** (`t₂ = 𝔱(x) - τ`) of the cutoff argument for `∂_𝔱 - ∇f`: the
pairs `(y, t)` with `y ∈ ℛ_{t₂}`, `f(y) < Lr`, `t ∈ [t₁, t₂]`, and a flow line `β` of
`∂_𝔱 - ∇f` with `β t₂ = y` on an open set `J' ⊇ [t, t₂]` of negative times with
`0 < η_r(β t) < 1`. -/
def thm1569CutoffGraph (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) (x : F.SpaceTime)
    (τ t₁ : ℝ) (hs : (x.time : ℝ) - τ ∈ I) (η : ℝ → F.regularPart → ℝ) (Lr r : ℝ) :
    Set (F.Slice ⟨_, hs⟩ × ℝ) :=
  {p | ∃ _ : (⟨⟨_, hs⟩, p.1⟩ : F.SpaceTime) ∈ F.regularPart,
    f ⟨⟨_, hs⟩, p.1⟩ < Lr ∧ p.2 ∈ Icc t₁ ((x.time : ℝ) - τ) ∧
    ∃ (J' : Set ℝ) (β : ℝ → F.SpaceTime), IsOpen J' ∧ Icc p.2 ((x.time : ℝ) - τ) ⊆ J' ∧
      J' ⊆ Iio 0 ∧ β ((x.time : ℝ) - τ) = ⟨⟨_, hs⟩, p.1⟩ ∧ Thm1569IsFlowLine F f β J' ∧
      ∃ hb : β p.2 ∈ F.regularPart, 0 < η r ⟨_, hb⟩ ∧ η r ⟨_, hb⟩ < 1}

end Defs

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The open-support transport step -/

variable (E) in
/-- **The flow-line/Fubini step for `∂_𝔱 - ∇f` with open support.** As
`Thm1569CutoffTransportStatement'`, with the support `{t₁ ≤ 𝔱 ≤ t₂, f < L + 1, 0 < η_r < 1}`.
*Why true:* `thm1569CutoffTransportOpen'_of_children` below, over CT-1, CT-M, CT-2/3. -/
def Thm1569CutoffTransportOpenStatement' (n Δ : ℕ) : Prop :=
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
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times), ∀ L : ℕ, ∃ Cst : ℝ, 0 ≤ Cst ∧
            ∀ r : ℝ, 0 < r → r < 1 →
              thm1560NashMeasure R.flow (γ σ₁) hτ hs
                (thm1569CutoffMassSet R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁)
                  (((γ σ₂).time : ℝ) - a * -σ₂) hs η L r) ≤
              ENNReal.ofReal (Cst / r ^ 2) *
                ∫⁻ t in Icc (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁),
                  (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                    (thm1569CutoffSupportLt R.flow (thm1569Potential R.flow n x₀)
                      (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁) η
                      ((L : ℝ) + 1) r)

/-! ## The children -/

variable (E) in
/-- **CT-1: the pointwise flow-line inequality** (Bamler III, TeX l.5559–5560 for
`∂_𝔱 - ∇f`). In the setting of `Thm1569CutoffTransportStatement'` there is `Cst ≥ 0` such that
for `0 < r < 1` every `y` in the mass set (not surviving until `t₁`, `f(y) ≤ L`, `η_r(y) = 1`)
has `1 ≤ (Cst/r²) |{t : (y, t) ∈ G}|`.

*Why true.* Let `γ_y` be the maximal backward flow line of `∂_𝔱 - ∇f` through `y`, on `W ∋ t₂`
(local flow boxes `thm1569_localFlowBox`, Zorn as in `thm1569_exists_flowLine_Iio`, uniqueness
`thm1569_flowLine_eqOn`). As `y` does not survive until `t₁`, `t* = inf W ≥ t₁` and `γ_y` is
not continuable, so `η_r ∘ γ_y = 0` near `t*` (`Thm1569FlowLineCutoff`); for `t ∈ (t*, t₂]`,
`[t, t₂] ⊆ W`, so `(y, t) ∈ G` iff `0 < η_r(γ_y t) < 1` (`f(y) ≤ L < L + 1`). By (15.70)
`f` is constant along `γ_y` and `τ(|∇f|² + R) = f - W`; with `R ≥ 0` (or `|R| ≤ C r⁻²` where
`η_r > 0`, (b1) and Lemma 15.16(g)) `|∇f| ≤ √((L - W)/|t₂|) + C/r`. So `h = η_r ∘ γ_y` has
`|h'| ≤ |∂_𝔱 η_r| + |∇f||∇η_r| ≤ Cst/r²` ((b3), `r < 1`), rises from `0` to `h(t₂) = 1`, and
`one_le_mul_measureReal_of_deriv_bound` gives the claim. -/
def Thm1569CutoffFlowLineFTCStatement' (n Δ : ℕ) : Prop :=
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
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (_ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times), ∀ L : ℕ, ∃ Cst : ℝ, 0 ≤ Cst ∧
            ∀ r : ℝ, 0 < r → r < 1 →
            ∀ y ∈ thm1569CutoffMassSet R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁)
                (((γ σ₂).time : ℝ) - a * -σ₂) hs η L r,
              1 ≤ ENNReal.ofReal (Cst / r ^ 2) * volume (Prod.mk y ⁻¹'
                thm1569CutoffGraph R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁)
                  (((γ σ₂).time : ℝ) - a * -σ₂) hs η ((L : ℝ) + 1) r)

variable (E) in
/-- **CT-M: the graph is measurable.**

*Why true.* The survival domain `{(y, t) : y survives back until t}` is open in
`ℛ_{t₂} × (-∞, t₂]` (`thm1569_isOpen_survivors`, flow boxes along the compact segment), and
`(y, t) ↦ β_y(t)` is continuous on it (smooth dependence in the flow boxes); `η_r` ((b3)) and
`f` are continuous on `ℛ`, and `ℛ_{t₂}` is open in the slice. So `G` is Borel in
`𝒳_{t₂} × ℝ`, which is the product `σ`-algebra (as for `Thm1560CutoffGraphMeasurableStatement`,
proved in `thm1560CutoffGraphMeasurable`). -/
def Thm1569CutoffGraphMeasurableStatement' (n Δ : ℕ) : Prop :=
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
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (_ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times), ∀ L : ℕ, ∀ r : ℝ, 0 < r → r < 1 →
              MeasurableSet (thm1569CutoffGraph R.flow (thm1569Potential R.flow n x₀) (γ σ₁)
                (a * -σ₁) (((γ σ₂).time : ℝ) - a * -σ₂) hs η ((L : ℝ) + 1) r)

variable (E) in
/-- **CT-2/3: the time sections of the graph** (Bamler III, TeX l.5561–5566 for `∂_𝔱 - ∇f`;
Bamler II, Theorem 9.12(f)). In the setting of `Thm1569CutoffTransportStatement'` there is
`Kmax ≥ 0` such that for `0 < r < 1` and `t ∈ [t₁, t₂]`,
`ν_{γσ₁; t₂}(G^t) ≤ Kmax |{t₁ ≤ 𝔱 ≤ t₂, f < L + 1, 0 < η_r < 1}|_{g_t}`.

*Why true.* `G^t ⊆ ℛ_{t₂}` is open (as in CT-M). On `ℛ_{t₂}`, `ν = K(γσ₁; ·) dg_{t₂}`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`) and `K(γσ₁; ·) ≤ Kmax` there
(`Lem_limit_HK_bound`(a), time gap `a|σ₁| > 0`), so `ν(G^t) ≤ Kmax |G^t|_{g_{t₂}}`. The map
`Φ_t : y ↦ β_y(t)` is injective (`thm1569_flowLine_eqOn`) and open, and since
`L_{∂_𝔱 - ∇f} dg = -(R + Δf) dg = -(n/2τ) dg` (trace of (15.70)), `Φ_t^* dg_t =
(τ_t/τ_{t₂})^{n/2} dg_{t₂} ≥ dg_{t₂}` (`t ≤ t₂`). `Φ_t(G^t)` is an open subset of
`ℛ_t ∩ {f < L + 1, 0 < η_r < 1}` (`f` constant along flow lines, `𝔱(β_y t) = t ∈ [t₁, t₂]`),
whose volume is at most the inner volume `sliceVolume` of the support (compact chart packings,
`sum_compact_chart_volume_le_sliceVolume_of_isOpen`). -/
def Thm1569CutoffSectionVolumeStatement' (n Δ : ℕ) : Prop :=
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
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times), ∀ L : ℕ, ∃ Kmax : ℝ, 0 ≤ Kmax ∧
            ∀ r : ℝ, 0 < r → r < 1 →
            ∀ t ∈ Icc (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁),
              thm1560NashMeasure R.flow (γ σ₁) hτ hs ((fun y => (y, t)) ⁻¹'
                thm1569CutoffGraph R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁)
                  (((γ σ₂).time : ℝ) - a * -σ₂) hs η ((L : ℝ) + 1) r) ≤
              ENNReal.ofReal Kmax * (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                (thm1569CutoffSupportLt R.flow (thm1569Potential R.flow n x₀)
                  (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁) η
                  ((L : ℝ) + 1) r)

/-! ## The glue -/

/-- **The open-support transport step over CT-1, CT-M, CT-2/3**: the Markov–Tonelli layer cake
`measure_le_of_section_bound` with `c = Cst/r²` and `V t = Kmax |support|_t`. -/
theorem thm1569CutoffTransportOpen'_of_children {n Δ : ℕ}
    (hFTC : Thm1569CutoffFlowLineFTCStatement'.{u} E n Δ)
    (hGm : Thm1569CutoffGraphMeasurableStatement'.{u} E n Δ)
    (hSec : Thm1569CutoffSectionVolumeStatement'.{u} E n Δ) :
    Thm1569CutoffTransportOpenStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat C₀ Rad η hcd
    hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  obtain ⟨Cst, hCst0, hA⟩ := hFTC hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI
    hIn hcompat C₀ Rad η hcd hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  obtain ⟨Kmax, hK0, hV⟩ := hSec hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI
    hIn hcompat C₀ Rad η hcd hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  refine ⟨Cst * Kmax, mul_nonneg hCst0 hK0, fun r hr hr1 => ?_⟩
  have : IsProbabilityMeasure (thm1560NashMeasure R.flow (γ σ₁) hτ hs) :=
    (R.flow.markov _ _ _).isProbabilityMeasure _
  have key := measure_le_of_section_bound (thm1560NashMeasure R.flow (γ σ₁) hτ hs)
    (hGm hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat C₀ Rad η hcd
      hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L r hr hr1)
    (T := Icc (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁))
    (fun _ ⟨_, _, h, _⟩ => h) (ENNReal.ofReal (Cst / r ^ 2)) (hA r hr hr1)
    (fun t => ENNReal.ofReal Kmax * (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
      (thm1569CutoffSupportLt R.flow (thm1569Potential R.flow n x₀)
        (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁) η ((L : ℝ) + 1) r))
    (hV r hr hr1)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc] at key
  refine key.trans (mul_le_mul' ((ofReal_mul_ofReal_le_ofReal_mul _ _).trans_eq ?_) le_rfl)
  congr 1
  ring

/-- **The cutoff mass bound for `∂_𝔱 - ∇f` (`Thm1569BackwardCutoffMassStatement'`) over the
open-support transport step and the `P*` inclusion of sublevel sets** (at level `L + 1`). The
arithmetic is that of `thm1569BackwardCutoffMass'_of_children`. -/
theorem thm1569BackwardCutoffMass'_of_openTransport {n Δ : ℕ}
    (hT : Thm1569CutoffTransportOpenStatement'.{u} E n Δ)
    (hP : Thm1569PotentialSublevelPStarStatement.{u} E n) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat C₀ Rad η hcd
    hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  have hI0 : R.times = Iic 0 := hZ.2.1
  set t₁ : ℝ := ((γ σ₂).time : ℝ) - a * -σ₂ with ht₁
  set t₂ : ℝ := ((γ σ₁).time : ℝ) - a * -σ₁ with ht₂
  have ht₂0 : t₂ < 0 := by
    have h1 : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
    have h2 : σ₁ < 0 := hJs hσ₁
    rw [ht₂, h1]
    nlinarith
  obtain ⟨Cst, hCst0, hTr⟩ := hT hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn
    hcompat C₀ Rad η hcd hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  obtain ⟨A, Tm, hbase, hPs⟩ := hP Y Z hlim φ R C hZ x₀ hx₀ t₁ t₂ ht₂0 ((L : ℝ) + 1)
  obtain ⟨rbar, Cv, hrbar, hCv, hvol⟩ := hcd.2.1 x₀ hx₀ A Tm (1 / 2) (by norm_num) hbase
  have hKC : 0 ≤ Cst * Cv := mul_nonneg hCst0 hCv
  refine ⟨max (Cst * Cv * 2 ^ (Δ : ℝ)) (1 / Real.sqrt (rbar / 2)), fun r hr hr1 => ?_⟩
  by_cases hsmall : 2 * r ≤ rbar
  · have hmain := hTr r hr hr1
    have hr'pos : 0 < Real.toNNReal (2 * r) := Real.toNNReal_pos.2 (by linarith)
    have hr'coe : ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ) = 2 * r := Real.coe_toNNReal _ (by linarith)
    obtain ⟨hv1, -⟩ := hvol (Real.toNNReal (2 * r)) hr'pos (by rw [hr'coe]; exact hsmall)
    have hsub : thm1569CutoffSupportLt R.flow (thm1569Potential R.flow n x₀) t₁ t₂ η
          ((L : ℝ) + 1) r ⊆
        {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
          Rad x ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) ∧
          (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} := by
      rintro x ⟨hx1, hx2, hxf, hη0, hη1⟩
      obtain ⟨hxt, hxR⟩ := (hcd.2.2 r hr).2.1 x hη0
      refine ⟨hxt, lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr) hxR, ?_, hPs x hx1 hx2 hxf.le⟩
      change Rad x ≤ ENNReal.ofReal (2 * r)
      by_contra hc
      exact hη1.ne ((hcd.2.2 r hr).2.2.1 x hxt (not_le.1 hc).le)
    have hIcc : Icc t₁ t₂ ⊆ R.times := fun t ht => by
      rw [hI0]
      exact mem_Iic.2 (ht.2.trans ht₂0.le)
    have hr2 : 0 < r ^ 2 := by positivity
    calc thm1560NashMeasure R.flow (γ σ₁) hτ hs
          (thm1569CutoffMassSet R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁) t₁ hs η
            L r)
        ≤ ENNReal.ofReal (Cst / r ^ 2) *
            ∫⁻ t in Icc t₁ t₂, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              (thm1569CutoffSupportLt R.flow (thm1569Potential R.flow n x₀) t₁ t₂ η
                ((L : ℝ) + 1) r) := hmain
      _ ≤ ENNReal.ofReal (Cst / r ^ 2) *
            ∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} :=
        mul_le_mul' le_rfl ((lintegral_mono fun t =>
          RicciFlow.Geometry.RicciFlowSpacetime.sliceVolume_mono hsub).trans
            (lintegral_mono_set hIcc))
      _ ≤ ENNReal.ofReal (Cst / r ^ 2) *
            ENNReal.ofReal (Cv * ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ) ^ ((Δ : ℝ) - 1 / 2)) :=
        mul_le_mul' le_rfl hv1
      _ = ENNReal.ofReal (Cst / r ^ 2 * (Cv * (2 * r) ^ ((Δ : ℝ) - 1 / 2))) := by
        rw [hr'coe, ← ENNReal.ofReal_mul (div_nonneg hCst0 hr2.le)]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc Cst / r ^ 2 * (Cv * (2 * r) ^ ((Δ : ℝ) - 1 / 2))
            = Cst * Cv * ((2 * r) ^ ((Δ : ℝ) - 1 / 2) / r ^ 2) := by ring
          _ ≤ Cst * Cv * (2 ^ (Δ : ℝ) * Real.sqrt r) :=
            mul_le_mul_of_nonneg_left (rpow_two_mul_div_sq_le hr hr1 (by exact_mod_cast h3)) hKC
          _ = Cst * Cv * 2 ^ (Δ : ℝ) * Real.sqrt r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · replace hsmall := not_le.1 hsmall
    have hprob : IsProbabilityMeasure (thm1560NashMeasure R.flow (γ σ₁) hτ hs) :=
      (R.flow.markov _ _ _).isProbabilityMeasure _
    refine (prob_le_one (μ := thm1560NashMeasure R.flow (γ σ₁) hτ hs)).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : 0 < Real.sqrt (rbar / 2) := Real.sqrt_pos.2 (by linarith)
    have hsq : Real.sqrt (rbar / 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
    calc (1 : ℝ) = 1 / Real.sqrt (rbar / 2) * Real.sqrt (rbar / 2) :=
          (one_div_mul_cancel hq.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) hsq hq.le
          ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (rbar / 2)).trans (le_max_right _ _))

/-- **`hmass′` over the three transport children and the `P*` inclusion.** -/
theorem thm1569BackwardCutoffMass'_of_transportChildren {n Δ : ℕ}
    (hFTC : Thm1569CutoffFlowLineFTCStatement'.{u} E n Δ)
    (hGm : Thm1569CutoffGraphMeasurableStatement'.{u} E n Δ)
    (hSec : Thm1569CutoffSectionVolumeStatement'.{u} E n Δ)
    (hP : Thm1569PotentialSublevelPStarStatement.{u} E n) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_openTransport
    (thm1569CutoffTransportOpen'_of_children hFTC hGm hSec) hP

end RicciFlow.Bamler.Structure
