/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569EntropyConstancyProof
import RicciFlow.Bamler.Structure.Thm1560BackwardNonSurvivorProof
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof
import RicciFlow.Bamler.Structure.RegularPartSliceEngine
import RicciFlow.Bamler.Structure.Thm1569SurvivorsOpenProof
import RicciFlow.Bamler.Structure.Thm1560Thm1569NashDischarged

/-! # Theorem 15.69: backward non-survivors of `∂_𝔱 - ∇f` are null, over two named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (TeX l.5581), proof
paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724, "again as in the proof of
Theorem 15.60"), i.e. the cutoff argument of Claim 15.65 (`Cl_traj_dt_exist_unti_t_star`,
TeX l.5549–5570) with the field `∂_𝔱` replaced by `∂_𝔱 - ∇f`. This file proves the frozen child
`Thm1569BackwardNonSurvivorNullStatement` (`Thm1569EntropyConstancyProof.lean`) as
`thm1569BackwardNonSurvivorNull`, over `LimitRowRegularStarStatement` (`ℛ ⊆ ℛ*`) and two new
named children:

* `Thm1569LimitCutoffStatement` — Lemma 15.27 (`Lem_eta_r_on_RR`, TeX l.4952) on the limit, in
  the form `Thm1560IsLimitCutoff`, together with the analogue (`Thm1569FlowLineCutoff`) of its
  clause (b6) for flow lines of `∂_𝔱 - ∇f`;
* `Thm1569BackwardCutoffMassStatement` — the Fubini step and the bound `C* r^{.5}`
  (TeX l.5553–5566): for any such cutoff data, the `ν`-mass of the backward non-survivors `y`
  with `f(y) ≤ L` and `η_r(y) = 1` is `≤ C(L) √r` for `0 < r < 1`.

## The proof of the headline (as `thm1560BackwardNonSurvivorNull`)

Let `N = ℛ_{t₂} ∖ S₂`, `t₂ = (1+a)σ₁ < 0`. For `y ∈ N`, `f(y) ≤ L` for some `L ∈ ℕ`, and
`Rad(y) > 0`, so `η_r(y) = 1` for `0 < r < 1/(k+1)`, some `k ∈ ℕ` ((b2)). So `N` is a countable
union of sets each of which lies in the mass set of the second child for all small `r`, hence
has mass `≤ C √r → 0`.

## Faithfulness notes

* The source's level sets `{f ≤ F}` are kept literally: `f = thm1569Potential` is the potential
  of `ν_{x∞}`, which is invariant along the flow of `∂_𝔱 - ∇f` (by (15.70)).
* `ℛ ⊆ ℛ*` enters only as the premise `LimitRowRegularStarStatement E` of the cutoff child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Cutoffs vanishing at the start of flow lines, and the mass set -/

section Defs

variable {I : Set ℝ}

/-- **Clause (b6) of Lemma 15.27 for flow lines of `∂_𝔱 - ∇f`**: for every `r > 0`, along every
flow line `γ` of `∂_𝔱 - ∇f` on a nonempty open interval `W ⊆ (-∞, 0)` that is bounded below and
cannot be continued past its initial time `sInf W`, the cutoff `η_r` vanishes at all times of
`W` close to `sInf W`. -/
def Thm1569FlowLineCutoff (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ)
    (η : ℝ → F.regularPart → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (γ : ℝ → F.SpaceTime) (W : Set ℝ) (hfl : Thm1569IsFlowLine F f γ W),
    IsOpen W → W.OrdConnected → W.Nonempty → W ⊆ Iio 0 → BddBelow W →
    (¬ ∃ (W' : Set ℝ) (γ' : ℝ → F.SpaceTime), IsOpen W' ∧ W'.OrdConnected ∧ W ⊆ W' ∧
        sInf W ∈ W' ∧ W' ⊆ Iio 0 ∧ EqOn γ' γ W ∧ Thm1569IsFlowLine F f γ' W') →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t (ht : t ∈ W), t < sInf W + δ → η r ⟨γ t, (hfl t ht).2.1⟩ = 0

/-- **The mass set of the cutoff argument for `∂_𝔱 - ∇f`**: the points `y ∈ ℛ_{𝔱(x) - τ}` that
do not survive along `∂_𝔱 - ∇f` until time `s'`, with `f(y) ≤ L` and `η_r(y) = 1`. -/
def thm1569CutoffMassSet (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) (x : F.SpaceTime)
    (τ s' : ℝ) (hs : (x.time : ℝ) - τ ∈ I) (η : ℝ → F.regularPart → ℝ) (L : ℕ) (r : ℝ) :
    Set (F.Slice ⟨_, hs⟩) :=
  {y | y ∈ regularSlice F ⟨_, hs⟩ \ thm1569Survivors F f hs s' ∧
    ∃ hy : (⟨⟨_, hs⟩, y⟩ : F.SpaceTime) ∈ F.regularPart,
      f ⟨⟨_, hs⟩, y⟩ ≤ L ∧ η r ⟨_, hy⟩ = 1}

end Defs

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (i): Lemma 15.27 on the limit, with clause (b6) for `∂_𝔱 - ∇f`** (Bamler III,
`Lem_eta_r_on_RR`, TeX l.4952, used at TeX l.5552–5559 and, for Theorem 15.69, at
TeX l.5722–5724). In the setting of `Thm1569BackwardNonSurvivorNullStatement`, given
`ℛ ⊆ ℛ*` (`LimitRowRegularStarStatement E`), there are `C₀ > 0`, a radius `Rad` and cutoffs `η`
with `Thm1560IsLimitCutoff` and `Thm1569FlowLineCutoff` for the potential `f` of `ν_{x₀}`.

*Why true.* The data with `Thm1560IsLimitCutoff` are those of `Thm1560LimitCutoffStatement`
(Lemma 15.27 transported to `R.flow`, `Rad = r̃` of Lemma 15.16 (`Lem_tdrrm`, TeX l.4741),
`Rad > 0` on `ℛ_{<0}` by `ℛ ⊆ ℛ*`); that statement is closed over `LimitRowRegularStarStatement`
in `thm1560LimitCutoff_of_children`. For the extra clause: let `γ` be a flow line of `∂_𝔱 - ∇f`
on `W`, bounded below, not continuable past `t* = sInf W < 0`. By (15.70) `f` is constant along
`γ` (`∂_𝔱 f = |∇f|²` from the conjugate heat equation and `R + Δf = n/2τ`), and by the second line
of (15.70) and `R ≥ 0` (ancient limit) `τ|∇f|² ≤ f - W`, so `√(f - W)` is `(2√τ)⁻¹`-Lipschitz
and `|∇f|` is bounded on unit-scale neighbourhoods of `γ` near `t*`. If `η_r(γ(t_k)) > 0` for
`t_k ↘ t*`, then `Rad(γ(t_k)) ≥ r` ((b1)), so `P(γ(t_k); r)` is unscathed in `ℛ` with
`|Rm| ≤ r⁻²` (Lemma 15.16(g), the tool cited at TeX l.5522), and the backward flow line from
`γ(t_k)` exists for a time `δ(r, f(γ)) > 0` independent of `k`; by uniqueness it continues `γ`
past `t*` once `t_k - t* < δ`, a contradiction. -/
def Thm1569LimitCutoffStatement (n Δ : ℕ) : Prop :=
  LimitRowRegularStarStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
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
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          ∃ (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
            0 < C₀ ∧ Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η ∧
            Thm1569FlowLineCutoff R.flow (thm1569Potential R.flow n x₀) η

variable (E) in
/-- **Child (ii): the cutoff mass bound for `∂_𝔱 - ∇f`** (Bamler III, proof of Claim 15.65,
TeX l.5553–5566, transplanted to `∂_𝔱 - ∇f` at TeX l.5723). In the setting of
`Thm1569BackwardNonSurvivorNullStatement`, for **any** cutoff data with `Thm1560IsLimitCutoff`
and `Thm1569FlowLineCutoff`, a flow line `γ` on `J`, `a > 0`, `σ₂ ≤ σ₁` in `J` and `L ∈ ℕ`,
there is `C` with `ν_{γσ₁; t₂}({y ∈ ℛ_{t₂} ∖ S₂ : f(y) ≤ L, η_r(y) = 1}) ≤ C √r` for
`0 < r < 1`, where `t₂ = (1+a)σ₁`, `t₁ = (1+a)σ₂ ≤ t₂` and `S₂` are the survivors back until
`t₁`.

*Why true.* For `y` in the set take a maximal flow line `γ_y` through `y` (Zorn, as in
`thm1569_exists_flowLine_Iio`); as `y` does not survive until `t₁`, its interval `W` has
`t* = sInf W ≥ t₁` and `γ_y` cannot be continued past `t*`, so `η_r ∘ γ_y = 0` near `t*`
(`Thm1569FlowLineCutoff`) and `1 = η_r(y) ≤ ∫_{t*}^{t₂} |(∂_𝔱 - ∇f) η_r|(γ_y t) dt`. The
integrand vanishes unless `0 < η_r < 1`, i.e. off `{r ≤ Rad < 2r}` ((b1), (b2)), and is
`≤ C₀/r² + |∇f| C₀/r` ((b3)), with `|∇f|² ≤ (L - W)/|t₂|` along `γ_y` (`f` is constant along
`γ_y` and `τ|∇f|² ≤ f - W` by (15.70), `R ≥ 0`). For each `t ∈ [t₁, t₂]` the map
`y ↦ γ_y(t)` is injective (uniqueness, `thm1569_flowLine_eqOn`) and carries
`K(γσ₁; ·) dg_{t₂}` to `K(γ(t/(1+a)); ·) dg_t` (the trace of (15.70) gives the volume factor
`(τ_t/τ_{t₂})^{n/2}`, (15.71) the inverse factor for `K`; `ν = K dg` on `ℛ`, Bamler II
Thm 9.12(f)). By Tonelli the mass is
`≤ Kmax (C₀/r² + C_L C₀/r) ∫_{t₁}^{t₂} |{r ≤ Rad ≤ 2r} ∩ {f ≤ L} ∩ ℛ_t| dt`, with `Kmax` the
heat kernel upper bound (`Lem_limit_HK_bound`, TeX l.4639; the scale `a|t|/(1+a)` is bounded
below on `[t₁, t₂]`). By Lemma 15.12 `{f ≤ L} ∩ ℛ_{[t₁,t₂]} ⊆ P*(x₀; A, -Tm)` for large `A`,
so (a) with `ε = 1/2` and `Δ ≥ 3` bounds this by `C r^{Δ - 1/2 - 2} ≤ C √r` for `2r ≤ r̄`; for
`r̄/2 ≤ r < 1` use `ν ≤ 1`. -/
def Thm1569BackwardCutoffMassStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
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
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times), ∀ L : ℕ, ∃ Cst : ℝ,
            ∀ r : ℝ, 0 < r → r < 1 →
              thm1560NashMeasure R.flow (γ σ₁) hτ hs
                (thm1569CutoffMassSet R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁)
                  (((γ σ₂).time : ℝ) - a * -σ₂) hs η L r) ≤
              ENNReal.ofReal (Cst * Real.sqrt r)

/-! ## The headline -/

/-- **Backward non-survivors of `∂_𝔱 - ∇f` carry no `ν`-mass
(`Thm1569BackwardNonSurvivorNullStatement`), over `ℛ ⊆ ℛ*` and the two cutoff children.**
`N = ℛ_{t₂} ∖ S₂` is the union over `L, k ∈ ℕ` of the sets of `y ∈ N` with `f(y) ≤ L` and
`η_r(y) = 1` for `0 < r < 1/(k+1)` (`Rad(y) > 0`, (b2)); each lies in the mass set of child (ii)
for all small `r`, so has mass `≤ C √r → 0`. -/
theorem thm1569BackwardNonSurvivorNull {n Δ : ℕ}
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hcut : Thm1569LimitCutoffStatement.{u} E n Δ)
    (hmass : Thm1569BackwardCutoffMassStatement.{u} E n Δ) :
    Thm1569BackwardNonSurvivorNullStatement.{u} E n Δ := by
  intro _ hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
    a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hI : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hI0]; exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hcompat := thm1560_compat hZ
  obtain ⟨C₀, Rad, η, -, hcd, hfc⟩ := hcut hstar hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W
    hB hsol hsc hker hI hIn hcompat
  have hM := hmass hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat
    C₀ Rad η hcd hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs
  set f := thm1569Potential R.flow n x₀ with hf
  set ν := thm1560NashMeasure R.flow (γ σ₁) hτ hs with hν
  set N := regularSlice R.flow ⟨_, hs⟩ \
    thm1569Survivors R.flow f hs (((γ σ₂).time : ℝ) - a * -σ₂) with hN
  have ht0 : ((γ σ₁).time : ℝ) - a * -σ₁ < 0 := by
    have ht₁ : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
    have hσ₁0 : σ₁ < 0 := hJs hσ₁
    rw [ht₁]; nlinarith
  -- the pieces `A L k`
  let A : ℕ → ℕ → Set (R.flow.Slice ⟨_, hs⟩) := fun L k => {y | y ∈ N ∧
    ∃ hy : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
      f ⟨⟨_, hs⟩, y⟩ ≤ L ∧ ∀ r : ℝ, 0 < r → r < 1 / ((k : ℝ) + 1) → η r ⟨_, hy⟩ = 1}
  have hcover : N ⊆ ⋃ L, ⋃ k, A L k := by
    intro y hy
    have hyr : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := hy.1
    obtain ⟨L, hL'⟩ := exists_nat_ge (f ⟨⟨_, hs⟩, y⟩)
    have ht0' : (((⟨_, hyr⟩ : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) < 0 := ht0
    obtain ⟨r₀, hr₀, hr₀b⟩ := exists_ofReal_two_mul_le (hcd.1 ⟨_, hyr⟩ ht0')
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr₀
    exact mem_iUnion.2 ⟨L, mem_iUnion.2 ⟨k, hy, hyr, hL', fun r hr hrk =>
      (hcd.2.2 r hr).2.2.1 _ ht0' (hr₀b r (hrk.trans hk))⟩⟩
  -- each piece is null
  have hnull : ∀ L k, ν (A L k) = 0 := by
    intro L k
    obtain ⟨Cst, hCst⟩ := hM L
    have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (Cst * Real.sqrt r)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => ENNReal.ofReal (Cst * Real.sqrt r)) (𝓝 0)
          (𝓝 (ENNReal.ofReal (Cst * Real.sqrt 0))) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt)).tendsto 0
      rw [Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : (0 : ℝ) < min 1 (1 / ((k : ℝ) + 1)) := lt_min one_pos (by positivity)
    refine le_antisymm (ge_of_tendsto ht ?_) bot_le
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    refine (measure_mono fun y hy => ?_).trans
      (hCst r hr.1 (lt_of_lt_of_le hr.2 (min_le_left _ _)))
    obtain ⟨hyN, hyr, hyf, hyη⟩ := hy
    exact ⟨hyN, hyr, hyf, hyη r hr.1 (lt_of_lt_of_le hr.2 (min_le_right _ _))⟩
  exact measure_mono_null hcover
    (measure_iUnion_null fun L => measure_iUnion_null fun k => hnull L k)

/-- **Theorem 15.69, completeness (`Δ ≥ 3`)**, with the backward non-survivor child closed over
`ℛ ⊆ ℛ*` and the two cutoff children, 15.45 (b)' and radius selection discharged
(`thm1569Completeness_of_leaves'`). -/
theorem thm1569Completeness_of_cutoff {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hcut : Thm1569LimitCutoffStatement.{u} E n Δ)
    (hmass : Thm1569BackwardCutoffMassStatement.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement.{u} E n Δ)
    (hA : Thm1569EndpointLimitStatement.{u} E n Δ) :
    Thm1569CompletenessStatement.{u} E n Δ :=
  thm1569Completeness_of_leaves' hcov (thm1569BackwardNonSurvivorNull hstar hcut hmass)
    (thm1569SurvivorsOpen E) hT hA

end RicciFlow.Bamler.Structure
