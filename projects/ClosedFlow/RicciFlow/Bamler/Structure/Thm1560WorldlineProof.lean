/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560Static
import RicciFlow.Bamler.Structure.NashSupportRowPrime
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import RicciFlow.Bamler.Spacetime.FlowBox
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # Claim 15.65: completeness of `∂_𝔱` on `(a, 0)`, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5512, proof l.5520–5572) in the proof of Theorem 15.60,
with Theorem 15.45(b),(c) (`Thm_NN_in_limit`, l.5245), Lemma 15.16(g) (`Lem_tdrrm_g`,
l.4752), Lemma 15.27 (`Lem_eta_r_on_RR`) and `Prop_L_infty_HK_bound` (l.1981).

## Reading

The frozen child `Thm1560WorldlineStatement` (`Thm1560Static.lean`) asks for a worldline
`γ : (a, 0) → ℛ` through every `x ∈ ℛ_{(a,0)}`. Its chart charts are compatible (the limit is
`H_n`-concentrated, `thm1560_compat`), so `ℛ` is a Ricci flow spacetime `𝓢 = thm1560Spacetime`
and the maximal trajectory of `∂_𝔱` through `x` is its survival map on the interval
`I'_x = 𝓢.survivalTimes x` (Bamler II, Definition 9.3). Claim 15.65 is `(a, 0) ⊆ I'_x`.

## Proof (glue, proved here)

1. `thm1560Worldlines_of_survival`: `(a, 0) ⊆ I'_x` for all `x` gives the frozen conclusion,
   with `γ = x(·)`: the survival map follows every chart line
   (`survivalPoint_eq_chart_of_mem_times`).
2. `ioo_subset_of_uniform`: the elementary maximal-trajectory argument. If `I'_x` contains
   `t(x)` and, with one `δ > 0`, the window `(t - δ, t + δ) ∩ (a, 0)` around each of its times in
   `(a, 0)`, then `(a, 0) ⊆ I'_x`.
3. The uniform `δ = (ε₀ r)²`: 15.45(c) gives `r ≤ 1` with `𝒩_x(r²) ≥ -ε₀`
   (`Thm1560SmallScaleNashStatement`); `𝒩_{x(t)}(r²) = 𝒩_x(r²)` along the worldline
   (`Thm1560NashConstancyStatement`, applied on the wider window `(a - 1, 0)` so that the base
   times `t - r²` stay in a window); and at every point `y` with `𝒩_y(r²) ≥ -ε₀`, `y` survives on
   `(t(y) - (ε₀ r)², t(y) + (ε₀ r)²) ∩ (-∞, 0)` (`Thm1560LocalSurvivalStatement`, from
   15.45(b)', Lemma 15.16(g) and the kernel identity). Survival composes (`survivesTo_trans`).

## Children

* `Lem1516gStatement E` — Lemma 15.16(g) for the radius `R` of 15.45(b)' (frozen here).
* `Thm1560NashConstancyStatement E n Δ` — 𝒩 constant along worldlines (over Lemma 15.27).
* `Thm1560LocalSurvivalStatement E n Δ` — local two-sided survival (over 15.45(b)', 15.16(g),
  the sibling children `Thm1560RicciFlatStatement`, `Thm1560KernelIdentityStatement`).
* `Thm1560SmallScaleNashStatement E n Δ` — Theorem 15.45(c) on the limit.

## Refutation notes

* The null condition `eq_dnu_SS_0_condition` of 15.45(b) is discharged at `Δ ≥ 3` by
  Theorem 15.28(b) (`Thm1528NullSliceEveryStatement`), which is why `3 ≤ Δ` and
  `CanonicalSplittingRegularity n Δ` are hypotheses of the two children that use 15.45.
* Lemma 15.16(g) has `0 < r̃(x)` as a hypothesis here (it is Lemma 15.16(c) on `R*`), and
  `T* ≤ r̃²` in `ℝ≥0∞` (so `r̃ = ∞` is allowed, as for flat `ℝⁿ`). The death clause is read as
  `t(x) + T* ∉ I'_z`, the reading of `not_survives_of_extendedOpenParabolicNbhd`.
* Lemma 15.16(g) assumes `BddAbove I_∞` (see its docstring): without it the real-valued `T*`
  makes the statement false at `r̃ = ∞` (flat space-time with unbounded future).
* Nash constancy uses base times `t - τ > a` in the window it is given; the glue therefore
  applies it on the window `(a - 1, 0)`, obtained from `exists_setting_restrict`, with `r ≤ 1`.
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

/-! ## The regular part of the limit as a Ricci flow spacetime -/

/-- `(-∞, 0]` is a non-degenerate interval. -/
theorem thm1560_nontrivial_Iic : (Iic (0 : ℝ)).Nontrivial :=
  ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩

/-- The regular part of a flow over `(-∞, 0]` with compatible regular charts, as a Ricci flow
spacetime (Bamler II, Theorem 9.12(a)). -/
abbrev thm1560Spacetime {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) :
    RicciFlow.Geometry.RicciFlowSpacetime I F.regularPart :=
  F.regularPartSpacetime hI hIn hcompat

/-- **The regular charts of an `𝔽`-limit are compatible**: the limit flow is
`H_n`-concentrated (`CompactnessBounds`), so chart transitions are time independent. -/
theorem thm1560_compat [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) :
    ∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
  RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated)

/-- Survival composes (journal Definition 9.3). -/
theorem thm1560_survivesTo_trans {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜} {x w w' : 𝓜} {t₁ t₂ : ℝ}
    (h₁ : 𝓢.SurvivesTo x t₁ w) (h₂ : 𝓢.SurvivesTo w t₂ w') : 𝓢.SurvivesTo x t₂ w' := by
  have hw : 𝓢.time w = t₁ := h₁.time_eq
  have hx : 𝓢.SurvivesTo w (𝓢.time x) x := by
    obtain ⟨γ, hγ, hγx, hγw⟩ := h₁
    exact ⟨γ, by rw [hw, uIcc_comm]; exact hγ, by rw [hw]; exact hγw, hγx⟩
  exact ⟨𝓢.survivalPoint w, RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint
    ((𝓢.ordConnected_survivalTimes w).uIcc_subset hx.mem_survivalTimes h₂.mem_survivalTimes),
    hx.survivalPoint_eq, h₂.survivalPoint_eq⟩

/-- The survival times of `x(t)` are survival times of `x`. -/
theorem thm1560_survivalTimes_subset {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜} {x : 𝓜} {t : ℝ}
    (ht : t ∈ 𝓢.survivalTimes x) : 𝓢.survivalTimes (𝓢.survivalPoint x t) ⊆ 𝓢.survivalTimes x :=
  fun _ ⟨_, hs⟩ =>
    (thm1560_survivesTo_trans
      (RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_survivalPoint ht) hs).mem_survivalTimes

/-! ## Step 1: survival on `(a, 0)` gives the frozen conclusion -/

/-- **Survival on `(a, 0)` gives the worldlines of `Thm1560Worldlines`**, with `γ = x(·)`. -/
theorem thm1560Worldlines_of_survival {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (hsurv : ∀ (x : F.regularPart), ((x : F.SpaceTime).time : ℝ) ∈ Ioo a 0 →
      Ioo a 0 ⊆ (thm1560Spacetime F hI hIn hcompat).survivalTimes x) :
    Thm1560Worldlines F a := by
  intro x hx
  let x' : F.regularPart := ⟨x, hx.1⟩
  have hS := hsurv x' ⟨hx.2.1, hx.2.2⟩
  refine ⟨fun t => ((thm1560Spacetime F hI hIn hcompat).survivalPoint x' t : F.SpaceTime),
    fun t => ?_, fun t => ((thm1560Spacetime F hI hIn hcompat).survivalPoint x' t).2,
    fun t ht => ?_, ?_⟩
  · exact (thm1560Spacetime F hI hIn hcompat).time_survivalPoint (hS t.2)
  · have h1 : (t : ℝ) = (thm1560Spacetime F hI hIn hcompat).time x' := ht
    have h2 : (thm1560Spacetime F hI hIn hcompat).survivalPoint x' (t : ℝ) = x' := by
      rw [h1]
      exact (thm1560Spacetime F hI hIn hcompat).survivalPoint_time x'
    exact congrArg Subtype.val h2
  · intro c t p ht hint heq
    have hφ : c.toRegularPartChart ∈ (thm1560Spacetime F hI hIn hcompat).atlas := ⟨c, rfl⟩
    have htφ : (t : ℝ) ∈ c.toRegularPartChart.times :=
      ⟨ht, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)⟩
    have hp : (thm1560Spacetime F hI hIn hcompat).survivalPoint x' t =
        c.toRegularPartChart (p, ⟨t, htφ⟩) := Subtype.ext heq
    filter_upwards [isOpen_interior.mem_nhds hint] with σ hσ hσa hσ'
    have hσφ : σ ∈ c.toRegularPartChart.times :=
      ⟨hσ', mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hσ)⟩
    exact congrArg Subtype.val
      (RicciFlow.Geometry.RicciFlowSpacetime.survivalPoint_eq_chart_of_mem_times hφ htφ hp hσφ)

/-! ## Step 2: the maximal-trajectory argument -/

/-- Forward half of `ioo_subset_of_uniform`. -/
private theorem ioo_subset_of_uniform_fwd {S : Set ℝ} {a b x δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Ioo a b) (hxS : x ∈ S)
    (h : ∀ t ∈ S ∩ Ioo a b, Ioo (t - δ) (t + δ) ∩ Ioo a b ⊆ S) (k : ℕ) :
    ∀ s ∈ Ioo a b, x ≤ s → s ≤ x + k * (δ / 2) → s ∈ S := by
  induction k with
  | zero =>
    intro s _ h1 h2
    have : s = x := le_antisymm (by simpa using h2) h1
    exact this ▸ hxS
  | succ k ih =>
    intro s hs h1 h2
    by_cases hk : s ≤ x + k * (δ / 2)
    · exact ih s hs h1 hk
    · push_cast at h2
      set s' := max x (s - δ / 2) with hs'
      have hx1 : x ≤ s' := le_max_left _ _
      have hx2 : s - δ / 2 ≤ s' := le_max_right _ _
      have hs's : s' ≤ s := max_le h1 (by linarith)
      have hs'k : s' ≤ x + k * (δ / 2) := by
        refine max_le ?_ (by linarith)
        have : (0 : ℝ) ≤ k * (δ / 2) := by positivity
        linarith
      have hs'I : s' ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hs.2]⟩
      have hs'S := ih s' hs'I hx1 hs'k
      exact h s' ⟨hs'S, hs'I⟩ ⟨⟨by linarith, by linarith⟩, hs⟩

/-- Backward half of `ioo_subset_of_uniform`. -/
private theorem ioo_subset_of_uniform_bwd {S : Set ℝ} {a b x δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Ioo a b) (hxS : x ∈ S)
    (h : ∀ t ∈ S ∩ Ioo a b, Ioo (t - δ) (t + δ) ∩ Ioo a b ⊆ S) (k : ℕ) :
    ∀ s ∈ Ioo a b, s ≤ x → x - k * (δ / 2) ≤ s → s ∈ S := by
  induction k with
  | zero =>
    intro s _ h1 h2
    have : s = x := le_antisymm h1 (by simpa using h2)
    exact this ▸ hxS
  | succ k ih =>
    intro s hs h1 h2
    by_cases hk : x - k * (δ / 2) ≤ s
    · exact ih s hs h1 hk
    · push_cast at h2
      set s' := min x (s + δ / 2) with hs'
      have hx1 : s' ≤ x := min_le_left _ _
      have hx2 : s' ≤ s + δ / 2 := min_le_right _ _
      have hs's : s ≤ s' := le_min h1 (by linarith)
      have hs'k : x - k * (δ / 2) ≤ s' := by
        refine le_min ?_ (by linarith)
        have : (0 : ℝ) ≤ k * (δ / 2) := by positivity
        linarith
      have hs'I : s' ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hx.2]⟩
      have hs'S := ih s' hs'I hx1 hs'k
      exact h s' ⟨hs'S, hs'I⟩ ⟨⟨by linarith, by linarith⟩, hs⟩

/-- **The maximal-trajectory argument.** A set `S` containing `x ∈ (a, b)` and, with one
`δ > 0`, the window `(t - δ, t + δ) ∩ (a, b)` around each of its points in `(a, b)`, contains
`(a, b)`. -/
theorem ioo_subset_of_uniform {S : Set ℝ} {a b x δ : ℝ} (hδ : 0 < δ) (hx : x ∈ Ioo a b)
    (hxS : x ∈ S) (h : ∀ t ∈ S ∩ Ioo a b, Ioo (t - δ) (t + δ) ∩ Ioo a b ⊆ S) :
    Ioo a b ⊆ S := by
  intro s hs
  obtain ⟨k, hk⟩ := exists_nat_ge (|s - x| / (δ / 2))
  have hk' : |s - x| ≤ k * (δ / 2) := by
    rwa [div_le_iff₀ (by positivity)] at hk
  rcases le_total x s with hxs | hsx
  · refine ioo_subset_of_uniform_fwd hδ hx hxS h k s hs hxs ?_
    rw [abs_of_nonneg (by linarith)] at hk'
    linarith
  · refine ioo_subset_of_uniform_bwd hδ hx hxS h k s hs hsx ?_
    rw [abs_of_nonpos (by linarith)] at hk'
    linarith

/-! ## The children -/

variable (E) in
/-- **Child: Lemma 15.16(g) (`Lem_tdrrm_g`, Bamler III l.4752) for the radius of 15.45(b)'.**
In the setting of `Thm1545bStatement'` (pairs `P` in `Setting`, restriction-branch support rows
`ρ` with bounded pole times) let `R` be a radius with the defining property `Lem_tdrrm` (a) of
`r̃` (the same hypothesis as in `Thm1545bStatement'`, so the same `r̃`). For `x ∈ R*` below a
later limit time with `0 < r̃(x)` (Lemma 15.16(c)) there is `T* ∈ (0, r̃(x)²]` such that the open
two-sided neighbourhood `P° = P°(x; r̃(x), -r̃(x)², T*)` lies in `R*` and is unscathed, and, if
`T* < r̃(x)²` and `t(x) + T*` is below a later time, no point of `P°` survives until
`t(x) + T*`, and for every `x''` with `t(x'') > t(x) + T*` and `r' < r̃(x)`,
`sup_{B(x, r')(t)} K(x''; ·) → 0` as `t ↗ t(x) + T*`.

*Source and why true.* This is the printed (g) (proof l.4830, l.4844: Bamler II,
`SYNConvParabNbhd`, applied to the smooth convergence on `R*`, `T*` the maximal survival time
of `B(x, r̃(x))`, capped at `r̃(x)²`). The defining property (a) determines `R` below the final
time, so `R` is the `r̃` of the lemma for this family.

*Readings.* `T*` is real, so the limit times are assumed bounded above (`I_∞ ⊆ (-∞, 0]` in the
source; the windows `(a, 0)` qualify): without this, `r̃ = ∞` on flat `ℝⁿ × ℝ` would force a
finite `T*` with a death clause that fails. With the bound, `r̃(x) = ∞` is covered by
`T* = sup I_∞ - t(x)`, for which the death clause is vacuous. -/
def Lem1516gStatement [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) → BddAbove (I none) →
    ∀ R : (P none).flow.SpaceTime → ℝ≥0∞,
      (∀ X : ∀ o, (P o).flow.SpaceTime, (∃ s ∈ I none, ((X none).time : ℝ) < s) →
        C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
        Tendsto (fun k => (ρ k).radius (X (some k))) atTop (𝓝 (R (X none)))) →
    ∀ x : (P none).flow.SpaceTime,
      x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
      (∃ s ∈ I none, (x.time : ℝ) < s) → 0 < R x →
      ∀ h : x ∈ (P none).flow.regularPart, ∃ Tstar : ℝ, 0 < Tstar ∧
        ENNReal.ofReal Tstar ≤ R x ^ 2 ∧
        let 𝓢 := (P none).flow.regularPartSpacetime (hS.ordConnected_times none) (hIn none)
          (hS.regularPartsCompatible' none)
        Subtype.val '' 𝓢.extendedOpenParabolicNbhd ⟨x, h⟩ (R x) Tstar ⊆
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
          𝓢.IsExtendedOpenUnscathed ⟨x, h⟩ (R x) Tstar ∧
          (ENNReal.ofReal Tstar < R x ^ 2 → (∃ s ∈ I none, (x.time : ℝ) + Tstar < s) →
            (∀ z ∈ 𝓢.extendedOpenParabolicNbhd ⟨x, h⟩ (R x) Tstar,
              (x.time : ℝ) + Tstar ∉ 𝓢.survivalTimes z) ∧
            ∀ x'' : (P none).flow.SpaceTime, (x.time : ℝ) + Tstar < x''.time →
              ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < R x →
                𝓢.SupTendstoZero (𝓢.sliceBall ⟨x, h⟩ r') ((x.time : ℝ) + Tstar)
                  (fun z => (P none).flow.regularPartHeatKernel x'' z))

variable (E) in
/-- **Child: the pointed Nash entropy is constant along worldlines** (Bamler III, proof of
Claim 15.65, l.5522–5572, `eq_need_show_dt_NN_0`). In the setting of Theorem 15.60 at `Δ ≥ 3`
with Lemma 15.27, on a window `(a, 0)` where `Ric = 0` and `eq_K_dt_invariant` hold: if `x ∈ ℛ`
survives until `t`, both `t(x)` and `t` are in `(a + τ, 0)`, then `𝒩_{x(t)}(τ) = 𝒩_x(τ)`.

*Why true.* Write `K(γ(𝔱(y) + τ); y) = (4πτ)^{-n/2} e^{-f(y)}` on `ℛ_{[t₁, t₂]}`. By
`eq_K_dt_invariant`, `∂_𝔱 f = 0`, and `f ≥ -C` by `Prop_L_infty_HK_bound`. The points of
`ℛ_{t₁}` surviving until `t₂` map onto those of `ℛ_{t₂}` surviving back to `t₁`, preserving
`e^{-f} dg` (`Ric = 0`, so `dg` is preserved too); the non-surviving parts have
`∫ e^{-f} dg ≤ lim_r C* r^{.5} = 0` by the cutoffs `η_r` of Lemma 15.27 ((a), (b3): here
`Δ ≥ 3` is used), and `ℛ_t` has full `ν`-measure (Thm 15.28(b), `Δ ≥ 3`). Fubini gives
`∫ f e^{-f}` equal at `t₁` and `t₂`, which is the constancy of `𝒩` (the integrability of the
two integrands is also equivalent, so the junk value of `limitPointedNash` agrees as well). -/
def Thm1560NashConstancyStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560KernelIdentity R.flow a →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (x : R.flow.regularPart) (τ t : ℝ), 0 < τ →
        t ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes x →
        a < ((x : R.flow.SpaceTime).time : ℝ) - τ → a < t - τ →
        ((x : R.flow.SpaceTime).time : ℝ) < 0 → t < 0 →
        limitPointedNash R.flow n
            ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t : R.flow.SpaceTime) τ =
          limitPointedNash R.flow n x τ

variable (E) in
/-- **Child: local two-sided survival at an entropy floor** (Bamler III, proof of
Claim 15.65 and the paragraph after it, l.5512–5519). There is `ε₀ > 0` (that of 15.45(b)')
such that in the setting of Theorem 15.60 at `Δ ≥ 3`, every `y ∈ ℛ` with `t(y) < 0` and
`𝒩_y(r²) ≥ -ε₀` survives until every time of `(t(y) - (ε₀ r)², t(y) + (ε₀ r)²) ∩ (-∞, 0)`.

*Why true.* Apply 15.45(b)' on a window containing `[t(y) - r², t(y)]` (rows
`limitRowWindowNashSupportRow'`, pole time `0`; the null condition by Thm 15.28(b), `Δ ≥ 3`;
the radius `R` with property (a) along a subsequence allowing `r̃`, or from the canonical
source-cover atlas, neither of which changes `R.flow` or its survival times):
`y ∈ R*` and `r̃(y) ≥ ε₀ r`. Lemma 15.16(g) at `y` gives `T* ∈ (0, r̃(y)²]` with
`P°(y; r̃, -r̃², T*)` unscathed: `y` survives on `(t(y) - r̃², t(y) + T*)`. If `T* = r̃²` or
`t(y) + T* ≥ 0` this contains the window. Otherwise `y` dies at `t(y) + T* < 0` and
`K(x''; y(t)) → 0` as `t ↗ t(y) + T*` for every `x''` later than `t(y) + T*`. Take a regular
`x''` at a time `t'' ∈ (t(y) + T*, 0)` and its chart worldline `γ₀` on `[t'', t'' + a₀]`; by
`eq_K_dt_invariant` (sibling child, with `Ric = 0`),
`K(γ₀(t'' + b), y(t)) = K(γ₀(t''), y(t - b))`, so `K(γ₀(t''), y(t(y) + T* - b)) = 0` for
`b ∈ (0, a₀]`, contradicting the strong maximum principle (`ν_{γ₀(t'')}` has full support). -/
def Thm1560LocalSurvivalStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  Thm1545bStatement'.{u} E → Lem1516gStatement.{u} E → Thm1560RicciFlatStatement.{u} E →
  Thm1560KernelIdentityStatement.{u} E → CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (y : R.flow.regularPart) (r : ℝ), 0 < r → ((y : R.flow.SpaceTime).time : ℝ) < 0 →
        -ε₀ ≤ limitPointedNash R.flow n y (r ^ 2) →
        Ioo (((y : R.flow.SpaceTime).time : ℝ) - (ε₀ * r) ^ 2)
            (((y : R.flow.SpaceTime).time : ℝ) + (ε₀ * r) ^ 2) ∩ Iio 0 ⊆
          (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y

variable (E) in
/-- **Child: Theorem 15.45(c) on the limit** (Bamler III, `Thm_NN_in_limit_c`, l.5256). In the
setting of Theorem 15.60 at `Δ ≥ 3`, for `x ∈ ℛ` with `t(x) < 0`, `𝒩_x(r²) → 0` as `r ↘ 0`; in
particular for every `ε > 0` some `r ∈ (0, 1]` has `𝒩_x(r²) ≥ -ε`.

*Why true.* The printed (c) holds for `r` satisfying `eq_dnu_SS_0_condition`, which at `Δ ≥ 3`
is every `r` (Theorem 15.28(b) and the remark after Theorem 15.45). At small scales `x` lies in
a regular chart, the kernel `K(x; ·)` concentrates there, and `𝒩_x(r²)` is the entropy of a
smooth Ricci flow at a smooth point, which tends to `0`. (This is the limit-flow form of the
window statement `NashTransferSmallScaleStatement'`.) -/
def Thm1560SmallScaleNashStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ ε : ℝ, 0 < ε →
        ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ -ε ≤ limitPointedNash R.flow n x (r ^ 2)

/-! ## The glue -/

/-- **Claim 15.65 (`Thm1560WorldlineStatement`), over its children.** One `ε₀` (from the
local-survival child), one scale `r` at `x` (15.45(c)), one wider window `(a - 1, 0)` for the
Nash constancy, and the maximal-trajectory argument with `δ = (ε₀ r)²`. -/
theorem thm1560Worldline_of_children {n Δ : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (h45 : ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E)
    (hg : ∀ [NeZero (Module.finrank ℝ E)], Lem1516gStatement.{u} E)
    (hN : Thm1560NashConstancyStatement.{u} E n Δ)
    (hLoc : Thm1560LocalSurvivalStatement.{u} E n Δ)
    (hSmall : Thm1560SmallScaleNashStatement.{u} E n Δ) :
    Thm1560WorldlineStatement.{u} E n Δ := by
  intro _ hn _ hL hΔ h3 Y Z hlim hB φ R C hZ a M hlt hSet _ _
  have hcompat := thm1560_compat hZ
  have hI : R.times.OrdConnected := by rw [hZ.2.1]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by rw [hZ.2.1]; exact thm1560_nontrivial_Iic
  obtain ⟨ε₀, hε₀, hloc⟩ := hLoc hn h45 hg hRic hK hΔ h3
  -- the wider window `(a - 1, 0)`
  obtain ⟨N, hNset⟩ := hZ.exists_setting_restrict hlim (a - 1)
  obtain ⟨hlt', hSet'⟩ := hNset N le_rfl
  have hflat' := hRic Y Z hlim hB φ R C hZ (a - 1) N hlt' hSet'
  have hker' := hK Y Z hlim hB φ R C hZ (a - 1) N hlt' hSet' hflat'
  refine thm1560Worldlines_of_survival hI hIn hcompat fun x hx => ?_
  obtain ⟨r, hr, hr1, hNx⟩ := hSmall hn hΔ h3 Y Z hlim φ R C hZ x x.2 hx.2 ε₀ hε₀
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have hδ : 0 < (ε₀ * r) ^ 2 := by positivity
  refine ioo_subset_of_uniform hδ hx
    ((thm1560Spacetime R.flow hI hIn hcompat).time_mem_survivalTimes x) ?_
  rintro t ⟨htS, hta, ht0⟩ s ⟨hs, hsI⟩
  have hNt := hN hn hL hΔ h3 Y Z hlim hB φ R C hZ (a - 1) N hlt' hSet' hflat' hker' hI hIn
    hcompat x (r ^ 2) t (by positivity) htS (by linarith [hx.1]) (by linarith) hx.2 ht0
  have hyt : (((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t :
      R.flow.SpaceTime).time : ℝ) = t :=
    (thm1560Spacetime R.flow hI hIn hcompat).time_survivalPoint htS
  have hy := hloc Y Z hlim hB φ R C hZ hI hIn hcompat
    ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t) r hr
    (by rw [hyt]; exact ht0) (le_of_le_of_eq hNx hNt.symm)
  rw [hyt] at hy
  exact thm1560_survivalTimes_subset htS (hy ⟨hs, hsI.2⟩)

end RicciFlow.Bamler.Structure
