/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTopology

/-!
# Open parabolic neighbourhoods of a Ricci flow spacetime

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9,
the definitions stated before Theorem 9.24 (`Thm_conv_parab_nbhd`): the open parabolic
neighbourhood `P°(x; D, -T⁻, T⁺)`, its unscathedness, and the convergence `sup_{B(x, D')(t)} f → 0`
of part (b) of Theorem 9.24. Lane B9 of the Theorem 9.24 plan (scout S-924B,
the project notes; the text below is the scout's probe Part 1).

## Main definitions

- `openParabolicNbhd x D Tm Tp`: the points of Definition 9.6's `P(x; D, -T⁻, T⁺)`
  (`parabolicNbhd`) whose time lies in the open window `(t - T⁻, t + T⁺)`, `t = 𝔱(x)`.
- `IsOpenUnscathed x D Tm Tp`: every slice ball `B(x, D')` with `D' < D` is relatively compact
  in the slice, and every point of `B(x, D)` survives until every time of `(t - T⁻, t + T⁺) ∩ I`.
- `SupTendstoZero B T f`: `sup_{B(t)} f → 0` as `t ↗ T`, read as `limsup ≤ 0` over the points
  `z` of the worldlines of points of `B` at times `t`; for `f ≥ 0` this is the limit, and an
  empty `B(t)` imposes nothing.

## Main results

- `IsOpenUnscathed.isUnscathed`, `IsUnscathed.isOpenUnscathed`: the two correct comparisons with
  the closed form `IsUnscathed` (the paper's "equivalently" is slightly off for `IsUnscathed`,
  which also asks `B(x, D)` itself to be relatively compact).
- `IsOpenUnscathed.flowBoxTimes`: the time window of an unscathed `P°` meets the hypotheses of
  `RegularChart.flowBox` (input of lane B1R).

## Labels

The three definitions are **D**; the lemmas are **P**.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

universe u

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- `P°(x; D, -T⁻, T⁺)`: the points of `P(x; D, -T⁻, T⁺)` whose time lies in the open window
`(t - T⁻, t + T⁺)`, `t = 𝔱(x)`. -/
def openParabolicNbhd (x : 𝓜) (D Tm Tp : ℝ) : Set 𝓜 :=
  𝓢.parabolicNbhd x D Tm Tp ∩ {z | 𝓢.time z ∈ Ioo (𝓢.time x - Tm) (𝓢.time x + Tp)}

/-- `P°(x; D, -T⁻, T⁺)` is unscathed: every smaller slice ball `B(x, D')`, `D' < D`, is
relatively compact in the slice, and every point of `B(x, D)` survives until every time of
`(t - T⁻, t + T⁺) ∩ I`. -/
def IsOpenUnscathed (x : 𝓜) (D Tm Tp : ℝ) : Prop :=
  (∀ D' < D, IsCompact (closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x D'))) ∧
    ∀ y ∈ 𝓢.sliceBall x D, Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I ⊆ 𝓢.survivalTimes y

/-- `sup_{B(t)} f → 0` as `t ↗ T`, read as `limsup ≤ 0`: for every `ε > 0` there is `δ > 0` such
that `f z < ε` whenever `z` is the point at a time `t ∈ (T - δ, T)` of the worldline of a point
of `B`. (`B(t)` is the set of such `z`; no junk `survivalPoint` value is involved.) -/
def SupTendstoZero (B : Set 𝓜) (T : ℝ) (f : 𝓜 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ Ioo (T - δ) T, ∀ y ∈ B, ∀ z, 𝓢.SurvivesTo y t z → f z < ε

theorem openParabolicNbhd_subset_parabolicNbhd (x : 𝓜) (D Tm Tp : ℝ) :
    𝓢.openParabolicNbhd x D Tm Tp ⊆ 𝓢.parabolicNbhd x D Tm Tp :=
  inter_subset_left

theorem openParabolicNbhd_mono_right (x : 𝓜) {D Tm Tp Tp' : ℝ} (hp : Tp' ≤ Tp) :
    𝓢.openParabolicNbhd x D Tm Tp' ⊆ 𝓢.openParabolicNbhd x D Tm Tp := by
  intro z hz
  simp only [openParabolicNbhd, mem_inter_iff, mem_ofPred_eq, mem_Ioo] at hz ⊢
  obtain ⟨hz, h1, h2⟩ := hz
  obtain ⟨y, hy, t', ht', hyz⟩ := 𝓢.mem_parabolicNbhd.1 hz
  exact ⟨𝓢.mem_parabolicNbhd.2 ⟨y, hy, t', ⟨ht'.1, by linarith [ht'.2]⟩, hyz⟩, h1,
    by linarith⟩

variable {𝓢}

/-- Closed parabolic neighbourhoods inside an unscathed `P°` are unscathed. -/
theorem IsOpenUnscathed.isUnscathed {x : 𝓜} {D Tm Tp A Tm' Tp' : ℝ}
    (h : 𝓢.IsOpenUnscathed x D Tm Tp) (hA : A < D) (hm : Tm' < Tm) (hp : Tp' < Tp) :
    𝓢.IsUnscathed x A Tm' Tp' :=
  ⟨h.1 A hA, fun y hy =>
    (inter_subset_inter_left _ (Icc_subset_Ioo (by linarith) (by linarith))).trans
      (h.2 y (𝓢.sliceBall_mono x hA.le hy))⟩

/-- A closed unscathed `P` contains an unscathed `P°`. -/
theorem IsUnscathed.isOpenUnscathed {x : 𝓜} {D Tm Tp : ℝ} (h : 𝓢.IsUnscathed x D Tm Tp) :
    𝓢.IsOpenUnscathed x D Tm Tp :=
  ⟨fun _ hD' => (h.isCompact_closure_of_lt hD').1, fun y hy =>
    (inter_subset_inter_left _ Ioo_subset_Icc_self).trans (h.2 y hy)⟩

theorem IsOpenUnscathed.mono_right {x : 𝓜} {D Tm Tp Tp' : ℝ}
    (h : 𝓢.IsOpenUnscathed x D Tm Tp) (hp : Tp' ≤ Tp) : 𝓢.IsOpenUnscathed x D Tm Tp' :=
  ⟨h.1, fun y hy =>
    (inter_subset_inter_left _ (Ioo_subset_Ioo_right (by linarith))).trans (h.2 y hy)⟩

/-- The relative compactness clause in the form of `IsUnscathed.isCompact_closure_of_lt`. -/
theorem IsOpenUnscathed.isCompact_closure_of_lt {x : 𝓜} {D Tm Tp a : ℝ}
    (h : 𝓢.IsOpenUnscathed x D Tm Tp) (ha : a < D) :
    IsCompact (closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a)) ∧
      closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a) ⊆
        ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x D :=
  ⟨h.1 a ha, closure_sliceBall_subset (𝓢 := 𝓢) ha⟩

/-- **The flow-box times of an unscathed `P°`** (input of `RegularChart.flowBox` in B1.1):
`J = (t - T⁻, t + T⁺) ∩ I` is an interval, relatively open in `I`, contains `t`, and every point
of `B(x, D)` survives on `J`. -/
theorem IsOpenUnscathed.flowBoxTimes {x : 𝓜} {D Tm Tp : ℝ} (h : 𝓢.IsOpenUnscathed x D Tm Tp)
    (hm : 0 < Tm) (hp : 0 < Tp) :
    (Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I).OrdConnected ∧
      Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I ⊆ I ∧
      (∀ r ∈ Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I,
        Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I ∈ 𝓝[I] r) ∧
      𝓢.time x ∈ Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I ∧
      ∀ z ∈ 𝓢.sliceBall x D, Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I ⊆ 𝓢.survivalTimes z :=
  ⟨ordConnected_Ioo.inter 𝓢.ordConnected, inter_subset_right,
    fun _ hr => mem_nhdsWithin.2 ⟨_, isOpen_Ioo, hr.1, subset_rfl⟩,
    ⟨⟨by linarith, by linarith⟩, 𝓢.time_mem x⟩, h.2⟩

end RicciFlow.Geometry.RicciFlowSpacetime
