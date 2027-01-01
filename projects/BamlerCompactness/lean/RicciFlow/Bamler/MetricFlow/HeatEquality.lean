/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatTopology

/-!
# Equality in the forward maximum principle for heat flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.11(b,c) (p. 1145); arXiv 2008.09298v2, label `Prop_basic_HF`.

The printed statement: if `u_s ≤ a` and `s < t`, then `u_t ≤ a`, with equality at
`x ∈ 𝒳_t` if and only if `u_s ≡ a` on `supp ν_{x;s}`. The inequality is already
`HeatFlow.le_of_le`. This file proves the exact equality criterion:

* `HeatFlow.value_eq_iff_ae_of_le`: `u_t(x) = a` iff `u_s = a` holds
  `ν_{x;s}`-almost everywhere. This needs no regularity and holds for `s ≤ t`.
* `HeatFlow.value_lt_iff_frequently_of_le`: the strict-inequality form.
* `HeatFlow.value_eq_iff_forall_support_of_le`: the printed pointwise form on the support,
  under continuity of `u_s` on that support.
* `HeatFlow.value_eq_iff_forall_support_of_le_past`: the heat-flow assumptions supply the
  needed regularity when the same bound holds at a time `r < s`. Then `u_s` is upper
  semicontinuous (`HeatFlow.upperSemicontinuous_value_of_le_past`), and the printed pointwise
  form holds with no further hypothesis. `HeatFlow.value_eq_iff_forall_support_of_bounded_past`
  covers a bounded earlier slice, through continuity.
* `HeatFlow.value_eq_iff_forall_support_self`: at equal times the row is a point mass and
  the pointwise form holds with no hypothesis.
* `HeatFlow.forall_value_eq_of_value_eq_of_le`: the strong maximum principle. For `s < t`,
  equality at one point of `𝒳_t` forces equality on all of `𝒳_t`, because the rows are
  mutually absolutely continuous.

Lower-bound versions are included. At an initial time no regularity is available, and
`HeatEqualityCounterexample.lean` shows the printed support form then fails on an actual
metric flow.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

universe u

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- An integral against a probability measure of a function bounded above by `a` almost
everywhere equals `a` exactly when the function equals `a` almost everywhere. -/
theorem integral_eq_iff_ae_eq_of_ae_le {ν : Measure X} [IsProbabilityMeasure ν]
    {g : X → ℝ} {a : ℝ} (hg : Integrable g ν) (hle : ∀ᵐ y ∂ν, g y ≤ a) :
    (∫ y, g y ∂ν) = a ↔ ∀ᵐ y ∂ν, g y = a := by
  have hnn : 0 ≤ᵐ[ν] fun y => a - g y := hle.mono fun y hy => sub_nonneg.mpr hy
  have h := integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const a).sub hg)
  rw [integral_sub (integrable_const a) hg] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  constructor
  · intro heq
    filter_upwards [h.mp (by rw [heq, sub_self])] with y hy
    simp only [Pi.zero_apply] at hy
    linarith
  · intro hae
    have h0 : (fun y => a - g y) =ᵐ[ν] 0 := hae.mono fun y hy => by simp [hy]
    linarith [h.mpr h0]

/-- An integral against a probability measure of a function bounded below by `a` almost
everywhere equals `a` exactly when the function equals `a` almost everywhere. -/
theorem integral_eq_iff_ae_eq_of_ae_ge {ν : Measure X} [IsProbabilityMeasure ν]
    {g : X → ℝ} {a : ℝ} (hg : Integrable g ν) (hge : ∀ᵐ y ∂ν, a ≤ g y) :
    (∫ y, g y ∂ν) = a ↔ ∀ᵐ y ∂ν, g y = a := by
  have h := integral_eq_iff_ae_eq_of_ae_le (a := -a) (g := fun y => -g y) hg.neg
    (hge.mono fun y hy => neg_le_neg hy)
  rw [integral_neg, neg_inj] at h
  rw [h]
  exact eventually_congr (Eventually.of_forall fun y => neg_inj)

/-- Under an almost-everywhere upper bound `a`, the integral is strictly below `a` exactly
when the function is strictly below `a` on a set of positive measure. -/
theorem integral_lt_iff_frequently_of_ae_le {ν : Measure X} [IsProbabilityMeasure ν]
    {g : X → ℝ} {a : ℝ} (hg : Integrable g ν) (hle : ∀ᵐ y ∂ν, g y ≤ a) :
    (∫ y, g y ∂ν) < a ↔ ∃ᵐ y ∂ν, g y < a := by
  have hint : (∫ y, g y ∂ν) ≤ a := by
    calc (∫ y, g y ∂ν) ≤ ∫ _, a ∂ν := integral_mono_ae hg (integrable_const a) hle
      _ = a := by simp
  rw [hint.lt_iff_ne, Ne, integral_eq_iff_ae_eq_of_ae_le hg hle, Filter.not_eventually]
  constructor
  · intro hf
    exact (hf.and_eventually hle).mono fun _ h => lt_of_le_of_ne h.2 h.1
  · intro hf
    exact hf.mono fun _ h => h.ne

end MeasureTheory

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [HereditarilyLindelofSpace X]

/-- A function continuous on the support of a measure equals a constant almost everywhere
exactly when it equals that constant at every point of the support. -/
theorem ae_eq_const_iff_forall_mem_support {ν : Measure X} {g : X → ℝ} {a : ℝ}
    (hg : ContinuousOn g ν.support) :
    (∀ᵐ y ∂ν, g y = a) ↔ ∀ y ∈ ν.support, g y = a := by
  constructor
  · intro hae y hy
    by_contra hne
    have hev : ∀ᶠ z in 𝓝[ν.support] y, g z ≠ a := (hg y hy).eventually_ne hne
    obtain ⟨U, hUo, hyU, hUsub⟩ := mem_nhdsWithin.mp hev
    have hnull : ν {z | g z ≠ a} = 0 := ae_iff.mp hae
    have hU0 : ν U = 0 := by
      refine measure_mono_null (t := {z | g z ≠ a} ∪ ν.supportᶜ) (fun z hz => ?_)
        (measure_union_null hnull Measure.measure_compl_support)
      by_cases hzs : z ∈ ν.support
      · exact Or.inl (hUsub ⟨hz, hzs⟩)
      · exact Or.inr hzs
    exact (ne_of_gt ((Measure.mem_support_iff_forall y).mp hy U (hUo.mem_nhds hyU))) hU0
  · intro hall
    filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy
    exact hall y hy

/-- An upper semicontinuous function bounded above by `a` equals `a` almost everywhere exactly
when it equals `a` at every point of the support. -/
theorem ae_eq_const_iff_forall_mem_support_of_upperSemicontinuous {ν : Measure X} {g : X → ℝ}
    {a : ℝ} (hg : UpperSemicontinuous g) (hle : ∀ y, g y ≤ a) :
    (∀ᵐ y ∂ν, g y = a) ↔ ∀ y ∈ ν.support, g y = a := by
  constructor
  · intro hae y hy
    by_contra hne
    have hU : {z | g z < a} ∈ 𝓝 y := hg y a (lt_of_le_of_ne (hle y) hne)
    have hnull : ν {z | g z < a} = 0 :=
      measure_mono_null (fun z hz => (ne_of_lt (show g z < a from hz)))
        (ae_iff.mp hae)
    exact (ne_of_gt ((Measure.mem_support_iff_forall y).mp hy _ hU)) hnull
  · intro hall
    filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy
    exact hall y hy

/-- A lower semicontinuous function bounded below by `a` equals `a` almost everywhere exactly
when it equals `a` at every point of the support. -/
theorem ae_eq_const_iff_forall_mem_support_of_lowerSemicontinuous {ν : Measure X} {g : X → ℝ}
    {a : ℝ} (hg : LowerSemicontinuous g) (hge : ∀ y, a ≤ g y) :
    (∀ᵐ y ∂ν, g y = a) ↔ ∀ y ∈ ν.support, g y = a := by
  constructor
  · intro hae y hy
    by_contra hne
    have hU : {z | a < g z} ∈ 𝓝 y := hg y a (lt_of_le_of_ne (hge y) (Ne.symm hne))
    have hnull : ν {z | a < g z} = 0 :=
      measure_mono_null (fun z hz => (ne_of_gt (show a < g z from hz)))
        (ae_iff.mp hae)
    exact (ne_of_gt ((Measure.mem_support_iff_forall y).mp hy _ hU)) hnull
  · intro hall
    filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy
    exact hall y hy

end MeasureTheory

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- The support of a point mass in a slice is the point itself. -/
theorem support_dirac_slice (F : MetricFlow.{u} I) (t : I) (x : F.Slice t) :
    (Measure.dirac x).support = {x} := by
  ext y
  rw [Measure.mem_support_iff_forall, mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hU : ({x}ᶜ : Set (F.Slice t)) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hne
    have := h _ hU
    rw [Measure.dirac_apply' _ (measurableSet_singleton x).compl] at this
    simp at this
  · rintro rfl U hU
    calc (0 : ENNReal) < 1 := zero_lt_one
      _ = U.indicator 1 y := by simp [mem_of_mem_nhds hU]
      _ ≤ _ := Measure.le_dirac_apply

/-- Exact equality criterion under an upper bound, for any `s ≤ t`: the later value equals the
bound exactly when the earlier slice equals it almost everywhere for the transition row. This
is the almost-everywhere form of journal Proposition 3.11(b). -/
theorem HeatFlow.value_eq_iff_ae_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ y, u.value s y ≤ a) (x : F.Slice t) :
    u.value t x = a ↔ ∀ᵐ y ∂F.kernel s t hst x, u.value s y = a := by
  rw [u.reproduction s t hst x]
  exact integral_eq_iff_ae_eq_of_ae_le (u.integrable s t hst x) (ae_of_all _ h)

/-- Exact equality criterion under a lower bound, for any `s ≤ t`: the almost-everywhere form
of journal Proposition 3.11(c). -/
theorem HeatFlow.value_eq_iff_ae_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ y, a ≤ u.value s y) (x : F.Slice t) :
    u.value t x = a ↔ ∀ᵐ y ∂F.kernel s t hst x, u.value s y = a := by
  rw [u.reproduction s t hst x]
  exact integral_eq_iff_ae_eq_of_ae_ge (u.integrable s t hst x) (ae_of_all _ h)

/-- Strict form under an upper bound: the later value is strictly below the bound exactly when
the earlier slice is strictly below it on a set of positive row measure. -/
theorem HeatFlow.value_lt_iff_frequently_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ y, u.value s y ≤ a) (x : F.Slice t) :
    u.value t x < a ↔ ∃ᵐ y ∂F.kernel s t hst x, u.value s y < a := by
  rw [u.reproduction s t hst x]
  exact integral_lt_iff_frequently_of_ae_le (u.integrable s t hst x) (ae_of_all _ h)

/-- Strict form under a lower bound: the later value is strictly above the bound exactly when
the earlier slice is strictly above it on a set of positive row measure. -/
theorem HeatFlow.lt_value_iff_frequently_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ y, a ≤ u.value s y) (x : F.Slice t) :
    a < u.value t x ↔ ∃ᵐ y ∂F.kernel s t hst x, a < u.value s y := by
  rw [u.reproduction s t hst x]
  have hneg := integral_lt_iff_frequently_of_ae_le (a := -a) (g := fun y => -u.value s y)
    (u.integrable s t hst x).neg (ae_of_all _ fun y => neg_le_neg (h y))
  rw [integral_neg, neg_lt_neg_iff] at hneg
  rw [hneg]
  exact frequently_congr (Eventually.of_forall fun y => neg_lt_neg_iff)

/-- Equal-time form: the row is the point mass at `x`, so the pointwise statement on its
support holds with no hypothesis on the slice function. -/
theorem HeatFlow.value_eq_iff_forall_support_self (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (t : I) (a : ℝ) (x : F.Slice t) :
    u.value t x = a ↔ ∀ y ∈ (F.kernel t t le_rfl x).support, u.value t y = a := by
  rw [F.kernel_refl, Kernel.id_apply, support_dirac_slice]
  simp

/-- The printed pointwise form of journal Proposition 3.11(b), under continuity of the earlier
slice function on the support of the row. -/
theorem HeatFlow.value_eq_iff_forall_support_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ y, u.value s y ≤ a) (x : F.Slice t)
    (hc : ContinuousOn (u.value s) (F.kernel s t hst x).support) :
    u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst x).support, u.value s y = a := by
  rw [u.value_eq_iff_ae_of_le F s t hst h x]
  exact ae_eq_const_iff_forall_mem_support hc

/-- The printed pointwise form of journal Proposition 3.11(c), under continuity of the earlier
slice function on the support of the row. -/
theorem HeatFlow.value_eq_iff_forall_support_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ y, a ≤ u.value s y) (x : F.Slice t)
    (hc : ContinuousOn (u.value s) (F.kernel s t hst x).support) :
    u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst x).support, u.value s y = a := by
  rw [u.value_eq_iff_ae_of_ge F s t hst h x]
  exact ae_eq_const_iff_forall_mem_support hc

/-- The heat-flow assumptions supply the continuity needed for the printed pointwise form at
the tested time `s` when the flow is bounded at a strictly earlier time `r`. -/
theorem HeatFlow.value_eq_iff_forall_support_of_bounded_past (F : MetricFlow.{u} I)
    (u : F.HeatFlow) (r s t : I) (hrs : r < s) (hst : s ≤ t) (C : ℝ)
    (hb : ∀ y, ‖u.value r y‖ ≤ C) {a : ℝ} (h : ∀ y, u.value s y ≤ a) (x : F.Slice t) :
    u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst x).support, u.value s y = a :=
  u.value_eq_iff_forall_support_of_le F s t hst h x
    (u.continuous_value_of_bounded_past F r s hrs C hb).continuousOn

/-- Lower-bound version of `HeatFlow.value_eq_iff_forall_support_of_bounded_past`. -/
theorem HeatFlow.value_eq_iff_forall_support_of_bounded_past_ge (F : MetricFlow.{u} I)
    (u : F.HeatFlow) (r s t : I) (hrs : r < s) (hst : s ≤ t) (C : ℝ)
    (hb : ∀ y, ‖u.value r y‖ ≤ C) {a : ℝ} (h : ∀ y, a ≤ u.value s y) (x : F.Slice t) :
    u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst x).support, u.value s y = a :=
  u.value_eq_iff_forall_support_of_ge F s t hst h x
    (u.continuous_value_of_bounded_past F r s hrs C hb).continuousOn

/-- The negative of a heat flow is a heat flow. -/
def HeatFlow.neg (F : MetricFlow.{u} I) (u : F.HeatFlow) : F.HeatFlow where
  value t x := -u.value t x
  integrable s t hst x := (u.integrable s t hst x).neg
  reproduction s t hst x := by rw [integral_neg, u.reproduction s t hst x]

/-- The values of the negative heat flow. -/
@[simp] theorem HeatFlow.neg_value (F : MetricFlow.{u} I) (u : F.HeatFlow) (t : I)
    (x : F.Slice t) : (u.neg F).value t x = -u.value t x := rfl

/-- If a heat flow is bounded above at a time `r`, then every strictly later slice is upper
semicontinuous. It is the decreasing limit of the continuous evolutions of the bounded
truncations `max u_r (-n)`. -/
theorem HeatFlow.upperSemicontinuous_value_of_le_past (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (r s : I) (hrs : r < s) {a : ℝ} (h : ∀ y, u.value r y ≤ a) :
    UpperSemicontinuous (u.value s) := by
  set κ := F.kernel r s hrs.le
  let w : ℕ → F.Slice r → ℝ := fun n y => max (u.value r y) (-(n : ℝ))
  have hwi (n : ℕ) (x : F.Slice s) : Integrable (w n) (κ x) :=
    (u.integrable r s hrs.le x).sup (integrable_const _)
  have hwb (n : ℕ) (y : F.Slice r) : ‖w n y‖ ≤ max (n : ℝ) |a| := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : -(n : ℝ) ≤ w n y := le_max_right _ _
      linarith [le_max_left (n : ℝ) |a|]
    · apply max_le
      · exact (h y).trans ((le_abs_self a).trans (le_max_right _ _))
      · linarith [le_max_left (n : ℝ) |a|]
  have hcont (n : ℕ) : Continuous (fun x => ∫ y, w n y ∂κ x) :=
    F.continuous_heat_of_bounded_integrable r s hrs (w n) (hwi n) _ (hwb n)
  have hge (n : ℕ) (x : F.Slice s) : u.value s x ≤ ∫ y, w n y ∂κ x := by
    rw [u.reproduction r s hrs.le x]
    exact integral_mono (u.integrable r s hrs.le x) (hwi n x) fun y => le_max_left _ _
  have hlim (x : F.Slice s) :
      Tendsto (fun n => ∫ y, w n y ∂κ x) atTop (𝓝 (u.value s x)) := by
    rw [u.reproduction r s hrs.le x]
    refine tendsto_integral_of_dominated_convergence (fun y => |u.value r y|)
      (fun n => (hwi n x).aestronglyMeasurable) (u.integrable r s hrs.le x).abs
      (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (u.value r y), le_max_left (u.value r y) (-(n : ℝ))]
      · exact max_le (le_abs_self _) (by linarith [abs_nonneg (u.value r y)])
    · obtain ⟨N, hN⟩ := exists_nat_ge (-u.value r y)
      apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      exact max_eq_left (by linarith [(Nat.cast_le.mpr hn : (N : ℝ) ≤ n)])
  intro x c hc
  obtain ⟨n, hn⟩ := ((hlim x).eventually (gt_mem_nhds hc)).exists
  filter_upwards [(hcont n).continuousAt.eventually (gt_mem_nhds hn)] with z hz
  exact (hge n z).trans_lt hz

/-- If a heat flow is bounded below at a time `r`, then every strictly later slice is lower
semicontinuous. -/
theorem HeatFlow.lowerSemicontinuous_value_of_ge_past (F : MetricFlow.{u} I)
    (u : F.HeatFlow) (r s : I) (hrs : r < s) {a : ℝ} (h : ∀ y, a ≤ u.value r y) :
    LowerSemicontinuous (u.value s) := by
  have husc := (u.neg F).upperSemicontinuous_value_of_le_past F r s hrs (a := -a)
    (fun y => by simpa using h y)
  intro x c hc
  filter_upwards [husc x (-c) (by simpa using hc)] with z hz
  simpa using hz

/-- The printed pointwise form of journal Proposition 3.11(b) holds at every time `s` that is
preceded by a time `r < s` at which the same upper bound holds. No continuity hypothesis is
needed: the earlier bound makes `u_s` upper semicontinuous. -/
theorem HeatFlow.value_eq_iff_forall_support_of_le_past (F : MetricFlow.{u} I)
    (u : F.HeatFlow) (r s t : I) (hrs : r < s) (hst : s ≤ t) {a : ℝ}
    (h : ∀ y, u.value r y ≤ a) (x : F.Slice t) :
    u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst x).support, u.value s y = a := by
  have hs : ∀ y, u.value s y ≤ a := u.le_of_le F r s hrs.le h
  rw [u.value_eq_iff_ae_of_le F s t hst hs x]
  exact ae_eq_const_iff_forall_mem_support_of_upperSemicontinuous
    (u.upperSemicontinuous_value_of_le_past F r s hrs h) hs

/-- The printed pointwise form of journal Proposition 3.11(c) holds at every time `s` that is
preceded by a time `r < s` at which the same lower bound holds. -/
theorem HeatFlow.value_eq_iff_forall_support_of_ge_past (F : MetricFlow.{u} I)
    (u : F.HeatFlow) (r s t : I) (hrs : r < s) (hst : s ≤ t) {a : ℝ}
    (h : ∀ y, a ≤ u.value r y) (x : F.Slice t) :
    u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst x).support, u.value s y = a := by
  have hs : ∀ y, a ≤ u.value s y := u.ge_of_ge F r s hrs.le h
  rw [u.value_eq_iff_ae_of_ge F s t hst hs x]
  exact ae_eq_const_iff_forall_mem_support_of_lowerSemicontinuous
    (u.lowerSemicontinuous_value_of_ge_past F r s hrs h) hs

/-- Strong maximum principle: for `s < t` and an upper bound at `s`, equality at one point of
the later slice forces equality at every point of that slice. -/
theorem HeatFlow.forall_value_eq_of_value_eq_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s < t) {a : ℝ} (h : ∀ y, u.value s y ≤ a) {x : F.Slice t}
    (hx : u.value t x = a) (z : F.Slice t) : u.value t z = a := by
  have hae := (u.value_eq_iff_ae_of_le F s t hst.le h x).mp hx
  exact (u.value_eq_iff_ae_of_le F s t hst.le h z).mpr
    ((F.kernel_absolutelyContinuous s t hst z x).ae_le hae)

/-- Strong minimum principle: for `s < t` and a lower bound at `s`, equality at one point of
the later slice forces equality at every point of that slice. -/
theorem HeatFlow.forall_value_eq_of_value_eq_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s < t) {a : ℝ} (h : ∀ y, a ≤ u.value s y) {x : F.Slice t}
    (hx : u.value t x = a) (z : F.Slice t) : u.value t z = a := by
  have hae := (u.value_eq_iff_ae_of_ge F s t hst.le h x).mp hx
  exact (u.value_eq_iff_ae_of_ge F s t hst.le h z).mpr
    ((F.kernel_absolutelyContinuous s t hst z x).ae_le hae)

end Bamler.MetricFlow
