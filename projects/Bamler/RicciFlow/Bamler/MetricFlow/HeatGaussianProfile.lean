/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatTopology
import RicciFlow.Bamler.MetricFlow.GaussianReduction

/-!
# Gaussian profiles of heat flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.12(a) (p. 1145); arXiv 2008.09298v2, label `Prop_gradient_HF`(a).

Journal statement: let `s < t`, `T ≥ 0`, `a ∈ ℝ`. Assume either `T > 0` and
`u_s = a (Φ ∘ f_s)` for a `T^{-1/2}`-Lipschitz `f_s`, or `T = 0` and `0 ≤ u_s ≤ a`. Then
`u_t = a (Φ ∘ f_t)` for a `(t - s + T)^{-1/2}`-Lipschitz `f_t`.

The corrected statements proved here, all for actual heat flows:

* `HeatFlow.exists_gaussianProfile_of_pos`: for `T > 0` the printed conclusion holds as
  stated, for every real `a`, with no constant alternative.
* `HeatFlow.gaussianProfile_trichotomy`: for `T = 0` and `0 ≤ u_s ≤ a`, either `u_t ≡ 0`,
  or `u_t ≡ a`, or `u_t = a (Φ ∘ f_t)` with `f_t` `(t - s)^{-1/2}`-Lipschitz. No
  measurability of `u_s` is assumed: the heat-flow rowwise integrability and the mutual
  absolute continuity of the rows give a common measurable representative.
* `HeatFlow.gaussianProfile_regularization`: the uniform statement for every `T ≥ 0`, with
  data `u_s = a v`, `v` measurable with values in `[0, 1]` (and `v = Φ ∘ f_s` if `T > 0`). Its
  constant alternative is `u_t ≡ a c` with `c ∈ {0, 1}`.
* `HeatFlow.not_exists_gaussianProfile_const`: the extreme constants cannot be written as
  `a (Φ ∘ g)` when `a ≠ 0`. So the constant alternative omitted in the printed `T = 0` case
  is necessary. The constant heat flows `0` and `a` satisfy `0 ≤ u_s ≤ a` on every flow.

Source reconciliation. The journal exponent `-1/2` agrees with Definition 3.1(6) in both
editions and with parabolic invariance (Lemma 3.4). The arXiv text prints `(t - s + T)^{-1}`
and the zero-parameter hypothesis `0 ≤ u_s ≤ 1` with conclusion `a (Φ ∘ f_t)`. Both are
false as printed. The second fails for `a = 0` and the constant datum `1/2`
(`not_forall_arXiv_zero_parameter`). The first fails on a parabolic rescaling of an actual
flow even with the constant alternative restored and `a = 1`
(`SignedBackward.not_forall_arXiv_exponent` in `HeatGaussianProfileExponent.lean`). The
`T = 0` case omits the constant alternative in both editions; this defect was recorded before
this file and is now the library theorem `not_forall_printed_zero_parameter`. The exact
Lipschitz factor is `(NNReal.sqrt (toNNReal (t - s) + T))⁻¹`, which equals
`1 / sqrt (t - s + T)` by `coe_heatLipschitzFactor`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- The exact Lipschitz factor of the Gaussian regularization law is `1 / sqrt (t - s + T)`. -/
theorem coe_heatLipschitzFactor (s t : I) (hst : s ≤ t) (T : ℝ≥0) :
    ((NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ : ℝ) =
      1 / Real.sqrt ((t : ℝ) - s + T) := by
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  rw [Real.coe_sqrt, NNReal.coe_add, Real.coe_toNNReal _ hts, one_div]

/-- The constant heat flow. -/
def HeatFlow.const (F : MetricFlow.{u} I) (c : ℝ) : F.HeatFlow where
  value _ _ := c
  integrable _ _ _ _ := integrable_const c
  reproduction _ _ _ _ := by simp

/-- The values of the constant heat flow. -/
@[simp] theorem HeatFlow.const_value (F : MetricFlow.{u} I) (c : ℝ) (t : I) (x : F.Slice t) :
    (HeatFlow.const F c).value t x = c := rfl

/-- Journal Proposition 3.12(a), positive parameter: a heat flow whose earlier slice is a real
multiple of a profile of a `T^{-1/2}`-Lipschitz function is, at every later time, the same
multiple of a profile of a `(t - s + T)^{-1/2}`-Lipschitz function. -/
theorem HeatFlow.exists_gaussianProfile_of_pos (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s < t) {T : ℝ≥0} (hT : 0 < T) (a : ℝ) {f : F.Slice s → ℝ}
    (hf : LipschitzWith (NNReal.sqrt T)⁻¹ f)
    (hu : ∀ y, u.value s y = a * gaussianProfile (f y)) :
    ∃ g : F.Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ g ∧
        ∀ x, u.value t x = a * gaussianProfile (g x) := by
  obtain ⟨g, hg, hgeq⟩ := F.restrictedGaussianLaw s t hst T hT f hf
  refine ⟨g, hg, fun x => ?_⟩
  rw [u.reproduction s t hst.le x, ← hgeq x, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hu)

/-- Journal Proposition 3.12(a), zero parameter, corrected. If `0 ≤ u_s ≤ a`, then `u_t` is
identically `0`, identically `a`, or `a (Φ ∘ g)` for a `(t - s)^{-1/2}`-Lipschitz `g`. The
earlier slice need not be measurable. -/
theorem HeatFlow.gaussianProfile_trichotomy (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s < t) {a : ℝ} (hu : ∀ y, u.value s y ∈ Icc 0 a) :
    (∀ x, u.value t x = 0) ∨ (∀ x, u.value t x = a) ∨
      ∃ g : F.Slice t → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ))))⁻¹ g ∧
          ∀ x, u.value t x = a * gaussianProfile (g x) := by
  rcases isEmpty_or_nonempty (F.Slice t) with hX | ⟨⟨x₀⟩⟩
  · exact Or.inl fun x => isEmptyElim x
  set κ := F.kernel s t hst.le
  have hb : ∀ y, ‖u.value s y‖ ≤ |a| := fun y => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hu y).1, (hu y).2, le_abs_self a, neg_abs_le a]
  obtain ⟨g, hg, -, hug⟩ := exists_bounded_measurable_ae_eq (κ x₀) (u.value s)
    (u.integrable s t hst.le x₀).aestronglyMeasurable |a| (abs_nonneg a) hb
  set w : F.Slice s → ℝ := fun y => max 0 (min (g y) a) with hw
  have hwm : Measurable w := measurable_const.max (hg.min measurable_const)
  have huw₀ : u.value s =ᵐ[κ x₀] w := by
    filter_upwards [hug] with y hy
    simp only [hw, ← hy, min_eq_left (hu y).2, max_eq_right (hu y).1]
  have hval (x : F.Slice t) : u.value t x = ∫ y, w y ∂κ x := by
    rw [u.reproduction s t hst.le x]
    exact integral_congr_ae ((F.kernel_absolutelyContinuous s t hst x x₀).ae_eq huw₀)
  obtain ⟨y₀, -⟩ := (Eventually.of_forall (fun _ => True.intro) :
    ∀ᵐ _ ∂κ x₀, True).exists
  rcases eq_or_lt_of_le ((hu y₀).1.trans (hu y₀).2) with ha | ha
  · subst ha
    refine Or.inl fun x => ?_
    rw [u.reproduction s t hst.le x]
    have h0 : ∀ y, u.value s y = 0 := fun y => le_antisymm (hu y).2 (hu y).1
    simp [h0]
  set v : F.Slice s → ℝ := fun y => w y / a with hv
  have hvm : Measurable v := hwm.div_const a
  have hv01 (y : F.Slice s) : v y ∈ Icc (0 : ℝ) 1 := by
    have hw0 : 0 ≤ w y := le_max_left _ _
    have hwa : w y ≤ a := max_le ha.le (min_le_right _ _)
    exact ⟨div_nonneg hw0 ha.le, (div_le_one ha).mpr hwa⟩
  have hvi (x : F.Slice t) : Integrable v (κ x) :=
    Integrable.of_bound hvm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hv01 y).1, (hv01 y).2])
  have hval' (x : F.Slice t) : u.value t x = a * ∫ y, v y ∂κ x := by
    rw [hval x, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [hv]
      field_simp)
  rcases F.gaussian_regularization s t hst 0 v hvm hv01 (fun h => absurd h (lt_irrefl 0)) with
    ⟨c, hc⟩ | ⟨f, hf, hfeq⟩
  · have hc01 : c ∈ Icc (0 : ℝ) 1 := by
      rw [← hc x₀]
      refine ⟨integral_nonneg fun y => (hv01 y).1, ?_⟩
      calc (∫ y, v y ∂κ x₀) ≤ ∫ _, (1 : ℝ) ∂κ x₀ :=
            integral_mono (hvi x₀) (integrable_const 1) fun y => (hv01 y).2
        _ = 1 := by simp
    by_cases hc0 : c = 0
    · exact Or.inl fun x => by rw [hval' x, hc x, hc0, mul_zero]
    by_cases hc1 : c = 1
    · exact Or.inr (Or.inl fun x => by rw [hval' x, hc x, hc1, mul_one])
    have hcI : c ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hc01.1 (Ne.symm hc0), lt_of_le_of_ne hc01.2 hc1⟩
    refine Or.inr (Or.inr ⟨fun _ => gaussianQuantile ⟨c, hcI⟩,
      (LipschitzWith.const _).weaken zero_le, fun x => ?_⟩)
    rw [hval' x, hc x, gaussianProfile_gaussianQuantile]
  · refine Or.inr (Or.inr ⟨f, by simpa only [add_zero] using hf, fun x => ?_⟩)
    rw [hval' x, hfeq x]

/-- Journal Proposition 3.12(a), uniform corrected form for every `T ≥ 0`. If `u_s = a v`
with `v` measurable and `[0, 1]`-valued, and `v = Φ ∘ f_s` for a `T^{-1/2}`-Lipschitz `f_s`
when `T > 0`, then either `u_t ≡ a c` with `c ∈ {0, 1}`, or `u_t = a (Φ ∘ g)` for a
`(t - s + T)^{-1/2}`-Lipschitz `g`. -/
theorem HeatFlow.gaussianProfile_regularization (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s < t) (T : ℝ≥0) (a : ℝ) (v : F.Slice s → ℝ) (hv : Measurable v)
    (hv01 : ∀ y, v y ∈ Icc (0 : ℝ) 1)
    (hinit : 0 < T → ∃ f : F.Slice s → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f ∧
      ∀ y, v y = gaussianProfile (f y))
    (hu : ∀ y, u.value s y = a * v y) :
    (∃ c ∈ ({0, 1} : Set ℝ), ∀ x, u.value t x = a * c) ∨
      ∃ g : F.Slice t → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ g ∧
          ∀ x, u.value t x = a * gaussianProfile (g x) := by
  set κ := F.kernel s t hst.le
  have hvi (x : F.Slice t) : Integrable v (κ x) :=
    Integrable.of_bound hv.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hv01 y).1, (hv01 y).2])
  have hval (x : F.Slice t) : u.value t x = a * ∫ y, v y ∂κ x := by
    rw [u.reproduction s t hst.le x, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hu)
  rcases F.gaussian_regularization s t hst T v hv hv01 hinit with ⟨c, hc⟩ | ⟨f, hf, hfeq⟩
  · rcases isEmpty_or_nonempty (F.Slice t) with hX | ⟨⟨x₀⟩⟩
    · exact Or.inl ⟨0, by simp, fun x => isEmptyElim x⟩
    have hc01 : c ∈ Icc (0 : ℝ) 1 := by
      rw [← hc x₀]
      refine ⟨integral_nonneg fun y => (hv01 y).1, ?_⟩
      calc (∫ y, v y ∂κ x₀) ≤ ∫ _, (1 : ℝ) ∂κ x₀ :=
            integral_mono (hvi x₀) (integrable_const 1) fun y => (hv01 y).2
        _ = 1 := by simp
    by_cases hc0 : c = 0
    · exact Or.inl ⟨0, by simp, fun x => by rw [hval x, hc x, hc0]⟩
    by_cases hc1 : c = 1
    · exact Or.inl ⟨1, by simp, fun x => by rw [hval x, hc x, hc1]⟩
    have hcI : c ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hc01.1 (Ne.symm hc0), lt_of_le_of_ne hc01.2 hc1⟩
    refine Or.inr ⟨fun _ => gaussianQuantile ⟨c, hcI⟩,
      (LipschitzWith.const _).weaken zero_le, fun x => ?_⟩
    rw [hval x, hc x, gaussianProfile_gaussianQuantile]
  · exact Or.inr ⟨f, hf, fun x => by rw [hval x, hfeq x]⟩

/-- The constant alternative is necessary: for `a ≠ 0` the constant heat flows `0` and `a`
satisfy `0 ≤ u_s ≤ a` (when `a > 0`) but are never of the form `a (Φ ∘ g)` on a nonempty
slice. -/
theorem HeatFlow.not_exists_gaussianProfile_const (F : MetricFlow.{u} I) (t : I)
    [Nonempty (F.Slice t)] {a c : ℝ} (ha : a ≠ 0) (hc : c = 0 ∨ c = a) :
    ¬ ∃ g : F.Slice t → ℝ, ∀ x, (HeatFlow.const F c).value t x = a * gaussianProfile (g x) := by
  rintro ⟨g, hg⟩
  obtain ⟨x⟩ := ‹Nonempty (F.Slice t)›
  have hx := hg x
  rw [HeatFlow.const_value] at hx
  have hΦ := gaussianProfile_mem_Ioo (g x)
  rcases hc with rfl | rfl
  · rcases mul_eq_zero.mp hx.symm with h | h
    · exact ha h
    · exact (ne_of_gt hΦ.1) h
  · have h1 : gaussianProfile (g x) = 1 := by
      have := congrArg (· / c) hx
      field_simp at this
      linarith
    exact (ne_of_lt hΦ.2) h1

/-- The printed zero-parameter clause of journal Proposition 3.12(a), without the constant
alternative, is false: the zero heat flow on the one-point flow with `a = 1` refutes it. -/
theorem not_forall_printed_zero_parameter :
    ¬ ∀ (F : MetricFlow.{0} (Icc (0 : ℝ) 1)) (u : F.HeatFlow) (s t : Icc (0 : ℝ) 1)
      (_ : s < t) (a : ℝ), (∀ y, u.value s y ∈ Icc 0 a) →
        ∃ g : F.Slice t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ))))⁻¹ g ∧
            ∀ x, u.value t x = a * gaussianProfile (g x) := by
  intro h
  let F := onePoint (Icc (0 : ℝ) 1)
  have hst : (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) < ⟨1, by norm_num⟩ :=
    Subtype.coe_lt_coe.mp (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨g, -, hg⟩ := h F (HeatFlow.const F 0) _ _ hst 1
    (fun y => by simp [HeatFlow.const_value])
  have : Nonempty (F.Slice ⟨1, by norm_num⟩) := ⟨PUnit.unit⟩
  exact HeatFlow.not_exists_gaussianProfile_const F _ one_ne_zero (Or.inl rfl) ⟨g, hg⟩

/-- The arXiv zero-parameter clause, with hypothesis `0 ≤ u_s ≤ 1` and conclusion
`u_t = a (Φ ∘ f_t)`, is false: take `a = 0` and the constant heat flow `1/2`. -/
theorem not_forall_arXiv_zero_parameter :
    ¬ ∀ (F : MetricFlow.{0} (Icc (0 : ℝ) 1)) (u : F.HeatFlow) (s t : Icc (0 : ℝ) 1)
      (_ : s < t) (a : ℝ), (∀ y, u.value s y ∈ Icc (0 : ℝ) 1) →
        ∃ g : F.Slice t → ℝ, ∀ x, u.value t x = a * gaussianProfile (g x) := by
  intro h
  let F := onePoint (Icc (0 : ℝ) 1)
  have hst : (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) < ⟨1, by norm_num⟩ :=
    Subtype.coe_lt_coe.mp (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨g, hg⟩ := h F (HeatFlow.const F (1 / 2)) _ _ hst 0
    (fun y => by simp only [HeatFlow.const_value]; constructor <;> norm_num)
  have h1 : (1 / 2 : ℝ) = 0 * gaussianProfile (g PUnit.unit) := hg PUnit.unit
  norm_num at h1

end Bamler.MetricFlow
