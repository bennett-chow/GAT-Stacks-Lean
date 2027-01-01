/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Filling one corner, and a Lipschitz function with dense corners

Source: Geometric Measure Theory, Chapter 4, §2, "Matching values and derivatives on compact
sets", page `/geometric-measure-theory/first-order.html`: the worked example in section
`#example` (with its figure `#fill-fold`), the remark `#limit`, the exercise of section
`#dense` with its solution `#dense-proof`, and the measure count in paragraph `#measurable`.

**Filling one corner.** Fix a half gap `a > 0`. The *patch* `patch a` equals `|x|` for
`|x| ≥ a` and the quadratic `a / 2 + x ^ 2 / (2 * a)` for `|x| ≤ a`. The quadratic is what one
gets by letting the slope move linearly from `-1` to `1` across the gap:
`a + ∫_{-a}^x t / a dt = a / 2 + x ^ 2 / (2 * a)` (`integral_slope`). We prove that `patch a`
has derivative the clamp `max (-1) (min 1 (x / a))` at every `x` (`hasDerivAt_patch`), so it is
`C¹` (`contDiff_patch`); that it agrees with `|x|` together with its derivative `sign x` on
`K = {x ∈ [-1, 1] : |x| ≥ a}` (`patch_eq_abs`, `hasDerivAt_patch_of_le`); that its value at zero is
`a / 2` (`patch_zero`); and that, for `0 < a ≤ 1`, `K` has length `2 (1 - a)`, the fraction
`1 - a` of the interval (`volume_kept`). The figure's reading at half gap `0.8` (value `0.400` at
zero, `20%` kept) is the case `a = 0.8`.

**No set of full measure.** If `h` is continuous on `(-1, 1)` and equals `|x|` almost everywhere
there, it equals `|x|` on all of `(-1, 1)` (`eqOn_abs_of_ae_eq`), so it is not differentiable at
`0` (`not_differentiableAt_of_ae_eq_abs`). This is the page's answer "no" in `#limit`.

**Dense corners.** For `q : ℕ → ℝ` with `|q j| ≤ 1` put
`denseCorner q x = ∑' j, (1 / 2) ^ (j + 1) * |x - q j|`; the index is shifted by one from the
page's `∑_{j ≥ 1} 2^{-j} |x - q_j|`. The series converges (`summable_denseCorner`) and the sum is
`1`-Lipschitz (`lipschitzWith_denseCorner`). If `q` is injective, the sum of the terms with
`j ≠ i` is differentiable at `q i` (`differentiableAt_tsum_ite`; the page's tail argument, done
here by dominated convergence of the difference quotients, each bounded by its weight), while the
term `j = i` has a corner there; so `denseCorner q` is not differentiable at `q i`
(`not_differentiableAt_add_abs`, `denseCorner_eq_add`, `not_differentiableAt_denseCorner`), and
no function differentiable at `q i` agrees with it on an open set containing `q i`
(`not_eqOn_denseCorner`). For an enumeration of the rationals in `(0, 1)` every nonempty open
subinterval contains some `q i`; that enumeration step is not formalized here.

**Measure count.** `∑' i, ε * (1 / 2) ^ (i + 2) = ε / 2` (`tsum_exceptional`; the page's
`∑_{i ≥ 1} ε 2^{-i-1}` reindexed), and a union of sets of measures at most these numbers has
measure at most `ε / 2` (`measure_iUnion_le_half`).

The approximation theorem of `#theorem` itself, Whitney extension, and the Lusin continuity
step (cited on the page from Zhengyang Zhang's formalization, `#formal`) are not proved here.
-/

namespace RicciFlow.Analysis.CornerFillDenseCorners

open Filter Topology Set

/-- The corner fill of `|x|` with half gap `a`: the quadratic `a / 2 + x ^ 2 / (2 * a)` on
`|x| ≤ a` and `|x|` outside. For `a > 0` the two pieces meet at `x = ±a` with value `a`. -/
noncomputable def patch (a x : ℝ) : ℝ := if |x| ≤ a then a / 2 + x ^ 2 / (2 * a) else |x|

/-- Outside the gap the patch is the original function: for `a > 0` and `a ≤ |x|`,
`patch a x = |x|` (at `|x| = a` the quadratic also gives `a / 2 + a ^ 2 / (2a) = a`). -/
theorem patch_eq_abs {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) : patch a x = |x| := by
  unfold patch
  split_ifs with h
  · have hxa : |x| = a := le_antisymm h hx
    have hsq : x ^ 2 = a ^ 2 := by rw [← sq_abs, hxa]
    rw [hsq, hxa]
    field_simp
    ring
  · rfl

/-- The value of the patch at the old corner is `a / 2` (for `a ≥ 0`). -/
theorem patch_zero {a : ℝ} (ha : 0 ≤ a) : patch a 0 = a / 2 := by
  simp [patch, ha]

/-- Integrating the linear slope `t / a` from `-a`, starting at the value `a`, gives the
quadratic of the patch: `a + ∫_{-a}^x t / a dt = a / 2 + x ^ 2 / (2 * a)`. The identity holds for
every real `a` and `x` (for `a = 0` both sides are `0` with Lean's convention `t / 0 = 0`). -/
theorem integral_slope (a x : ℝ) : a + (∫ t in (-a)..x, t / a) = a / 2 + x ^ 2 / (2 * a) := by
  rw [intervalIntegral.integral_div, integral_id]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp
    ring

/-- The quadratic piece has derivative `x / a`. -/
private lemma hasDerivAt_quad {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a / 2 + y ^ 2 / (2 * a)) (x / a) x := by
  have h := ((hasDerivAt_pow 2 x).div_const (2 * a)).const_add (a / 2)
  convert h using 1
  field_simp
  ring

/-- **Derivative of the patch.** For `a > 0` the patch has, at every `x`, the derivative
`max (-1) (min 1 (x / a))`: the slope `x / a` inside the gap, `1` for `x ≥ a` and `-1` for
`x ≤ -a`. At `x = ±a` the one-sided derivatives (from the quadratic and from `|x|`) are both
`±1`, which is the matching of slopes in the figure. -/
theorem hasDerivAt_patch {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (patch a) (max (-1) (min 1 (x / a))) x := by
  have ha0 : a ≠ 0 := ha.ne'
  -- the patch on `[-a, a]`
  have hin : ∀ y, |y| ≤ a → patch a y = a / 2 + y ^ 2 / (2 * a) := fun y hy => by
    simp [patch, hy]
  have hright : ∀ y, a ≤ y → patch a y = y := fun y hy => by
    rw [patch_eq_abs ha (hy.trans (le_abs_self y)), abs_of_nonneg (ha.le.trans hy)]
  have hleft : ∀ y, y ≤ -a → patch a y = -y := fun y hy => by
    have : a ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
    rw [patch_eq_abs ha this, abs_of_neg (by linarith)]
  rcases lt_trichotomy x a with hxa | rfl | hxa
  · rcases lt_trichotomy x (-a) with hxa' | rfl | hxa'
    · -- left of the gap
      have hc : max (-1) (min 1 (x / a)) = -1 := by
        have : x / a < -1 := by rw [div_lt_iff₀ ha]; linarith
        rw [min_eq_right (by linarith), max_eq_left this.le]
      rw [hc]
      refine (hasDerivAt_neg x).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hxa'] with y hy using hleft y (le_of_lt hy)
    · -- the left joint `x = -a`
      have hc : max (-1) (min 1 (-a / a)) = -1 := by
        rw [neg_div, div_self ha0]; norm_num
      rw [hc]
      have h1 : HasDerivWithinAt (patch a) (-1) (Iic (-a)) (-a) :=
        (hasDerivAt_neg (-a)).hasDerivWithinAt.congr (fun y hy => hleft y hy) (hleft _ le_rfl)
      have h2 : HasDerivWithinAt (patch a) (-1) (Ici (-a)) (-a) := by
        have hq := (hasDerivAt_quad ha0 (-a)).hasDerivWithinAt (s := Ici (-a))
        rw [neg_div, div_self ha0] at hq
        refine hq.congr_of_eventuallyEq ?_ (hin _ (by rw [abs_neg, abs_of_pos ha]))
        filter_upwards [inter_mem_nhdsWithin (Ici (-a)) (Iio_mem_nhds (by linarith : -a < a))]
          with y hy
        exact hin y (abs_le.mpr ⟨hy.1, le_of_lt hy.2⟩)
      have := h1.union h2
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · -- inside the gap
      have hc : max (-1) (min 1 (x / a)) = x / a := by
        have h1 : x / a < 1 := by rw [div_lt_iff₀ ha]; linarith
        have h2 : -1 < x / a := by rw [lt_div_iff₀ ha]; linarith
        rw [min_eq_right h1.le, max_eq_right h2.le]
      rw [hc]
      refine (hasDerivAt_quad ha0 x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxa' hxa] with y hy
      exact hin y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  · -- the right joint `x = a`
    have hc : max (-1) (min 1 (x / x)) = 1 := by
      rw [div_self ha0]; norm_num
    rw [hc]
    have h2 : HasDerivWithinAt (patch x) 1 (Ici x) x :=
      (hasDerivAt_id x).hasDerivWithinAt.congr (fun y hy => hright y hy) (hright _ le_rfl)
    have h1 : HasDerivWithinAt (patch x) 1 (Iic x) x := by
      have hq := (hasDerivAt_quad ha0 x).hasDerivWithinAt (s := Iic x)
      rw [div_self ha0] at hq
      refine hq.congr_of_eventuallyEq ?_ (hin _ (by rw [abs_of_pos ha]))
      filter_upwards [inter_mem_nhdsWithin (Iic x) (Ioi_mem_nhds (by linarith : -x < x))]
        with y hy
      exact hin y (abs_le.mpr ⟨le_of_lt hy.2, hy.1⟩)
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · -- right of the gap
    have hc : max (-1) (min 1 (x / a)) = 1 := by
      have : 1 < x / a := by rw [lt_div_iff₀ ha]; linarith
      rw [min_eq_left this.le]; norm_num
    rw [hc]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxa] with y hy using hright y (le_of_lt hy)

/-- **Values and derivatives agree on the kept set.** For `a > 0` and `a ≤ |x|`, both the patch
and `|·|` have derivative `sign x` (that is `1` for `x ≥ a` and `-1` for `x ≤ -a`) at `x`. -/
theorem hasDerivAt_patch_of_le {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) :
    HasDerivAt (patch a) (SignType.sign x : ℝ) x ∧ HasDerivAt (|·|) (SignType.sign x : ℝ) x := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, abs_zero] at hx; linarith
  refine ⟨?_, hasDerivAt_abs hx0⟩
  convert hasDerivAt_patch ha x using 1
  rcases le_abs'.mp hx with h | h
  · have hneg : x < 0 := by linarith
    have : x / a ≤ -1 := by rw [div_le_iff₀ ha]; linarith
    rw [sign_neg hneg, min_eq_right (by linarith), max_eq_left this]
    simp
  · have hpos : 0 < x := by linarith
    have : 1 ≤ x / a := by rw [le_div_iff₀ ha]; linarith
    rw [sign_pos hpos, min_eq_left this]
    norm_num

/-- **The patch is `C¹`.** For `a > 0`, `patch a` is continuously differentiable on the whole
line: its derivative is the continuous clamp `max (-1) (min 1 (x / a))` (`hasDerivAt_patch`). -/
theorem contDiff_patch {a : ℝ} (ha : 0 < a) : ContDiff ℝ 1 (patch a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_patch ha x).differentiableAt, ?_⟩
  have : deriv (patch a) = fun x => max (-1) (min 1 (x / a)) :=
    funext fun x => (hasDerivAt_patch ha x).deriv
  rw [this]
  fun_prop

/-- **The kept fraction.** For `0 < a ≤ 1` the kept set `{x ∈ [-1, 1] : a ≤ |x|}` is
`[-1, -a] ∪ [a, 1]` and has Lebesgue measure `2 (1 - a)`, the fraction `1 - a` of the length `2`
of `[-1, 1]`. -/
theorem volume_kept {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    MeasureTheory.volume {x ∈ Set.Icc (-1 : ℝ) 1 | a ≤ |x|} = ENNReal.ofReal (2 * (1 - a)) := by
  have hset : {x ∈ Set.Icc (-1 : ℝ) 1 | a ≤ |x|} = Icc (-1) (-a) ∪ Icc a 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_Icc, mem_union, le_abs']
    constructor
    · rintro ⟨⟨h1, h2⟩, h | h⟩
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, Or.inl h2⟩
      · exact ⟨⟨by linarith, h2⟩, Or.inr h1⟩
  have hdisj : Disjoint (Icc (-1 : ℝ) (-a)) (Icc a 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  rw [hset, MeasureTheory.measure_union hdisj measurableSet_Icc, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-- **Continuity spreads almost-everywhere agreement.** If `h` is continuous on `(-1, 1)` and
`h x = |x|` for almost every `x ∈ (-1, 1)`, then `h = |·|` on all of `(-1, 1)`: the set where
they differ is open in `(-1, 1)` and null, hence empty. -/
theorem eqOn_abs_of_ae_eq {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Ioo (-1) 1))
    (hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)), h x = |x|) :
    Set.EqOn h (fun x => |x|) (Set.Ioo (-1) 1) :=
  MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hc continuous_abs.continuousOn

/-- **No full-measure agreement with a function differentiable at the corner.** If `h` is
continuous on `(-1, 1)` and equals `|x|` almost everywhere there, then `h` is not differentiable
at `0`: by `eqOn_abs_of_ae_eq` it equals `|·|` near `0`. -/
theorem not_differentiableAt_of_ae_eq_abs {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Ioo (-1) 1))
    (hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)), h x = |x|) :
    ¬ DifferentiableAt ℝ h 0 := by
  intro hd
  have heq := eqOn_abs_of_ae_eq hc hae
  apply not_differentiableAt_abs_zero
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with y hy using (heq hy).symm

/-- The dense-corner function `x ↦ ∑' j, (1 / 2) ^ (j + 1) * |x - q j|`: the page's
`f(x) = ∑_{j ≥ 1} 2^{-j} |x - q_j|` with the index shifted to start at `0`. The weights
`(1 / 2) ^ (j + 1)` are positive and sum to `1`. -/
noncomputable def denseCorner (q : ℕ → ℝ) (x : ℝ) : ℝ := ∑' j, (1 / 2 : ℝ) ^ (j + 1) * |x - q j|

/-- The weights sum to one. -/
private lemma tsum_weights : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = 1 := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

private lemma summable_weights : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
  simp_rw [pow_succ]
  exact summable_geometric_two.mul_right _

/-- **Convergence.** If every `|q j| ≤ 1`, the series defining `denseCorner q x` converges: each
distance `|x - q j|` is at most `|x| + 1` and the weights sum to one. -/
theorem summable_denseCorner {q : ℕ → ℝ} (hq : ∀ j, |q j| ≤ 1) (x : ℝ) :
    Summable (fun j => (1 / 2 : ℝ) ^ (j + 1) * |x - q j|) := by
  refine (summable_weights.mul_right (|x| + 1)).of_nonneg_of_le
    (fun j => by positivity) (fun j => ?_)
  gcongr
  calc |x - q j| ≤ |x| + |q j| := abs_sub _ _
    _ ≤ |x| + 1 := by linarith [hq j]

/-- **Lipschitz bound one.** If every `|q j| ≤ 1`, then `denseCorner q` is `1`-Lipschitz: by the
reverse triangle inequality `||x - q j| - |y - q j|| ≤ |x - y|` termwise, and the weights sum
to one. -/
theorem lipschitzWith_denseCorner {q : ℕ → ℝ} (hq : ∀ j, |q j| ≤ 1) :
    LipschitzWith 1 (denseCorner q) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, denseCorner, denseCorner,
    ← (summable_denseCorner hq x).tsum_sub (summable_denseCorner hq y)]
  have hs : Summable (fun j => (1 / 2 : ℝ) ^ (j + 1) * |x - y|) := summable_weights.mul_right _
  have hb : ∀ j, |((1 / 2 : ℝ) ^ (j + 1) * |x - q j| - (1 / 2 : ℝ) ^ (j + 1) * |y - q j|)|
      ≤ (1 / 2 : ℝ) ^ (j + 1) * |x - y| := fun j => by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (by simpa using abs_abs_sub_abs_le_abs_sub (x - q j) (y - q j)) (by positivity)
  have hsum : Summable (fun j => (1 / 2 : ℝ) ^ (j + 1) * |x - q j|
      - (1 / 2 : ℝ) ^ (j + 1) * |y - q j|) :=
    (summable_denseCorner hq x).sub (summable_denseCorner hq y)
  calc |∑' j, ((1 / 2 : ℝ) ^ (j + 1) * |x - q j| - (1 / 2 : ℝ) ^ (j + 1) * |y - q j|)|
      ≤ ∑' j, (1 / 2 : ℝ) ^ (j + 1) * |x - y| := by
        rw [abs_le]
        constructor
        · rw [← tsum_neg]
          exact (hs.neg).tsum_le_tsum (fun j => neg_le_of_abs_le (hb j)) hsum
        · exact hsum.tsum_le_tsum (fun j => le_of_abs_le (hb j)) hs
    _ = |x - y| := by rw [tsum_mul_right, tsum_weights, one_mul]

/-- **A corner cannot be cancelled.** If `G` is differentiable at `p` and `c ≠ 0`, then
`x ↦ G x + c * |x - p|` is not differentiable at `p`; otherwise subtracting `G` and dividing
by `c` would make `|·|` differentiable at `0`. The hypothesis `c ≠ 0` is needed: for `c = 0`
the function is `G`. -/
theorem not_differentiableAt_add_abs {G : ℝ → ℝ} {p c : ℝ} (hG : DifferentiableAt ℝ G p)
    (hc : c ≠ 0) : ¬ DifferentiableAt ℝ (fun x => G x + c * |x - p|) p := by
  intro hF
  have h1 : DifferentiableAt ℝ (fun x => c⁻¹ * ((G x + c * |x - p|) - G x)) p :=
    (hF.sub hG).const_mul _
  have h2 : (fun x => c⁻¹ * ((G x + c * |x - p|) - G x)) = fun x => |x - p| := by
    funext x
    field_simp
    ring
  rw [h2] at h1
  have h3 : DifferentiableAt ℝ (fun y : ℝ => y + p) 0 := differentiableAt_id.add_const p
  have h4 : DifferentiableAt ℝ ((fun x => |x - p|) ∘ fun y : ℝ => y + p) 0 := by
    refine DifferentiableAt.comp (0 : ℝ) ?_ h3
    simpa using h1
  apply not_differentiableAt_abs_zero
  simpa [Function.comp_def] using h4

/-- **Separating the term with index `i`.** If every `|q j| ≤ 1`, then `denseCorner q x` is the
sum over `j ≠ i` (written with an `if`) plus the single term `(1 / 2) ^ (i + 1) * |x - q i|`. -/
theorem denseCorner_eq_add {q : ℕ → ℝ} (hq : ∀ j, |q j| ≤ 1) (i : ℕ) (x : ℝ) :
    denseCorner q x = (∑' j, if j = i then 0 else (1 / 2 : ℝ) ^ (j + 1) * |x - q j|)
      + (1 / 2 : ℝ) ^ (i + 1) * |x - q i| := by
  rw [denseCorner, (summable_denseCorner hq x).tsum_eq_add_tsum_ite i, add_comm]

/-- **The other terms are differentiable at `q i`.** If every `|q j| ≤ 1` and `q` is injective,
the sum of the terms with `j ≠ i` is differentiable at `q i`. Each such term is differentiable at
`q i` because `q j ≠ q i`, and its difference quotients there are bounded by the weight
`(1 / 2) ^ (j + 1)` (reverse triangle inequality); since the weights are summable, dominated
convergence lets the difference quotients of the sum converge to the sum of the derivatives. -/
theorem differentiableAt_tsum_ite {q : ℕ → ℝ} (hq : ∀ j, |q j| ≤ 1)
    (hinj : Function.Injective q) (i : ℕ) :
    DifferentiableAt ℝ (fun x => ∑' j, if j = i then 0 else (1 / 2 : ℝ) ^ (j + 1) * |x - q j|)
      (q i) := by
  set f : ℕ → ℝ → ℝ := fun j x => if j = i then 0 else (1 / 2 : ℝ) ^ (j + 1) * |x - q j|
    with hf
  have hsum : ∀ x, Summable (fun j => f j x) := fun x =>
    (summable_denseCorner hq x).of_nonneg_of_le
      (fun j => by simp only [hf]; split_ifs <;> positivity)
      (fun j => by simp only [hf]; split_ifs <;> first | positivity | exact le_rfl)
  -- the derivative of each term at `q i`
  have hd : ∀ j, ∃ d, HasDerivAt (f j) d (q i) := fun j => by
    by_cases hj : j = i
    · exact ⟨0, by simpa [hf, hj] using hasDerivAt_const (q i) (0 : ℝ)⟩
    · have hne : q i - q j ≠ 0 := sub_ne_zero.mpr fun h => hj (hinj h).symm
      refine ⟨(1 / 2 : ℝ) ^ (j + 1) * (SignType.sign (q i - q j) : ℝ), ?_⟩
      have := ((hasDerivAt_abs hne).comp (q i) ((hasDerivAt_id (q i)).sub_const (q j))).const_mul
        ((1 / 2 : ℝ) ^ (j + 1))
      simpa [hf, hj, Function.comp_def] using this
  choose d hd using hd
  refine (hasDerivAt_iff_tendsto_slope_zero.mpr ?_).differentiableAt (f' := ∑' j, d j)
  have hslope : (fun t : ℝ => t⁻¹ • ((∑' j, f j (q i + t)) - ∑' j, f j (q i)))
      = fun t => ∑' j, t⁻¹ • (f j (q i + t) - f j (q i)) := by
    funext t
    rw [← (hsum _).tsum_sub (hsum _), smul_eq_mul, ← tsum_mul_left]
    rfl
  rw [hslope]
  refine tendsto_tsum_of_dominated_convergence (bound := fun j => (1 / 2 : ℝ) ^ (j + 1))
    summable_weights (fun j => (hd j).tendsto_slope_zero) (Eventually.of_forall fun t j => ?_)
  rw [smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hj : j = i
  · simp [hf, hj]
  · simp only [hf, hj, ↓reduceIte]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ (j + 1))]
    have hle : |(|q i + t - q j| - |q i - q j|)| ≤ |t| := by
      simpa using abs_abs_sub_abs_le_abs_sub (q i + t - q j) (q i - q j)
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · calc |t|⁻¹ * ((1 / 2 : ℝ) ^ (j + 1) * |(|q i + t - q j| - |q i - q j|)|)
          ≤ |t|⁻¹ * ((1 / 2 : ℝ) ^ (j + 1) * |t|) := by gcongr
        _ = (1 / 2 : ℝ) ^ (j + 1) := by
          rw [mul_comm ((1 / 2 : ℝ) ^ (j + 1)), ← mul_assoc,
            inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

/-- **A corner at every `q i`.** If every `|q j| ≤ 1` and `q` is injective, `denseCorner q` is
not differentiable at any `q i`: it is a function differentiable at `q i`
(`differentiableAt_tsum_ite`) plus `(1 / 2) ^ (i + 1) * |x - q i|`, whose one-sided slopes at
`q i` differ by `2 * (1 / 2) ^ (i + 1)` (the page's jump `2^{1-i}` in its indexing). -/
theorem not_differentiableAt_denseCorner {q : ℕ → ℝ} (hq : ∀ j, |q j| ≤ 1)
    (hinj : Function.Injective q) (i : ℕ) : ¬ DifferentiableAt ℝ (denseCorner q) (q i) := by
  have h : denseCorner q = fun x =>
      (∑' j, if j = i then 0 else (1 / 2 : ℝ) ^ (j + 1) * |x - q j|)
        + (1 / 2 : ℝ) ^ (i + 1) * |x - q i| :=
    funext (denseCorner_eq_add hq i)
  rw [h]
  exact not_differentiableAt_add_abs (differentiableAt_tsum_ite hq hinj i) (by positivity)

/-- **No open region of agreement around a corner.** Under the same hypotheses, if `U` is open,
`q i ∈ U`, and `g` is differentiable at `q i` (for instance a `C¹` function), then `g` does not
agree with `denseCorner q` on `U`. -/
theorem not_eqOn_denseCorner {q : ℕ → ℝ} (hq : ∀ j, |q j| ≤ 1) (hinj : Function.Injective q)
    {U : Set ℝ} (hU : IsOpen U) {i : ℕ} (hi : q i ∈ U) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (q i)) : ¬ Set.EqOn g (denseCorner q) U := by
  intro hEq
  apply not_differentiableAt_denseCorner hq hinj i
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hi] with y hy using (hEq hy).symm

/-- **The exceptional measure count.** `∑' i, ε * (1 / 2) ^ (i + 2) = ε / 2`, the page's
`∑_{i ≥ 1} ε 2^{-i-1} = ε / 2` with the index shifted to start at `0`. -/
theorem tsum_exceptional (ε : ℝ) : ∑' i : ℕ, ε * (1 / 2 : ℝ) ^ (i + 2) = ε / 2 := by
  have : ∀ i : ℕ, ε * (1 / 2 : ℝ) ^ (i + 2) = ε / 4 * (1 / 2 : ℝ) ^ i := fun i => by
    rw [pow_add]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_two]
  ring

/-- **Removing the bad sets costs at most `ε / 2`.** For `ε ≥ 0` and sets `A i` with
`μ (A i) ≤ ε * (1 / 2) ^ (i + 2)`, the union has measure at most `ε / 2` (countable
subadditivity and `tsum_exceptional`). -/
theorem measure_iUnion_le_half {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {ε : ℝ} (hε : 0 ≤ ε) (A : ℕ → Set α)
    (hA : ∀ i, μ (A i) ≤ ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (i + 2))) :
    μ (⋃ i, A i) ≤ ENNReal.ofReal (ε / 2) := by
  have hs : Summable (fun i : ℕ => ε * (1 / 2 : ℝ) ^ (i + 2)) := by
    refine (summable_geometric_two.mul_left (ε / 4)).congr fun i => ?_
    rw [pow_add]
    ring
  calc μ (⋃ i, A i) ≤ ∑' i, μ (A i) := MeasureTheory.measure_iUnion_le A
    _ ≤ ∑' i, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (i + 2)) := ENNReal.tsum_le_tsum hA
    _ = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs, tsum_exceptional]

end RicciFlow.Analysis.CornerFillDenseCorners
