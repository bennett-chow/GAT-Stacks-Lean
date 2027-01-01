/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductGaussianTwoPoint
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Bamler.MetricFlow.ProductKernel
import RicciFlow.Bamler.MetricFlow.Lipschitz

/-!
# The Euclidean Cartesian product of metric flows need not be a metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 3.38
and Proposition 3.39 (p. 1157): the Cartesian product of two metric flows over the same time set,
with slices `𝒳¹_t × 𝒳²_t`, Euclidean distance `d¹²_t² = d¹_t² + d²_t²` and kernels
`ν¹_{x₁;s} ⊗ ν²_{x₂;s}`, is asserted to be a metric flow ("can be checked easily").

This file refutes that assertion for metric flows over the time set `{0, 1}`, which Definition 3.1
allows ("We don't require that I is an interval", Remark 3.2).

**The factors.** `twoPointFlow r D p` has slices `{0, r} ⊆ ℝ` at time `0` and `{0, D} ⊆ ℝ` at
time `1`. The backward kernel sends `0` to `p δ₀ + (1 - p) δ_r` and `D` to
`(1 - p) δ₀ + p δ_r`. When `1/2 ≤ p < 1`, `K(p) - K(1 - p) ≤ G` and
`(2p - 1)² r² + G² ≤ D²`, it satisfies the restricted Gaussian law of journal Lemma 3.3 and is a
metric flow (`twoPointFlow`). The proof uses the two-point gap bounds of
`ProductGaussianTwoPoint.lean`.

**The product.** For `factorA = twoPointFlow 400 41 (11/20)` and
`factorB = twoPointFlow 90 37 (7/10)`, the function `u(y₁, y₂) = -(4/5) y₁ - y₂` is 1-Lipschitz on
the Euclidean product slice `{0, 400} × {0, 90}` at time `0`. Its evolution under the product
kernels differs by `68` at the time-one points `(0, 0)` and `(41, 37)`, whose Euclidean distance is
`√3050 < 68`. Every metric flow preserves Lipschitz constants (`lipschitzWith_heat`, journal
Proposition 3.12(b)), so the product kernels violate the Gaussian law
(`not_restrictedGaussianLaw_productKernel`, `not_gaussianRegularizationLaw_productKernel`).

The mechanism: Lipschitz preservation (equivalently, `W₁`-contraction of the conjugate heat
kernels) does not tensorize for the Euclidean product metric when the slices are not length
spaces. On `{0, 400} × {0, 90}` the additive function `u` uses `4/5` of the first factor's
Lipschitz budget and all of the second's, which only a non-length product allows.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.ProductCounterexample

/-! ### Two-point slices and kernels -/

/-- The two times `{0, 1}`. -/
def twoTimes : Set ℝ := {0, 1}

/-- The two-point metric space `{0, c} ⊆ ℝ`. -/
abbrev TwoPointSlice (c : ℝ) : Type := ({0, c} : Set ℝ)

/-- A two-point slice is complete, being a finite subset of `ℝ`. -/
instance (c : ℝ) : CompleteSpace (TwoPointSlice c) :=
  (Set.toFinite ({0, c} : Set ℝ)).isClosed.completeSpace_coe

/-- The point `0` of `{0, c}`. -/
def TwoPointSlice.zero (c : ℝ) : TwoPointSlice c := ⟨0, by simp⟩

/-- The point `c` of `{0, c}`. -/
def TwoPointSlice.top (c : ℝ) : TwoPointSlice c := ⟨c, by simp⟩

/-- Every point of `{0, c}` is `0` or `c`. -/
theorem TwoPointSlice.eq_zero_or_eq_top {c : ℝ} (x : TwoPointSlice c) :
    x = TwoPointSlice.zero c ∨ x = TwoPointSlice.top c := by
  rcases x.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The two points of `{0, c}` are at distance `c`. -/
theorem TwoPointSlice.dist_zero_top {c : ℝ} (hc : 0 ≤ c) :
    dist (TwoPointSlice.zero c) (TwoPointSlice.top c) = c := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp [TwoPointSlice.zero, TwoPointSlice.top, abs_of_nonneg hc]

/-- The kernel sending `x` to `w(x) δ₀ + (1 - w(x)) δ_c`. -/
def twoPointKernel {c c' : ℝ} (w : TwoPointSlice c' → ℝ) :
    Kernel (TwoPointSlice c') (TwoPointSlice c) where
  toFun x := ENNReal.ofReal (w x) • Measure.dirac (TwoPointSlice.zero c) +
    ENNReal.ofReal (1 - w x) • Measure.dirac (TwoPointSlice.top c)
  measurable' := measurable_of_countable _

/-- The rows of a two-point kernel. -/
theorem twoPointKernel_apply {c c' : ℝ} (w : TwoPointSlice c' → ℝ) (x : TwoPointSlice c') :
    twoPointKernel (c := c) w x = ENNReal.ofReal (w x) • Measure.dirac (TwoPointSlice.zero c) +
      ENNReal.ofReal (1 - w x) • Measure.dirac (TwoPointSlice.top c) :=
  rfl

/-- A two-point kernel with weights in `[0, 1]` is Markov. -/
theorem isMarkovKernel_twoPointKernel {c c' : ℝ} {w : TwoPointSlice c' → ℝ}
    (hw : ∀ x, w x ∈ Icc (0 : ℝ) 1) : IsMarkovKernel (twoPointKernel (c := c) w) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [twoPointKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (hw x).1 (sub_nonneg.mpr (hw x).2)]
  simp

/-- Integrals against a two-point kernel row. -/
theorem integral_twoPointKernel {c c' : ℝ} {w : TwoPointSlice c' → ℝ}
    (hw : ∀ x, w x ∈ Icc (0 : ℝ) 1) (x : TwoPointSlice c') (φ : TwoPointSlice c → ℝ) :
    ∫ y, φ y ∂twoPointKernel w x =
      w x * φ (TwoPointSlice.zero c) + (1 - w x) * φ (TwoPointSlice.top c) := by
  rw [twoPointKernel_apply,
    integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
      (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (hw x).1, ENNReal.toReal_ofReal (sub_nonneg.mpr (hw x).2),
    smul_eq_mul, smul_eq_mul]

/-! ### A real inequality -/

/-- If a gap `A` is at most `l σ` and at most `G`, with `σ ≤ r / √T` and
`l² r² + G² ≤ D²`, then `A ≤ D / √(1 + T)`. -/
theorem le_div_sqrt_one_add_of_two_bounds {l r D G T A σ : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (hT : 0 < T) (hlaw : l ^ 2 * r ^ 2 + G ^ 2 ≤ D ^ 2)
    (hσ : σ ≤ (Real.sqrt T)⁻¹ * r) (hA1 : A ≤ l * σ) (hA2 : A ≤ G) :
    A ≤ (Real.sqrt (1 + T))⁻¹ * D := by
  set S := Real.sqrt T with hS
  set Q := Real.sqrt (1 + T) with hQ
  have hS0 : 0 < S := Real.sqrt_pos.mpr hT
  have hQ0 : 0 < Q := Real.sqrt_pos.mpr (by linarith)
  have hS2 : S ^ 2 = T := Real.sq_sqrt hT.le
  have hQ2 : Q ^ 2 = 1 + T := Real.sq_sqrt (by linarith)
  rw [inv_mul_eq_div, le_div_iff₀ hQ0]
  rcases le_or_gt (l ^ 2 * r ^ 2 * Q ^ 2) (D ^ 2 * S ^ 2) with h | h
  · -- the Lipschitz bound suffices
    have hσS : σ * S ≤ r := by
      have := mul_le_mul_of_nonneg_right hσ hS0.le
      rwa [mul_comm (S⁻¹) r, mul_assoc, inv_mul_cancel₀ hS0.ne', mul_one] at this
    have hkey : l * r * Q ≤ D * S := by
      have h0 : 0 ≤ l * r * Q := by positivity
      nlinarith [mul_nonneg hD hS0.le]
    have h1 : A * Q ≤ l * σ * Q := mul_le_mul_of_nonneg_right hA1 hQ0.le
    have h2 : l * σ * Q * S ≤ D * S := by
      have := mul_le_mul_of_nonneg_left hσS (mul_nonneg hl hQ0.le)
      nlinarith
    have h3 : l * σ * Q ≤ D := le_of_mul_le_mul_right h2 hS0
    linarith
  · -- the uniform bound suffices
    have hG : G ^ 2 * Q ^ 2 ≤ D ^ 2 := by
      rw [hQ2]
      rw [hQ2, hS2] at h
      nlinarith
    rcases le_or_gt A 0 with hA | hA
    · nlinarith
    · have hG0 : 0 < G := lt_of_lt_of_le hA hA2
      have : G * Q ≤ D := by nlinarith [mul_pos hG0 hQ0]
      nlinarith

/-! ### The two-point metric flows -/

section TwoPointFlow

variable (r D p : ℝ)

/-- The slice scale `r + (D - r) t`: `r` at time `0` and `D` at time `1`. -/
def twoPointScale (t : twoTimes) : ℝ := r + (D - r) * t

/-- The weight of `0` in the backward transition row: `p` or `1 - p` from time `1` to time `0`,
and the identity at equal times. -/
def twoPointWeight (s t : twoTimes) (x : TwoPointSlice (twoPointScale r D t)) : ℝ :=
  if (s : ℝ) < t then (if (x : ℝ) = 0 then p else 1 - p) else (if (x : ℝ) = 0 then 1 else 0)

/-- The backward transition kernels of the two-point flow. -/
def twoPointFlowKernel (s t : twoTimes) (_hst : s ≤ t) :
    Kernel (TwoPointSlice (twoPointScale r D t)) (TwoPointSlice (twoPointScale r D s)) :=
  twoPointKernel (twoPointWeight r D p s t)

variable {r D p}

/-- The two-point weights lie in `[0, 1]` when `0 ≤ p ≤ 1`. -/
theorem twoPointWeight_mem (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s t : twoTimes)
    (x : TwoPointSlice (twoPointScale r D t)) : twoPointWeight r D p s t x ∈ Icc (0 : ℝ) 1 := by
  unfold twoPointWeight
  split_ifs <;> constructor <;> linarith

/-- Each of the two times is `0` or `1`. -/
theorem mem_twoTimes (t : twoTimes) : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rcases t.2 with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- At equal times the two-point kernel is the identity. -/
theorem twoPointFlowKernel_refl (t : twoTimes) :
    twoPointFlowKernel r D p t t le_rfl = Kernel.id := by
  ext1 x
  rw [twoPointFlowKernel, twoPointKernel_apply, Kernel.id_apply]
  simp only [twoPointWeight, lt_self_iff_false, ↓reduceIte]
  rcases x.eq_zero_or_eq_top with rfl | rfl
  · simp [TwoPointSlice.zero]
  · by_cases h : (TwoPointSlice.top (twoPointScale r D t) : ℝ) = 0
    · have he : TwoPointSlice.top (twoPointScale r D t) =
          TwoPointSlice.zero (twoPointScale r D t) := Subtype.ext h
      simp only [h, ↓reduceIte]
      rw [he]
      simp
    · simp [h]

/-- The two-point kernels satisfy the reproduction formula. -/
theorem twoPointFlowKernel_comp (a b c : twoTimes) (hab : a ≤ b) (hbc : b ≤ c) :
    twoPointFlowKernel r D p a b hab ∘ₖ twoPointFlowKernel r D p b c hbc =
      twoPointFlowKernel r D p a c (hab.trans hbc) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [twoPointFlowKernel_refl]
    exact Kernel.id_comp _
  rcases eq_or_lt_of_le hbc with rfl | hbc'
  · rw [twoPointFlowKernel_refl]
    exact Kernel.comp_id _
  exfalso
  have h1 : (a : ℝ) < b := hab'
  have h2 : (b : ℝ) < c := hbc'
  rcases mem_twoTimes a with ha | ha <;> rcases mem_twoTimes b with hb | hb <;>
    rcases mem_twoTimes c with hc | hc <;> linarith

/-- The two-point kernels are Markov when `0 ≤ p ≤ 1`. -/
theorem twoPointFlowKernel_isMarkov (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s t : twoTimes) (hst : s ≤ t) :
    IsMarkovKernel (twoPointFlowKernel r D p s t hst) :=
  isMarkovKernel_twoPointKernel (twoPointWeight_mem hp0 hp1 s t)

/-- **The two-point flow satisfies the restricted Gaussian law** of journal Lemma 3.3, provided
`1/2 ≤ p < 1`, `K(p) - K(1 - p) ≤ G` and `(2p - 1)² r² + G² ≤ D²`. -/
theorem restrictedGaussianLaw_twoPointFlowKernel (hr : 0 < r) (hD : 0 < D) (hp : 1 / 2 ≤ p)
    (hp1 : p < 1) {G : ℝ} (hG : gaussianQuantileReal p - gaussianQuantileReal (1 - p) ≤ G)
    (hlaw : (2 * p - 1) ^ 2 * r ^ 2 + G ^ 2 ≤ D ^ 2) :
    RestrictedGaussianLaw (twoPointFlowKernel r D p) := by
  intro s t hst T hT f hf
  have hst' : (s : ℝ) < t := hst
  have hs : (s : ℝ) = 0 := by
    rcases mem_twoTimes s with h | h <;> rcases mem_twoTimes t with h' | h' <;> linarith
  have ht : (t : ℝ) = 1 := by
    rcases mem_twoTimes s with h | h <;> rcases mem_twoTimes t with h' | h' <;> linarith
  have hρs : twoPointScale r D s = r := by simp [twoPointScale, hs]
  have hρt : twoPointScale r D t = D := by simp [twoPointScale, ht]
  have hp0 : 0 ≤ p := by linarith
  set a := f (TwoPointSlice.zero _) with ha
  set b := f (TwoPointSlice.top _) with hb
  have hint (x : TwoPointSlice (twoPointScale r D t)) :
      ∫ y, gaussianProfile (f y) ∂twoPointFlowKernel r D p s t hst.le x =
        twoPointWeight r D p s t x * gaussianProfile a +
          (1 - twoPointWeight r D p s t x) * gaussianProfile b :=
    integral_twoPointKernel (twoPointWeight_mem hp0 hp1.le s t) x _
  have hw0 : twoPointWeight r D p s t (TwoPointSlice.zero _) = p := by
    simp [twoPointWeight, hst', TwoPointSlice.zero]
  have hw1 : twoPointWeight r D p s t (TwoPointSlice.top _) = 1 - p := by
    have hne : (TwoPointSlice.top (twoPointScale r D t) : ℝ) ≠ 0 := by
      change twoPointScale r D t ≠ 0
      rw [hρt]
      exact hD.ne'
    simp [twoPointWeight, hst', hne]
  -- the time-one values are the two mixtures
  have hg0 : gaussianQuantileReal
      (∫ y, gaussianProfile (f y) ∂twoPointFlowKernel r D p s t hst.le (TwoPointSlice.zero _)) =
        twoPointMixture p a b := by
    rw [hint, hw0, twoPointMixture]
  have hg1 : gaussianQuantileReal
      (∫ y, gaussianProfile (f y) ∂twoPointFlowKernel r D p s t hst.le (TwoPointSlice.top _)) =
        twoPointMixture p b a := by
    rw [hint, hw1, twoPointMixture]
    congr 1
    ring
  -- the initial Lipschitz bound
  have hσ : |a - b| ≤ (Real.sqrt T)⁻¹ * r := by
    have h : dist a b ≤ ((NNReal.sqrt T)⁻¹ : NNReal) * twoPointScale r D s := by
      have h' := hf.dist_le_mul (TwoPointSlice.zero _) (TwoPointSlice.top _)
      rwa [TwoPointSlice.dist_zero_top (c := twoPointScale r D s) (by rw [hρs]; exact hr.le)]
        at h'
    rw [hρs, Real.dist_eq] at h
    simpa using h
  have hgap : |twoPointMixture p a b - twoPointMixture p b a| ≤
      (Real.sqrt (1 + T))⁻¹ * D := by
    obtain ⟨h1, h2⟩ := abs_twoPointMixture_sub_le hp hp1 a b
    exact le_div_sqrt_one_add_of_two_bounds (by linarith) hr.le hD.le
      (NNReal.coe_pos.mpr hT) hlaw hσ h1 (h2.trans hG)
  have hK : ((NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ : NNReal) =
      ((Real.sqrt (1 + T))⁻¹ : ℝ) := by
    rw [hs, ht]
    simp
  have hdist : dist (TwoPointSlice.zero (twoPointScale r D t))
      (TwoPointSlice.top (twoPointScale r D t)) = D := by
    rw [TwoPointSlice.dist_zero_top (c := twoPointScale r D t) (by rw [hρt]; exact hD.le)]
    exact hρt
  refine ⟨fun x => gaussianQuantileReal
    (∫ y, gaussianProfile (f y) ∂twoPointFlowKernel r D p s t hst.le x), ?_, fun x => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hK]
    rcases x.eq_zero_or_eq_top with rfl | rfl <;> rcases y.eq_zero_or_eq_top with rfl | rfl
    · simp
    · rw [hg0, hg1, Real.dist_eq, hdist]
      exact hgap
    · rw [hg0, hg1, Real.dist_eq, dist_comm, hdist, abs_sub_comm]
      exact hgap
    · simp
  · rw [gaussianProfile_gaussianQuantileReal]
    rw [hint]
    exact twoPointMixture_arg_mem (twoPointWeight_mem hp0 hp1.le s t x).1
      (twoPointWeight_mem hp0 hp1.le s t x).2 a b

end TwoPointFlow

/-- **The two-point metric flow** over the times `{0, 1}`: slices `{0, r}` and `{0, D}`, and
backward rows `p δ₀ + (1 - p) δ_r` from `0` and `(1 - p) δ₀ + p δ_r` from `D`. -/
def twoPointFlow {r D p : ℝ} (hr : 0 < r) (hD : 0 < D) (hp : 1 / 2 ≤ p) (hp1 : p < 1) {G : ℝ}
    (hG : gaussianQuantileReal p - gaussianQuantileReal (1 - p) ≤ G)
    (hlaw : (2 * p - 1) ^ 2 * r ^ 2 + G ^ 2 ≤ D ^ 2) : MetricFlow.{0} twoTimes :=
  MetricFlow.ofRestrictedGaussianLaw (fun t => TwoPointSlice (twoPointScale r D t))
    (twoPointFlowKernel r D p) (markov := twoPointFlowKernel_isMarkov (by linarith) hp1.le)
    twoPointFlowKernel_refl twoPointFlowKernel_comp
    (restrictedGaussianLaw_twoPointFlowKernel hr hD hp hp1 hG hlaw)

/-- The time `0`. -/
def time0 : twoTimes := ⟨0, by simp [twoTimes]⟩

/-- The time `1`. -/
def time1 : twoTimes := ⟨1, by simp [twoTimes]⟩

/-- The time `0` precedes the time `1`. -/
theorem time0_le_time1 : time0 ≤ time1 := by
  change (0 : ℝ) ≤ 1
  norm_num

section TwoPointFlowRows

variable {r D p : ℝ} (hr : 0 < r) (hD : 0 < D) (hp : 1 / 2 ≤ p) (hp1 : p < 1) {G : ℝ}
  (hG : gaussianQuantileReal p - gaussianQuantileReal (1 - p) ≤ G)
  (hlaw : (2 * p - 1) ^ 2 * r ^ 2 + G ^ 2 ≤ D ^ 2)

include hr hD hp hp1 hG hlaw

/-- The backward row from the point `0` at time one: `p δ₀ + (1 - p) δ_r`. -/
theorem integral_twoPointFlow_zero (φ : TwoPointSlice (twoPointScale r D time0) → ℝ) :
    ∫ y, φ y ∂(twoPointFlow hr hD hp hp1 hG hlaw).kernel time0 time1 time0_le_time1
        (TwoPointSlice.zero (twoPointScale r D time1)) =
      p * φ (TwoPointSlice.zero _) + (1 - p) * φ (TwoPointSlice.top _) := by
  change ∫ y, φ y ∂twoPointKernel (twoPointWeight r D p time0 time1) _ = _
  rw [integral_twoPointKernel (twoPointWeight_mem (by linarith) hp1.le time0 time1)]
  have h01 : ((time0 : twoTimes) : ℝ) < time1 := by
    change (0 : ℝ) < 1
    norm_num
  simp [twoPointWeight, h01, TwoPointSlice.zero]

/-- The backward row from the point `D` at time one: `(1 - p) δ₀ + p δ_r`. -/
theorem integral_twoPointFlow_top (φ : TwoPointSlice (twoPointScale r D time0) → ℝ) :
    ∫ y, φ y ∂(twoPointFlow hr hD hp hp1 hG hlaw).kernel time0 time1 time0_le_time1
        (TwoPointSlice.top (twoPointScale r D time1)) =
      (1 - p) * φ (TwoPointSlice.zero _) + p * φ (TwoPointSlice.top _) := by
  change ∫ y, φ y ∂twoPointKernel (twoPointWeight r D p time0 time1) _ = _
  rw [integral_twoPointKernel (twoPointWeight_mem (by linarith) hp1.le time0 time1)]
  have h01 : ((time0 : twoTimes) : ℝ) < time1 := by
    change (0 : ℝ) < 1
    norm_num
  have hne : (TwoPointSlice.top (twoPointScale r D time1) : ℝ) ≠ 0 := by
    change r + (D - r) * 1 ≠ 0
    linarith
  simp [twoPointWeight, h01, hne]

end TwoPointFlowRows

/-! ### The product refutation -/

universe u

/-- **Lipschitz preservation on a Gaussian product.** If the product kernels of two metric flows
satisfied the restricted Gaussian law, they would be the kernels of the metric flow
`MetricFlow.ofRestrictedGaussianLaw`, so their heat evolution would preserve every Lipschitz
constant on the Euclidean product slices (journal Proposition 3.12(b), `lipschitzWith_heat`). -/
theorem lipschitzWith_productKernel_of_restrictedGaussianLaw {I : Set ℝ}
    (F G : MetricFlow.{u} I) (h : RestrictedGaussianLaw (productKernel F G)) (s t : I)
    (hst : s ≤ t) {L : NNReal} (u : ProductSlice F G s → ℝ) (hu : LipschitzWith L u)
    (hi : ∀ x, Integrable u (productKernel F G s t hst x)) :
    LipschitzWith L (fun x => ∫ y, u y ∂productKernel F G s t hst x) :=
  lipschitzWith_heat (MetricFlow.ofRestrictedGaussianLaw (ProductSlice F G) (productKernel F G)
    (productKernel_refl F G) (productKernel_comp F G) h) s t hst u hu hi

/-- Additive functions are integrable against the product kernels. -/
theorem integrable_productKernel_add {I : Set ℝ} (F G : MetricFlow.{u} I) {s t : I}
    (hst : s ≤ t) (x : ProductSlice F G t) {a : F.Slice s → ℝ} {b : G.Slice s → ℝ}
    (ha : Integrable a (F.kernel s t hst x.fst)) (hb : Integrable b (G.kernel s t hst x.snd)) :
    Integrable (fun y : ProductSlice F G s => a y.fst + b y.snd) (productKernel F G s t hst x) := by
  rw [productKernel_apply, integrable_map_equiv]
  exact (ha.comp_fst _).add (hb.comp_snd _)

/-- Integrals of additive functions against the product kernels split into the factor
integrals. -/
theorem integral_productKernel_add {I : Set ℝ} (F G : MetricFlow.{u} I) {s t : I}
    (hst : s ≤ t) (x : ProductSlice F G t) {a : F.Slice s → ℝ} {b : G.Slice s → ℝ}
    (ha : Integrable a (F.kernel s t hst x.fst)) (hb : Integrable b (G.kernel s t hst x.snd)) :
    ∫ y, (a y.fst + b y.snd) ∂productKernel F G s t hst x =
      (∫ y, a y ∂F.kernel s t hst x.fst) + ∫ y, b y ∂G.kernel s t hst x.snd := by
  rw [productKernel_apply, integral_map_equiv]
  change ∫ q : F.Slice s × G.Slice s, (a q.1 + b q.2) ∂_ = _
  rw [integral_add (ha.comp_fst _) (hb.comp_snd _), integral_fun_fst, integral_fun_snd]
  simp

/-- The Euclidean product distance as a square root. -/
theorem dist_productSlice_eq_sqrt {I : Set ℝ} {F G : MetricFlow.{u} I} {t : I}
    (x y : ProductSlice F G t) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [dist_productSlice, Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_two]

/-- The first factor of the counterexample: distances `400` at time `0` and `41` at time `1`,
weight `11/20`. -/
def factorA : MetricFlow.{0} twoTimes :=
  twoPointFlow (r := 400) (D := 41) (p := 11 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (quantile_gap_le_two (by norm_num) (by norm_num)) (by norm_num)

/-- The second factor of the counterexample: distances `90` at time `0` and `37` at time `1`,
weight `7/10`. -/
def factorB : MetricFlow.{0} twoTimes :=
  twoPointFlow (r := 90) (D := 37) (p := 7 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (quantile_gap_le_two (by norm_num) (by norm_num)) (by norm_num)

/-- The real coordinate of a point of `factorA`. -/
private def coordA (t : twoTimes) (y : factorA.Slice t) : ℝ :=
  (show TwoPointSlice (twoPointScale 400 41 t) from y).val

/-- The real coordinate of a point of `factorB`. -/
private def coordB (t : twoTimes) (y : factorB.Slice t) : ℝ :=
  (show TwoPointSlice (twoPointScale 90 37 t) from y).val

/-- At time `0` the coordinate of `factorA` is `0` or `400`. -/
private theorem coordA_time0 (y : factorA.Slice time0) :
    coordA time0 y = 0 ∨ coordA time0 y = 400 := by
  rcases (show TwoPointSlice (twoPointScale 400 41 time0) from y).2 with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (by norm_num [twoPointScale, time0]))

/-- At time `0` the coordinate of `factorB` is `0` or `90`. -/
private theorem coordB_time0 (y : factorB.Slice time0) :
    coordB time0 y = 0 ∨ coordB time0 y = 90 := by
  rcases (show TwoPointSlice (twoPointScale 90 37 time0) from y).2 with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (by norm_num [twoPointScale, time0]))

/-- Distances in `factorA` are differences of coordinates. -/
private theorem dist_eq_coordA {t : twoTimes} (y y' : factorA.Slice t) :
    dist y y' = |coordA t y - coordA t y'| :=
  rfl

/-- Distances in `factorB` are differences of coordinates. -/
private theorem dist_eq_coordB {t : twoTimes} (y y' : factorB.Slice t) :
    dist y y' = |coordB t y - coordB t y'| :=
  rfl

/-- **Refutation of journal Proposition 3.39 (first assertion).** The product kernels
`ν¹_{x₁;s} ⊗ ν²_{x₂;s}` of the metric flows `factorA` and `factorB` on the Euclidean product
slices violate the restricted Gaussian law of journal Lemma 3.3.

The 1-Lipschitz function `u(y₁, y₂) = -(4/5) y₁ - y₂` on `{0, 400} × {0, 90}` evolves to values
`-171` and `-239` at the time-one points `(0, 0)` and `(41, 37)`, which are `√3050 < 68` apart. -/
theorem not_restrictedGaussianLaw_productKernel :
    ¬ RestrictedGaussianLaw (productKernel factorA factorB) := by
  intro h
  have hA0 : twoPointScale 400 41 time0 = 400 := by norm_num [twoPointScale, time0]
  have hB0 : twoPointScale 90 37 time0 = 90 := by norm_num [twoPointScale, time0]
  have hA1 : twoPointScale 400 41 time1 = 41 := by norm_num [twoPointScale, time1]
  have hB1 : twoPointScale 90 37 time1 = 37 := by norm_num [twoPointScale, time1]
  -- the time-zero test function
  let a : factorA.Slice time0 → ℝ := fun y => -(4 / 5) * coordA time0 y
  let b : factorB.Slice time0 → ℝ := fun y => -coordB time0 y
  let u : ProductSlice factorA factorB time0 → ℝ := fun y => a y.fst + b y.snd
  have hu : LipschitzWith 1 u := by
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    rw [dist_productSlice_eq_sqrt, NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_coordA,
      dist_eq_coordB, sq_abs, sq_abs]
    apply Real.abs_le_sqrt
    simp only [u, a, b]
    rcases coordA_time0 y.fst with h1 | h1 <;> rcases coordA_time0 y'.fst with h2 | h2 <;>
      rcases coordB_time0 y.snd with h3 | h3 <;> rcases coordB_time0 y'.snd with h4 | h4 <;>
      · rw [h1, h2, h3, h4]
        norm_num
  -- the factor rows are finite sums of point masses
  have : Finite (factorA.Slice time0) :=
    (inferInstance : Finite (TwoPointSlice (twoPointScale 400 41 time0)))
  have : Finite (factorB.Slice time0) :=
    (inferInstance : Finite (TwoPointSlice (twoPointScale 90 37 time0)))
  have : MeasurableSingletonClass (factorA.Slice time0) :=
    (inferInstance : MeasurableSingletonClass (TwoPointSlice (twoPointScale 400 41 time0)))
  have : MeasurableSingletonClass (factorB.Slice time0) :=
    (inferInstance : MeasurableSingletonClass (TwoPointSlice (twoPointScale 90 37 time0)))
  have hi (x : ProductSlice factorA factorB time1) :
      Integrable u (productKernel factorA factorB time0 time1 time0_le_time1 x) :=
    integrable_productKernel_add factorA factorB time0_le_time1 x Integrable.of_finite
      Integrable.of_finite
  have hL := (lipschitzWith_productKernel_of_restrictedGaussianLaw factorA factorB h time0 time1
    time0_le_time1 u hu hi).dist_le_mul
  -- the two time-one points
  let x0 : ProductSlice factorA factorB time1 := WithLp.toLp 2
    ((TwoPointSlice.zero (twoPointScale 400 41 time1) : factorA.Slice time1),
      (TwoPointSlice.zero (twoPointScale 90 37 time1) : factorB.Slice time1))
  let x1 : ProductSlice factorA factorB time1 := WithLp.toLp 2
    ((TwoPointSlice.top (twoPointScale 400 41 time1) : factorA.Slice time1),
      (TwoPointSlice.top (twoPointScale 90 37 time1) : factorB.Slice time1))
  have hIA0 : ∫ y, a y ∂factorA.kernel time0 time1 time0_le_time1 x0.fst = -144 := by
    have h := integral_twoPointFlow_zero (r := 400) (D := 41) (p := 11 / 20) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (quantile_gap_le_two (by norm_num) (by norm_num))
      (by norm_num) a
    refine h.trans ?_
    simp only [a, coordA, TwoPointSlice.zero, TwoPointSlice.top, hA0]
    norm_num
  have hIA1 : ∫ y, a y ∂factorA.kernel time0 time1 time0_le_time1 x1.fst = -176 := by
    have h := integral_twoPointFlow_top (r := 400) (D := 41) (p := 11 / 20) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (quantile_gap_le_two (by norm_num) (by norm_num))
      (by norm_num) a
    refine h.trans ?_
    simp only [a, coordA, TwoPointSlice.zero, TwoPointSlice.top, hA0]
    norm_num
  have hIB0 : ∫ y, b y ∂factorB.kernel time0 time1 time0_le_time1 x0.snd = -27 := by
    have h := integral_twoPointFlow_zero (r := 90) (D := 37) (p := 7 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (quantile_gap_le_two (by norm_num) (by norm_num))
      (by norm_num) b
    refine h.trans ?_
    simp only [b, coordB, TwoPointSlice.zero, TwoPointSlice.top, hB0]
    norm_num
  have hIB1 : ∫ y, b y ∂factorB.kernel time0 time1 time0_le_time1 x1.snd = -63 := by
    have h := integral_twoPointFlow_top (r := 90) (D := 37) (p := 7 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (quantile_gap_le_two (by norm_num) (by norm_num))
      (by norm_num) b
    refine h.trans ?_
    simp only [b, coordB, TwoPointSlice.zero, TwoPointSlice.top, hB0]
    norm_num
  have hU0 : ∫ y, u y ∂productKernel factorA factorB time0 time1 time0_le_time1 x0 = -171 := by
    rw [integral_productKernel_add factorA factorB time0_le_time1 x0 Integrable.of_finite
      Integrable.of_finite, hIA0, hIB0]
    norm_num
  have hU1 : ∫ y, u y ∂productKernel factorA factorB time0 time1 time0_le_time1 x1 = -239 := by
    rw [integral_productKernel_add factorA factorB time0_le_time1 x1 Integrable.of_finite
      Integrable.of_finite, hIA1, hIB1]
    norm_num
  have hd : dist x0 x1 = Real.sqrt (41 ^ 2 + 37 ^ 2) := by
    rw [dist_productSlice_eq_sqrt]
    have e1 : dist x0.fst x1.fst = 41 := by
      change dist (TwoPointSlice.zero (twoPointScale 400 41 time1))
        (TwoPointSlice.top (twoPointScale 400 41 time1)) = 41
      rw [TwoPointSlice.dist_zero_top (by rw [hA1]; norm_num), hA1]
    have e2 : dist x0.snd x1.snd = 37 := by
      change dist (TwoPointSlice.zero (twoPointScale 90 37 time1))
        (TwoPointSlice.top (twoPointScale 90 37 time1)) = 37
      rw [TwoPointSlice.dist_zero_top (by rw [hB1]; norm_num), hB1]
    rw [e1, e2]
  have hcontra := hL x0 x1
  rw [hU0, hU1, hd, Real.dist_eq, NNReal.coe_one, one_mul] at hcontra
  have hlt : Real.sqrt (41 ^ 2 + 37 ^ 2) < 68 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h68 : (68 : ℝ) ≤ Real.sqrt (41 ^ 2 + 37 ^ 2) := by
    have e : |(-171 : ℝ) - -239| = 68 := by norm_num
    rwa [e] at hcontra
  linarith

/-- **Refutation of journal Proposition 3.39 (first assertion), full law.** The product kernels
of `factorA` and `factorB` violate the full Gaussian regularization law of journal
Definition 3.1(6), so the Euclidean Cartesian product of these two metric flows is not a metric
flow. -/
theorem not_gaussianRegularizationLaw_productKernel :
    ¬ GaussianRegularizationLaw (productKernel factorA factorB) :=
  fun h => not_restrictedGaussianLaw_productKernel h.restricted

/-- There are metric flows over a common time set whose Euclidean Cartesian product, with the
product kernels of journal Definition 3.38, violates the Gaussian regularization law. -/
theorem exists_not_gaussianRegularizationLaw_productKernel :
    ∃ F G : MetricFlow.{0} twoTimes, ¬ GaussianRegularizationLaw (productKernel F G) :=
  ⟨factorA, factorB, not_gaussianRegularizationLaw_productKernel⟩

end Bamler.MetricFlow.ProductCounterexample
