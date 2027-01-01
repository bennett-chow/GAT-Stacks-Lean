/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductSolitonEuclideanTwoPointLaw
import RicciFlow.Bamler.MetricFlow.ProductGaussianCounterexample
import RicciFlow.Bamler.MetricFlow.SolitonEmptyExample

/-!
# The two-point shrinking soliton

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Definition 3.1 (metric flows), Lemma 3.3 (the restricted Gaussian law), Definition 3.40
(conjugate heat flows) and Definition 3.42 (metric solitons, with the repository's corrections
`√|t|` and `σ = log(s/t) ≥ 0`; see `MetricFlow/Soliton.lean`). This is the first factor `𝒯` of
the refutation of the Euclidean Proposition 3.45 (`ProductSolitonEuclidean.lean`).

**The flow** `twoPointSoliton c hc`, for `c² ≥ 24`, over the times `(-∞, 0)`:
- the slice at time `t` is the two-point set `{0, c√|t|} ⊆ ℝ` (`twoPointSolitonScale`);
- for `s ≤ t` the backward kernel keeps the point `0` with probability
  `p = (1 + √(t/s))/2` (`twoPointSolitonStay`) and moves it with probability `1 - p`, and
  symmetrically for the point `c√|t|`.

The identity and reproduction laws reduce to `√(t/s)√(s/r) = √(t/r)`
(`twoPointSolitonStay_comp`). The restricted Gaussian law of journal Lemma 3.3 is the slice
form `abs_twoPointMixture_sub_le_soliton` of `ProductSolitonEuclideanTwoPointLaw.lean`, which
is where `c² ≥ 24` is used.

**The soliton.** With the uniform conjugate heat flow `twoPointSolitonPotential`
(`μ_t = ½ δ₀ + ½ δ_{c√|t|}`), the flow is a metric soliton
(`isMetricSoliton_twoPointSoliton`). The model is `X = {0, c}`, the slice isometries are
`x ↦ x/√|t|`, the potential is uniform and the model measures `ν'_{y;σ}` keep `y` with
probability `(1 + e^{-σ/2})/2` (`twoPointModelStay`). The kernel equation is the identity
`e^{-log(s/t)/2} = √(t/s)` (`twoPointSolitonStay_eq_twoPointModelStay`).

The file ends with the row integrals at the two points and the values used by the product
refutation: at `s = -4`, `t = -1`, `p = 3/4`, and for `c = 20` the slices are `{0, 40}` and
`{0, 20}`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.ProductSolitonEuclidean

open ProductCounterexample

/-! ### Two-point kernels with stay weights -/

/-- A point of `{0, c}` has coordinate `0` exactly when it is the point `0`. -/
private theorem coe_eq_zero_iff_eq_zero {c : ℝ} (x : TwoPointSlice c) :
    (x : ℝ) = 0 ↔ x = TwoPointSlice.zero c :=
  ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

/-- A point of `{0, c}` with nonzero coordinate is the point `c`. -/
private theorem eq_top_of_coe_ne_zero {c : ℝ} {x : TwoPointSlice c} (hx : (x : ℝ) ≠ 0) :
    x = TwoPointSlice.top c := by
  rcases x.eq_zero_or_eq_top with h | h
  · exact absurd (by rw [h]; rfl) hx
  · exact h

/-- The point `c` of `{0, c}` has coordinate `c`. -/
private theorem coe_top (c : ℝ) : ((TwoPointSlice.top c : TwoPointSlice c) : ℝ) = c := rfl

/-- The weight `p` at the point `0` and `1 - p` at the other point: the backward row from `x`
puts this weight on `0`, so it keeps `x` with probability `p`. -/
def twoPointStayWeight (p : ℝ) {c : ℝ} (x : TwoPointSlice c) : ℝ :=
  if (x : ℝ) = 0 then p else 1 - p

/-- The stay weight at the point `0` is `p`. -/
@[simp] theorem twoPointStayWeight_zero (p c : ℝ) :
    twoPointStayWeight p (TwoPointSlice.zero c) = p := by
  simp [twoPointStayWeight, TwoPointSlice.zero]

/-- The stay weight at the point `c ≠ 0` is `1 - p`. -/
theorem twoPointStayWeight_top (p : ℝ) {c : ℝ} (hc : c ≠ 0) :
    twoPointStayWeight p (TwoPointSlice.top c) = 1 - p := by
  simp [twoPointStayWeight, coe_top, hc]

/-- Stay weights lie in `[0, 1]` for `p ∈ [0, 1]`. -/
theorem twoPointStayWeight_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : ℝ} (x : TwoPointSlice c) :
    twoPointStayWeight p x ∈ Icc (0 : ℝ) 1 := by
  unfold twoPointStayWeight
  split_ifs <;> constructor <;> linarith

/-- Stay weights only see whether the coordinate vanishes. -/
theorem twoPointStayWeight_congr (p : ℝ) {c c' : ℝ} {x : TwoPointSlice c} {y : TwoPointSlice c'}
    (h : (x : ℝ) = 0 ↔ (y : ℝ) = 0) : twoPointStayWeight p x = twoPointStayWeight p y := by
  unfold twoPointStayWeight
  by_cases hx : (x : ℝ) = 0
  · simp [hx, h.mp hx]
  · simp [hx, mt h.mpr hx]

/-- **Reproduction of two-point kernels**: composing the kernels with weights `w₁` and `w₂`
gives the kernel with weight `w₂(x) w₁(0) + (1 - w₂(x)) w₁(c₂)`. -/
theorem twoPointKernel_comp {c₁ c₂ c₃ : ℝ} {w₁ : TwoPointSlice c₂ → ℝ}
    {w₂ w₃ : TwoPointSlice c₃ → ℝ} (hw₁ : ∀ y, w₁ y ∈ Icc (0 : ℝ) 1)
    (hw₂ : ∀ x, w₂ x ∈ Icc (0 : ℝ) 1)
    (hw₃ : ∀ x, w₃ x = w₂ x * w₁ (TwoPointSlice.zero c₂) +
      (1 - w₂ x) * w₁ (TwoPointSlice.top c₂)) :
    twoPointKernel (c := c₁) w₁ ∘ₖ twoPointKernel (c := c₂) w₂ = twoPointKernel w₃ := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ _ hA, twoPointKernel_apply (c := c₂) w₂ x, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [twoPointKernel_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  obtain ⟨h20, h21⟩ := hw₂ x
  obtain ⟨h00, h01⟩ := hw₁ (TwoPointSlice.zero c₂)
  obtain ⟨h10, h11⟩ := hw₁ (TwoPointSlice.top c₂)
  have e₁ : ENNReal.ofReal (w₃ x) =
      ENNReal.ofReal (w₂ x) * ENNReal.ofReal (w₁ (TwoPointSlice.zero c₂)) +
        ENNReal.ofReal (1 - w₂ x) * ENNReal.ofReal (w₁ (TwoPointSlice.top c₂)) := by
    rw [← ENNReal.ofReal_mul h20, ← ENNReal.ofReal_mul (sub_nonneg.mpr h21),
      ← ENNReal.ofReal_add (mul_nonneg h20 h00) (mul_nonneg (sub_nonneg.mpr h21) h10), hw₃]
  have e₂ : ENNReal.ofReal (1 - w₃ x) =
      ENNReal.ofReal (w₂ x) * ENNReal.ofReal (1 - w₁ (TwoPointSlice.zero c₂)) +
        ENNReal.ofReal (1 - w₂ x) * ENNReal.ofReal (1 - w₁ (TwoPointSlice.top c₂)) := by
    rw [← ENNReal.ofReal_mul h20, ← ENNReal.ofReal_mul (sub_nonneg.mpr h21),
      ← ENNReal.ofReal_add (mul_nonneg h20 (sub_nonneg.mpr h01))
        (mul_nonneg (sub_nonneg.mpr h21) (sub_nonneg.mpr h11)), hw₃]
    congr 1
    ring
  rw [e₁, e₂]
  ring

/-- Reproduction of stay kernels: keeping with probability `p₂` and then `p₁` keeps with
probability `p₁ p₂ + (1 - p₁)(1 - p₂)`. -/
theorem twoPointKernel_stay_comp {c₁ c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁)
    (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    twoPointKernel (c := c₁) (twoPointStayWeight p₁ : TwoPointSlice c₂ → ℝ) ∘ₖ
        twoPointKernel (c := c₂) (twoPointStayWeight p₂ : TwoPointSlice c₃ → ℝ) =
      twoPointKernel (twoPointStayWeight (p₁ * p₂ + (1 - p₁) * (1 - p₂))) := by
  refine twoPointKernel_comp (twoPointStayWeight_mem hp₁0 hp₁1)
    (twoPointStayWeight_mem hp₂0 hp₂1) fun x => ?_
  rw [twoPointStayWeight_zero, twoPointStayWeight_top _ hc₂]
  unfold twoPointStayWeight
  split_ifs <;> ring

/-- Pushforward of a two-point row along any map. -/
theorem map_twoPointKernel {c c' : ℝ} (w : TwoPointSlice c' → ℝ) (x : TwoPointSlice c')
    {Y : Type*} [MeasurableSpace Y] (φ : TwoPointSlice c → Y) :
    (twoPointKernel (c := c) w x).map φ =
      ENNReal.ofReal (w x) • Measure.dirac (φ (TwoPointSlice.zero c)) +
        ENNReal.ofReal (1 - w x) • Measure.dirac (φ (TwoPointSlice.top c)) := by
  have hφ : Measurable φ := measurable_of_countable φ
  rw [twoPointKernel_apply, Measure.map_add _ _ hφ, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hφ, Measure.map_dirac' hφ]
  all_goals exact hφ.aemeasurable

/-! ### The uniform measure -/

/-- The uniform probability measure `½ δ₀ + ½ δ_c` on `{0, c}`. -/
def twoPointUniform (c : ℝ) : Measure (TwoPointSlice c) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (TwoPointSlice.zero c) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (TwoPointSlice.top c)

/-- The uniform measure is the row of the two-point kernel with constant weight `½`. -/
theorem twoPointUniform_eq_twoPointKernel (c : ℝ) {c' : ℝ} (x : TwoPointSlice c') :
    twoPointUniform c = twoPointKernel (c := c) (fun _ => 1 / 2) x := by
  rw [twoPointKernel_apply, twoPointUniform]
  norm_num

/-- The uniform measure is a probability measure. -/
instance isProbabilityMeasure_twoPointUniform (c : ℝ) :
    IsProbabilityMeasure (twoPointUniform c) := by
  rw [twoPointUniform_eq_twoPointKernel c (TwoPointSlice.zero c)]
  have := isMarkovKernel_twoPointKernel (c := c) (c' := c) (w := fun _ => 1 / 2)
    fun _ => ⟨by norm_num, by norm_num⟩
  infer_instance

/-- Stay kernels preserve the uniform measure. -/
theorem bind_twoPointUniform {c c' : ℝ} (hc : c' ≠ 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointUniform c').bind (twoPointKernel (c := c) (twoPointStayWeight p)) =
      twoPointUniform c := by
  rw [twoPointUniform_eq_twoPointKernel c' (TwoPointSlice.zero c'), ← Kernel.comp_apply,
    twoPointKernel_comp (w₃ := fun _ => 1 / 2) (twoPointStayWeight_mem hp0 hp1)
      (fun _ => ⟨by norm_num, by norm_num⟩) fun _ => ?_,
    ← twoPointUniform_eq_twoPointKernel]
  rw [twoPointStayWeight_zero, twoPointStayWeight_top _ hc]
  ring

/-! ### The soliton data -/

/-- The slice scale `c √|t|`: the slice at time `t` is `{0, c√|t|}`. -/
def twoPointSolitonScale (c t : ℝ) : ℝ := c * Real.sqrt (-t)

/-- The stay probability `(1 + √(t/s))/2` of the backward kernel from time `t` to time `s`. -/
def twoPointSolitonStay (s t : ℝ) : ℝ := (1 + Real.sqrt (t / s)) / 2

/-- The stay probability `(1 + e^{-σ/2})/2` of the model measures at parameter `σ`. -/
def twoPointModelStay (σ : ℝ) : ℝ := (1 + Real.exp (-σ / 2)) / 2

/-- The slice scale `c√|t|` is nonzero for `c ≠ 0` and `t < 0`. -/
theorem twoPointSolitonScale_ne_zero {c t : ℝ} (hc : c ≠ 0) (ht : t < 0) :
    twoPointSolitonScale c t ≠ 0 :=
  mul_ne_zero hc (Real.sqrt_pos.mpr (by linarith)).ne'

/-- `c ≠ 0` whenever `c² ≥ 24`. -/
theorem ne_zero_of_le_sq {c : ℝ} (hc : 24 ≤ c ^ 2) : c ≠ 0 := by
  rintro rfl
  norm_num at hc

/-- For `s ≤ t < 0` the stay probability lies in `[0, 1]`. -/
theorem twoPointSolitonStay_mem {s t : ℝ} (hst : s ≤ t) (ht : t < 0) :
    0 ≤ twoPointSolitonStay s t ∧ twoPointSolitonStay s t ≤ 1 := by
  have hs : s < 0 := lt_of_le_of_lt hst ht
  have h1 : Real.sqrt (t / s) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one_of_neg hs).mpr hst)
  have h0 := Real.sqrt_nonneg (t / s)
  unfold twoPointSolitonStay
  constructor <;> linarith

/-- At equal times the stay probability is `1`. -/
theorem twoPointSolitonStay_self {t : ℝ} (ht : t ≠ 0) : twoPointSolitonStay t t = 1 := by
  simp [twoPointSolitonStay, div_self ht]

/-- The stay probabilities reproduce: `p(r, s) p(s, t) + (1 - p(r, s))(1 - p(s, t)) = p(r, t)`,
from `√(s/r) √(t/s) = √(t/r)`. -/
theorem twoPointSolitonStay_comp {r s t : ℝ} (hr : r < 0) (hs : s < 0) (_ht : t < 0) :
    twoPointSolitonStay r s * twoPointSolitonStay s t +
        (1 - twoPointSolitonStay r s) * (1 - twoPointSolitonStay s t) =
      twoPointSolitonStay r t := by
  have hsr : 0 ≤ s / r := (div_pos_of_neg_of_neg hs hr).le
  have hprod : Real.sqrt (s / r) * Real.sqrt (t / s) = Real.sqrt (t / r) := by
    have hs0 : s ≠ 0 := hs.ne
    have hr0 : r ≠ 0 := hr.ne
    rw [← Real.sqrt_mul hsr]
    congr 1
    field_simp
  unfold twoPointSolitonStay
  rw [← hprod]
  ring

/-- For `σ ≥ 0` the model stay probability lies in `[0, 1]`. -/
theorem twoPointModelStay_mem {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ twoPointModelStay σ ∧ twoPointModelStay σ ≤ 1 := by
  have h0 := Real.exp_pos (-σ / 2)
  have h1 : Real.exp (-σ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold twoPointModelStay
  constructor <;> linarith

/-- **The soliton bridge**: `√(t/s) = e^{-log(s/t)/2}`, so the flow's stay probability is the
model's at the parameter `σ = log(s/t)`. -/
theorem twoPointSolitonStay_eq_twoPointModelStay {s t : ℝ} (hs : s < 0) (ht : t < 0) :
    twoPointSolitonStay s t = twoPointModelStay (Real.log (s / t)) := by
  have hts : 0 < t / s := div_pos_of_neg_of_neg ht hs
  have h : Real.sqrt (t / s) = Real.exp (-Real.log (s / t) / 2) := by
    rw [← Real.exp_log (Real.sqrt_pos.mpr hts), Real.log_sqrt hts.le, ← inv_div s t,
      Real.log_inv]
  rw [twoPointSolitonStay, twoPointModelStay, h]

/-! ### The backward kernels -/

/-- The backward kernel of the two-point soliton from time `t` to time `s ≤ t`: the row from
`x ∈ {0, c√|t|}` keeps `x` with probability `(1 + √(t/s))/2`. -/
def twoPointSolitonKernel (c : ℝ) (s t : Iio (0 : ℝ)) (_hst : s ≤ t) :
    Kernel (TwoPointSlice (twoPointSolitonScale c t)) (TwoPointSlice (twoPointSolitonScale c s)) :=
  twoPointKernel (twoPointStayWeight (twoPointSolitonStay s t))

/-- The backward kernels of the two-point soliton are Markov. -/
theorem isMarkovKernel_twoPointSolitonKernel (c : ℝ) (s t : Iio (0 : ℝ)) (hst : s ≤ t) :
    IsMarkovKernel (twoPointSolitonKernel c s t hst) :=
  isMarkovKernel_twoPointKernel (twoPointStayWeight_mem
    (twoPointSolitonStay_mem (Subtype.coe_le_coe.mpr hst) t.2).1
    (twoPointSolitonStay_mem (Subtype.coe_le_coe.mpr hst) t.2).2)

/-- At equal times the kernel is the identity. -/
theorem twoPointSolitonKernel_refl (c : ℝ) (t : Iio (0 : ℝ)) :
    twoPointSolitonKernel c t t le_rfl = Kernel.id := by
  ext1 x
  rw [twoPointSolitonKernel, twoPointSolitonStay_self (t.2 : (t : ℝ) < 0).ne, twoPointKernel_apply,
    Kernel.id_apply]
  by_cases hx : (x : ℝ) = 0
  · have he : x = TwoPointSlice.zero _ := (coe_eq_zero_iff_eq_zero x).mp hx
    subst he
    simp [twoPointStayWeight, hx]
  · have he : x = TwoPointSlice.top _ := eq_top_of_coe_ne_zero hx
    subst he
    simp [twoPointStayWeight, hx]

/-- The kernels reproduce. -/
theorem twoPointSolitonKernel_comp {c : ℝ} (hc : c ≠ 0) (r s t : Iio (0 : ℝ)) (hrs : r ≤ s)
    (hst : s ≤ t) :
    twoPointSolitonKernel c r s hrs ∘ₖ twoPointSolitonKernel c s t hst =
      twoPointSolitonKernel c r t (hrs.trans hst) := by
  have hrs' : (r : ℝ) ≤ s := hrs
  have hst' : (s : ℝ) ≤ t := hst
  obtain ⟨h₁0, h₁1⟩ := twoPointSolitonStay_mem hrs' s.2
  obtain ⟨h₂0, h₂1⟩ := twoPointSolitonStay_mem hst' t.2
  rw [twoPointSolitonKernel, twoPointSolitonKernel, twoPointKernel_stay_comp
    (twoPointSolitonScale_ne_zero hc s.2) h₁0 h₁1 h₂0 h₂1,
    twoPointSolitonStay_comp r.2 s.2 t.2]
  rfl

/-- **The restricted Gaussian law of the two-point soliton** (journal Lemma 3.3), for
`c² ≥ 24`. -/
theorem restrictedGaussianLaw_twoPointSolitonKernel {c : ℝ} (hc : 24 ≤ c ^ 2) :
    RestrictedGaussianLaw (twoPointSolitonKernel c) := by
  intro s t hst T hT f hf
  have hc0 := ne_zero_of_le_sq hc
  have hs : (s : ℝ) < 0 := s.2
  have ht : (t : ℝ) < 0 := t.2
  have hst' : (s : ℝ) < t := hst
  obtain ⟨hp0, hp1⟩ := twoPointSolitonStay_mem hst'.le ht
  set p := twoPointSolitonStay s t with hp
  set a := f (TwoPointSlice.zero _) with ha
  set b := f (TwoPointSlice.top _) with hb
  have hint (x : TwoPointSlice (twoPointSolitonScale c t)) :
      ∫ y, gaussianProfile (f y) ∂twoPointSolitonKernel c s t hst.le x =
        twoPointStayWeight p x * gaussianProfile a +
          (1 - twoPointStayWeight p x) * gaussianProfile b :=
    integral_twoPointKernel (twoPointStayWeight_mem hp0 hp1) x _
  have hw1 : twoPointStayWeight p (TwoPointSlice.top (twoPointSolitonScale c t)) = 1 - p :=
    twoPointStayWeight_top p (twoPointSolitonScale_ne_zero hc0 ht)
  have hg0 : gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂twoPointSolitonKernel c s t hst.le
      (TwoPointSlice.zero _)) = twoPointMixture p a b := by
    rw [hint, twoPointStayWeight_zero, twoPointMixture]
  have hg1 : gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂twoPointSolitonKernel c s t hst.le
      (TwoPointSlice.top _)) = twoPointMixture p b a := by
    rw [hint, hw1, twoPointMixture]
    congr 1
    ring
  have hdist (u : ℝ) (hu : u < 0) : dist (TwoPointSlice.zero (twoPointSolitonScale c u))
      (TwoPointSlice.top (twoPointSolitonScale c u)) = |c| * Real.sqrt (-u) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |0 - twoPointSolitonScale c u| = _
    rw [zero_sub, abs_neg, twoPointSolitonScale, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hσ : |a - b| ≤ (Real.sqrt T)⁻¹ * (|c| * Real.sqrt (-(s : ℝ))) := by
    have h := hf.dist_le_mul (TwoPointSlice.zero _) (TwoPointSlice.top _)
    rw [hdist s hs, Real.dist_eq, NNReal.coe_inv, Real.coe_sqrt] at h
    exact h
  have hgap := abs_twoPointMixture_sub_le_soliton hc hst'.le ht (NNReal.coe_pos.mpr hT) hσ
  have hK : ((NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ : ℝ≥0) =
      ((Real.sqrt ((t : ℝ) - s + T))⁻¹ : ℝ) := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
  refine ⟨fun x => gaussianQuantileReal
    (∫ y, gaussianProfile (f y) ∂twoPointSolitonKernel c s t hst.le x), ?_, fun x => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hK]
    rcases x.eq_zero_or_eq_top with rfl | rfl <;> rcases y.eq_zero_or_eq_top with rfl | rfl
    · simp
    · rw [hg0, hg1, Real.dist_eq, hdist t ht]
      exact hgap
    · rw [hg0, hg1, Real.dist_eq, dist_comm, hdist t ht, abs_sub_comm]
      exact hgap
    · simp
  · rw [gaussianProfile_gaussianQuantileReal]
    rw [hint]
    exact twoPointMixture_arg_mem (twoPointStayWeight_mem hp0 hp1 x).1
      (twoPointStayWeight_mem hp0 hp1 x).2 a b

/-! ### The flow, its potential and the soliton model -/

/-- **The two-point shrinking soliton** `𝒯` over `(-∞, 0)`, for `c² ≥ 24`: slices `{0, c√|t|}`
and backward kernels keeping a point with probability `(1 + √(t/s))/2`. -/
def twoPointSoliton (c : ℝ) (hc : 24 ≤ c ^ 2) : MetricFlow.{0} (Iio (0 : ℝ)) :=
  MetricFlow.ofRestrictedGaussianLaw (fun t => TwoPointSlice (twoPointSolitonScale c t))
    (twoPointSolitonKernel c) (markov := isMarkovKernel_twoPointSolitonKernel c)
    (twoPointSolitonKernel_refl c) (twoPointSolitonKernel_comp (ne_zero_of_le_sq hc))
    (restrictedGaussianLaw_twoPointSolitonKernel hc)

section Flow

variable {c : ℝ} {hc : 24 ≤ c ^ 2}

/-- The slices of the two-point soliton are the two-point sets `{0, c√|t|}`. This is an equality
of types, so it is not a `simp` lemma. -/
theorem twoPointSoliton_slice (t : Iio (0 : ℝ)) :
    (twoPointSoliton c hc).Slice t = TwoPointSlice (twoPointSolitonScale c t) := rfl

/-- The kernels of the two-point soliton. -/
theorem twoPointSoliton_kernel (s t : Iio (0 : ℝ)) (hst : s ≤ t) :
    (twoPointSoliton c hc).kernel s t hst = twoPointSolitonKernel c s t hst := rfl

/-- The point `0` of the slice `{0, c√|t|}` of the two-point soliton. -/
def twoPointSolitonZero (c : ℝ) (hc : 24 ≤ c ^ 2) (t : Iio (0 : ℝ)) :
    (twoPointSoliton c hc).Slice t :=
  TwoPointSlice.zero (twoPointSolitonScale c t)

/-- The point `c√|t|` of the slice `{0, c√|t|}` of the two-point soliton. -/
def twoPointSolitonTop (c : ℝ) (hc : 24 ≤ c ^ 2) (t : Iio (0 : ℝ)) :
    (twoPointSoliton c hc).Slice t :=
  TwoPointSlice.top (twoPointSolitonScale c t)

/-- Every point of a slice is one of the two points. -/
theorem twoPointSoliton_eq_zero_or_eq_top {t : Iio (0 : ℝ)} (x : (twoPointSoliton c hc).Slice t) :
    x = twoPointSolitonZero c hc t ∨ x = twoPointSolitonTop c hc t :=
  TwoPointSlice.eq_zero_or_eq_top (c := twoPointSolitonScale c t) x

/-- The two points of the slice at time `t` are `|c|√|t|` apart. -/
theorem dist_twoPointSolitonZero_top (t : Iio (0 : ℝ)) :
    dist (twoPointSolitonZero c hc t) (twoPointSolitonTop c hc t) = |c| * Real.sqrt (-(t : ℝ)) := by
  change dist (TwoPointSlice.zero (twoPointSolitonScale c t))
    (TwoPointSlice.top (twoPointSolitonScale c t)) = _
  rw [Subtype.dist_eq, Real.dist_eq]
  change |0 - twoPointSolitonScale c t| = _
  rw [zero_sub, abs_neg, twoPointSolitonScale, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The two points of each slice are distinct. -/
theorem twoPointSolitonZero_ne_top (t : Iio (0 : ℝ)) :
    twoPointSolitonZero c hc t ≠ twoPointSolitonTop c hc t := by
  intro h
  have hd := dist_twoPointSolitonZero_top (hc := hc) t
  rw [h, dist_self] at hd
  have : 0 < |c| * Real.sqrt (-(t : ℝ)) :=
    mul_pos (abs_pos.mpr (ne_zero_of_le_sq hc)) (Real.sqrt_pos.mpr (neg_pos.mpr t.2))
  linarith

/-- The backward row from the point `0`: `p δ₀ + (1 - p) δ_{c√|s|}`, `p = (1 + √(t/s))/2`. -/
theorem integral_twoPointSoliton_zero (s t : Iio (0 : ℝ)) (hst : s ≤ t)
    (φ : (twoPointSoliton c hc).Slice s → ℝ) :
    ∫ y, φ y ∂(twoPointSoliton c hc).kernel s t hst (twoPointSolitonZero c hc t) =
      twoPointSolitonStay s t * φ (twoPointSolitonZero c hc s) +
        (1 - twoPointSolitonStay s t) * φ (twoPointSolitonTop c hc s) := by
  obtain ⟨hp0, hp1⟩ := twoPointSolitonStay_mem (Subtype.coe_le_coe.mpr hst) t.2
  have h := integral_twoPointKernel (c := twoPointSolitonScale c s)
    (twoPointStayWeight_mem hp0 hp1) (TwoPointSlice.zero (twoPointSolitonScale c t)) φ
  rw [twoPointStayWeight_zero] at h
  exact h

/-- The backward row from the point `c√|t|`: `(1 - p) δ₀ + p δ_{c√|s|}`,
`p = (1 + √(t/s))/2`. -/
theorem integral_twoPointSoliton_top (s t : Iio (0 : ℝ)) (hst : s ≤ t)
    (φ : (twoPointSoliton c hc).Slice s → ℝ) :
    ∫ y, φ y ∂(twoPointSoliton c hc).kernel s t hst (twoPointSolitonTop c hc t) =
      (1 - twoPointSolitonStay s t) * φ (twoPointSolitonZero c hc s) +
        twoPointSolitonStay s t * φ (twoPointSolitonTop c hc s) := by
  obtain ⟨hp0, hp1⟩ := twoPointSolitonStay_mem (Subtype.coe_le_coe.mpr hst) t.2
  have h := integral_twoPointKernel (c := twoPointSolitonScale c s)
    (twoPointStayWeight_mem hp0 hp1) (TwoPointSlice.top (twoPointSolitonScale c t)) φ
  rw [twoPointStayWeight_top _ (twoPointSolitonScale_ne_zero (ne_zero_of_le_sq hc) t.2),
    sub_sub_cancel] at h
  exact h

end Flow

/-- **The uniform conjugate heat flow** `μ_t = ½ δ₀ + ½ δ_{c√|t|}` of the two-point soliton. -/
def twoPointSolitonPotential (c : ℝ) (hc : 24 ≤ c ^ 2) :
    (twoPointSoliton c hc).ConjugateHeatFlow where
  probability t := ⟨twoPointUniform (twoPointSolitonScale c t),
    isProbabilityMeasure_twoPointUniform _⟩
  reproduction s t hst := by
    obtain ⟨hp0, hp1⟩ := twoPointSolitonStay_mem (Subtype.coe_le_coe.mpr hst) t.2
    exact (bind_twoPointUniform (twoPointSolitonScale_ne_zero (ne_zero_of_le_sq hc) t.2) hp0
      hp1).symm

/-- The measures of the potential flow are uniform. -/
theorem twoPointSolitonPotential_probability (c : ℝ) (hc : 24 ≤ c ^ 2) (t : Iio (0 : ℝ)) :
    ((twoPointSolitonPotential c hc).probability t : Measure ((twoPointSoliton c hc).Slice t)) =
      twoPointUniform (twoPointSolitonScale c t) := rfl

/-- `√|t|` as a real number. -/
private theorem coe_solitonScale {t : ℝ} (ht : t ≤ 0) : (solitonScale t : ℝ) = Real.sqrt (-t) := by
  rw [solitonScale, Real.coe_sqrt, Real.coe_toNNReal _ (by linarith)]

/-- The slice isometry `x ↦ x/√|t|` from `{0, c√|t|}` onto the model `({0, c}, √|t| d)`. -/
def twoPointSolitonSliceIso (c : ℝ) (t : Iio (0 : ℝ)) :
    TwoPointSlice (twoPointSolitonScale c t) ≃ᵢ ScaledMetric (solitonScale t) (TwoPointSlice c)
    where
  toFun x := ScaledMetric.mk ⟨(x : ℝ) / Real.sqrt (-(t : ℝ)), by
    have hr : Real.sqrt (-(t : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr t.2)).ne'
    rcases x.2 with h | h
    · left
      rw [h, zero_div]
    · right
      change (x : ℝ) / Real.sqrt (-(t : ℝ)) = c
      rw [h, twoPointSolitonScale, mul_div_assoc, div_self hr, mul_one]⟩
  invFun y := ⟨(y.val : ℝ) * Real.sqrt (-(t : ℝ)), by
    rcases y.val.2 with h | h
    · left
      rw [h, zero_mul]
    · right
      change (y.val : ℝ) * Real.sqrt (-(t : ℝ)) = twoPointSolitonScale c t
      rw [h, twoPointSolitonScale]⟩
  left_inv x := by
    have hr : Real.sqrt (-(t : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr t.2)).ne'
    apply Subtype.ext
    change (x : ℝ) / Real.sqrt (-(t : ℝ)) * Real.sqrt (-(t : ℝ)) = x
    rw [div_mul_cancel₀ _ hr]
  right_inv y := by
    have hr : Real.sqrt (-(t : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr t.2)).ne'
    apply ScaledMetric.ext
    apply Subtype.ext
    change (y.val : ℝ) * Real.sqrt (-(t : ℝ)) / Real.sqrt (-(t : ℝ)) = y.val
    rw [mul_div_assoc, div_self hr, mul_one]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have hr : 0 < Real.sqrt (-(t : ℝ)) := Real.sqrt_pos.mpr (neg_pos.mpr t.2)
    rw [ScaledMetric.dist_def, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      coe_solitonScale (le_of_lt t.2)]
    change Real.sqrt (-(t : ℝ)) *
      |(x : ℝ) / Real.sqrt (-(t : ℝ)) - (y : ℝ) / Real.sqrt (-(t : ℝ))| = |(x : ℝ) - y|
    rw [← sub_div, abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne']

/-- The slice isometry divides coordinates by `√|t|`. -/
theorem coe_twoPointSolitonSliceIso (c : ℝ) (t : Iio (0 : ℝ))
    (x : TwoPointSlice (twoPointSolitonScale c t)) :
    (((twoPointSolitonSliceIso c t x).val : TwoPointSlice c) : ℝ) =
      (x : ℝ) / Real.sqrt (-(t : ℝ)) := rfl

/-- The slice isometry sends `0` to `0`. -/
theorem twoPointSolitonSliceIso_zero (c : ℝ) (t : Iio (0 : ℝ)) :
    (twoPointSolitonSliceIso c t (TwoPointSlice.zero _)).val = TwoPointSlice.zero c :=
  Subtype.ext (zero_div _)

/-- The slice isometry sends `c√|t|` to `c`. -/
theorem twoPointSolitonSliceIso_top (c : ℝ) (t : Iio (0 : ℝ)) :
    (twoPointSolitonSliceIso c t (TwoPointSlice.top _)).val = TwoPointSlice.top c := by
  have hr : Real.sqrt (-(t : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr t.2)).ne'
  apply Subtype.ext
  change twoPointSolitonScale c t / Real.sqrt (-(t : ℝ)) = c
  rw [twoPointSolitonScale, mul_div_assoc, div_self hr, mul_one]

/-- Pushforward of a two-point row along a slice isometry. -/
private theorem map_twoPointKernel_sliceIso (c : ℝ) (t : Iio (0 : ℝ)) {c' : ℝ}
    (w : TwoPointSlice c' → ℝ) (x : TwoPointSlice c') :
    (twoPointKernel (c := twoPointSolitonScale c t) w x).map
        (fun y => (twoPointSolitonSliceIso c t y).val) =
      twoPointKernel (c := c) w x := by
  rw [map_twoPointKernel, twoPointSolitonSliceIso_zero, twoPointSolitonSliceIso_top,
    twoPointKernel_apply]

/-- The kernel equation of the two-point soliton: the rescaled backward row is the model row
at the parameter `log(s/t)`. -/
private theorem map_twoPointSolitonKernel_sliceIso (c : ℝ) (s t : Iio (0 : ℝ)) (hst : s ≤ t)
    (x : TwoPointSlice (twoPointSolitonScale c t)) :
    (twoPointSolitonKernel c s t hst x).map (fun y => (twoPointSolitonSliceIso c s y).val) =
      twoPointKernel (c := c) (twoPointStayWeight (twoPointModelStay (Real.log (s / t))))
        (twoPointSolitonSliceIso c t x).val := by
  have hs : (s : ℝ) < 0 := s.2
  have ht : (t : ℝ) < 0 := t.2
  have hr : Real.sqrt (-(t : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr ht)).ne'
  have hw : twoPointStayWeight (twoPointSolitonStay s t) x =
      twoPointStayWeight (twoPointModelStay (Real.log (s / t)))
        (twoPointSolitonSliceIso c t x).val := by
    rw [twoPointSolitonStay_eq_twoPointModelStay hs ht]
    apply twoPointStayWeight_congr
    rw [coe_twoPointSolitonSliceIso, div_eq_zero_iff, or_iff_left hr]
  rw [twoPointSolitonKernel, map_twoPointKernel_sliceIso, twoPointKernel_apply,
    twoPointKernel_apply, hw]

/-- The model measure `ν'_{y;σ}` at parameter `σ ≥ 0`: keep `y ∈ {0, c}` with probability
`(1 + e^{-σ/2})/2`. -/
def twoPointModelMeasure (c σ : ℝ) (hσ : 0 ≤ σ) (y : TwoPointSlice c) :
    ProbabilityMeasure (TwoPointSlice c) :=
  ⟨twoPointKernel (c := c) (twoPointStayWeight (twoPointModelStay σ)) y,
    (isMarkovKernel_twoPointKernel (twoPointStayWeight_mem (twoPointModelStay_mem hσ).1
      (twoPointModelStay_mem hσ).2)).isProbabilityMeasure y⟩

/-- **The soliton model of the two-point soliton** (journal Definition 3.42): model `{0, c}`,
slice isometries `x ↦ x/√|t|`, uniform potential, and model measures keeping a point with
probability `(1 + e^{-σ/2})/2`. -/
def twoPointSolitonModel (c : ℝ) (hc : 24 ≤ c ^ 2) :
    SolitonModel isSolitonTimes_Iio (twoPointSoliton c hc) (twoPointSolitonPotential c hc)
      (TwoPointSlice c) where
  slice t := twoPointSolitonSliceIso c t
  potential := ⟨twoPointUniform c, isProbabilityMeasure_twoPointUniform c⟩
  map_probability t := by
    change (twoPointUniform (twoPointSolitonScale c t)).map
      (fun y => (twoPointSolitonSliceIso c t y).val) = twoPointUniform c
    rw [twoPointUniform_eq_twoPointKernel _ (TwoPointSlice.zero (twoPointSolitonScale c t)),
      map_twoPointKernel_sliceIso, ← twoPointUniform_eq_twoPointKernel]
  measure σ hσ y := twoPointModelMeasure c σ hσ y
  map_kernel s t hst x := map_twoPointSolitonKernel_sliceIso c s t hst x

/-- **The two-point soliton is a metric soliton** (journal Definition 3.42) with its uniform
conjugate heat flow, for every `c` with `c² ≥ 24`. -/
theorem isMetricSoliton_twoPointSoliton (c : ℝ) (hc : 24 ≤ c ^ 2) :
    (twoPointSoliton c hc).IsMetricSoliton (twoPointSolitonPotential c hc) :=
  ⟨isSolitonTimes_Iio, TwoPointSlice c, inferInstance, inferInstance, inferInstance,
    ⟨twoPointSolitonModel c hc⟩⟩

/-! ### The values used by the product refutation -/

/-- At `s = -4`, `t = -1` the stay probability is `3/4`. -/
theorem twoPointSolitonStay_neg_four_neg_one : twoPointSolitonStay (-4) (-1) = 3 / 4 := by
  have h : Real.sqrt ((-1) / (-4)) = 1 / 2 := by
    rw [show ((-1 : ℝ) / (-4)) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [twoPointSolitonStay, h]
  norm_num

/-- For `c = 20` the slice at `t = -1` is `{0, 20}`. -/
theorem twoPointSolitonScale_twenty_neg_one : twoPointSolitonScale 20 (-1) = 20 := by
  simp [twoPointSolitonScale]

/-- For `c = 20` the slice at `s = -4` is `{0, 40}`. -/
theorem twoPointSolitonScale_twenty_neg_four : twoPointSolitonScale 20 (-4) = 40 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [twoPointSolitonScale, neg_neg, h]
  norm_num

/-- The constant `c = 20` of the product refutation satisfies `c² ≥ 24`. -/
theorem twentyFour_le_twenty_sq : (24 : ℝ) ≤ 20 ^ 2 := by norm_num

end Bamler.MetricFlow.ProductSolitonEuclidean
