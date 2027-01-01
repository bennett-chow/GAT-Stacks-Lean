/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Bamler.MetricFlow.ShrinkingPair
import RicciFlow.Bamler.MetricFlow.ProductKernel
import RicciFlow.Bamler.MetricFlow.Soliton
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The square of the shrinking pair fails Gaussian regularization

The product here is the Euclidean product of the slices with independent kernels,
as in Bamler, Compactness theory, journal Definition 3.38. The issue is the first
assertion of Proposition 3.39, not the reproduction or variance identities.
The factor with equal masses also satisfies journal Definition 3.42 in the
conventions of the Soliton module, relevant to Proposition 3.45.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Bamler.ShrinkingSquare

private theorem ratio {c z u : ℝ} (hu : 0 ≤ u)
    (h : 1 ≤ u * (1 + (z ^ 2 - c ^ 2) / 4)) :
    gaussianDensity z / gaussianDensity c ≤ u := by
  have eq : gaussianDensity z / gaussianDensity c =
      (Real.exp ((z ^ 2 - c ^ 2) / 4))⁻¹ := by
    rw [gaussianDensity, gaussianDensity,
      show (z ^ 2 - c ^ 2) / 4 = -(c ^ 2) / 4 - -(z ^ 2) / 4 by ring, Real.exp_sub]
    have hp : 0 < Real.sqrt (4 * Real.pi) := by positivity
    field_simp
  rw [eq, inv_eq_one_div, div_le_iff₀ (by positivity)]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hu
  linarith [Real.add_one_le_exp ((z ^ 2 - c ^ 2) / 4)]

private theorem integrate_ratio {x y : ℝ} (c a b : ℝ) (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, gaussianDensity z / gaussianDensity c ≤ a + b * z) :
    (gaussianProfile y - gaussianProfile x) / gaussianDensity c ≤
      a * (y - x) + b * (y ^ 2 - x ^ 2) / 2 := by
  let f (z : ℝ) := gaussianProfile z / gaussianDensity c - a * z - b * z ^ 2 / 2
  have hd (z : ℝ) :
      HasDerivAt f (gaussianDensity z / gaussianDensity c - a - b * z) z := by
    have hf := (((hasDerivAt_gaussianProfile_density z).div_const (gaussianDensity c)).sub
      ((hasDerivAt_id' z).const_mul a)).sub (((hasDerivAt_pow 2 z).const_mul b).div_const 2)
    convert hf using 1
    norm_num
    ring
  have hm : AntitoneOn f (Icc x y) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [(hd z).deriv]
      linarith [h z (interior_subset hz)])
  have hh := hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  dsimp [f] at hh
  rw [sub_div]
  linarith

/-- Bound the contribution from the lower corner to the left derivative. -/
-- BEGIN READER lower_corner
theorem lower_corner :
    (gaussianProfile (6 / 5) - gaussianProfile 1) / gaussianDensity 1 ≤ 1 / 5 - 1 / 150 := by
  apply le_trans (integrate_ratio 1 (4 / 3) (-(1 / 3)) (by norm_num) ?_)
  · norm_num
  intro z hz
  obtain ⟨ha, hb⟩ := hz
  apply ratio (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ -z ^ 2 + 3 * z by nlinarith)]
-- END READER lower_corner

/-- Bound the contribution from the upper corner to the left derivative. -/
-- BEGIN READER upper_corner
theorem upper_corner :
    (gaussianProfile (13 / 10) - gaussianProfile (6 / 5)) /
      gaussianDensity (13 / 10) ≤ 1 / 10 + 1 / 200 := by
  apply le_trans (integrate_ratio (13 / 10) (23 / 10) (-1) (by norm_num) ?_)
  · norm_num
  intro z hz
  obtain ⟨ha, hb⟩ := hz
  apply ratio (by linarith)
  have h := mul_nonneg (show 0 ≤ 23 / 10 - z by linarith)
    (sq_nonneg (z - 13 / 10))
  nlinarith
-- END READER upper_corner

/-- Corner probability in the square. The middle level occurs twice. -/
def corner (y x w : ℝ) :=
  ((1 + w) / 2) ^ 2 * gaussianProfile y +
    (1 - w ^ 2) / 2 * gaussianProfile (6 / 5) +
    ((1 - w) / 2) ^ 2 * gaussianProfile x

/-- Normal-coordinate difference of the two corner probabilities. -/
def diagonalGap (w : ℝ) :=
  gaussianQuantileReal (corner (13 / 10) 1 w) -
    gaussianQuantileReal (corner 1 (13 / 10) w)

/-- Rate at which the gap is changing when the kernel is the identity. -/
def cornerRate :=
  (gaussianProfile (13 / 10) - gaussianProfile (6 / 5)) / gaussianDensity (13 / 10) +
  (gaussianProfile (6 / 5) - gaussianProfile 1) / gaussianDensity 1

private theorem corner_one (y x : ℝ) : corner y x 1 = gaussianProfile y := by
  unfold corner
  ring

private theorem corner_deriv (y x : ℝ) :
    HasDerivAt (fun w => gaussianQuantileReal (corner y x w))
      ((gaussianProfile y - gaussianProfile (6 / 5)) / gaussianDensity y) 1 := by
  have hv := hasDerivAt_id' (1 : ℝ)
  have ha := ((((hv.const_add 1).div_const 2).pow 2).mul_const (gaussianProfile y))
  have hb := ((((hv.pow 2).const_sub 1).div_const 2).mul_const (gaussianProfile (6 / 5)))
  have hc := ((((hv.const_sub 1).div_const 2).pow 2).mul_const (gaussianProfile x))
  have hd : HasDerivAt (corner y x) (gaussianProfile y - gaussianProfile (6 / 5)) 1 := by
    convert (ha.add hb).add hc using 1
    · rfl
    norm_num
    ring
  have h₁ : corner y x 1 ∈ Ioo (0 : ℝ) 1 := by
    rw [corner_one]
    exact gaussianProfile_mem_Ioo y
  convert (hasDerivAt_gaussianQuantileReal h₁).comp 1 hd using 1
  · rfl
  rw [corner_one, gaussianQuantileReal_gaussianProfile]
  ring

-- BEGIN READER gap_at_identity
theorem gap_at_identity :
    diagonalGap 1 = 3 / 10 ∧ HasDerivAt diagonalGap cornerRate 1 ∧
      cornerRate ≤ 179 / 600 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold diagonalGap
    rw [corner_one, corner_one, gaussianQuantileReal_gaussianProfile,
      gaussianQuantileReal_gaussianProfile]
    norm_num
  · convert (corner_deriv (13 / 10) 1).sub (corner_deriv 1 (13 / 10)) using 1
    · rfl
    unfold cornerRate
    ring
  · unfold cornerRate
    linarith [lower_corner, upper_corner]
-- END READER gap_at_identity

/-- The gap is too large even before one asks for any positive time gain. -/
-- BEGIN READER diagonal_violation
theorem diagonal_violation :
    ∀ᶠ w in 𝓝[<] (1 : ℝ), w ∈ Ioo (0 : ℝ) 1 ∧ w * (3 / 10) < diagonalGap w := by
  obtain ⟨he, hd, hu⟩ := gap_at_identity
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [ht.eventually (gt_mem_nhds (show cornerRate < 3 / 10 by linarith)),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with w h h₁ h₀
  change slope diagonalGap 1 w < _ at h
  change w < 1 at h₁
  rw [slope_def_field, he, div_lt_iff_of_neg (by linarith)] at h
  exact ⟨⟨h₀, h₁⟩, by linarith⟩
-- END READER diagonal_violation

open ShrinkingPair TwoPointFlow

abbrev Square (s : Iio (0 : ℝ)) := WithLp 2 (Space s × Space s)

/-- Initial time of the square test. -/
def initial : Iio (0 : ℝ) := ⟨-1, by norm_num⟩

/-- The regularization parameter for which the initial diagonal is saturated. -/
def parameter : ℝ≥0 := 1600 / 3

private theorem parameter_pos : 0 < parameter := by unfold parameter; positivity

private theorem diag_sq {s : Iio (0 : ℝ)} (x y : Square s) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have he := congrArg ENNReal.toReal (MeasureTheory.WithLp.edist_sq_prod x y)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ← dist_edist, ← dist_edist, ← dist_edist] at he
  exact he

/-- A corner with both signs equal. -/
def vertex (s : Iio (0 : ℝ)) (i : Space s) : Square s := WithLp.toLp 2 (i, i)

/-- Initial normal coordinates. The two off-diagonal vertices are at the same level. -/
def test (x : Square initial) : ℝ :=
  if x.fst = x.snd then
    if x.fst = plus (diameter initial) then 13 / 10 else 1
  else 6 / 5

private theorem labels {s : Iio (0 : ℝ)} (i : Space s) :
    i = plus (diameter s) ∨ i = minus (diameter s) := eq_or_eq_swap (plus (diameter s)) i

private theorem diagonal_length (s : Iio (0 : ℝ)) :
    dist (vertex s (plus (diameter s))) (vertex s (minus (diameter s))) ^ 2 =
      -48 * (s : ℝ) := by
  rw [diag_sq]
  change dist (plus (diameter s)) (minus (diameter s)) ^ 2 +
    dist (plus (diameter s)) (minus (diameter s)) ^ 2 = _
  rw [dist_plus_minus (diameter_pos s), diameter_sq]
  ring

private theorem test_squared (x y : Square initial) :
    (test x - test y) ^ 2 * (parameter : ℝ) ≤ dist x y ^ 2 := by
  rw [diag_sq]
  have hp := diameter_pos initial
  have hd : diameter initial ^ 2 = 24 := by rw [diameter_sq]; norm_num [initial]
  have hne := plus_ne_minus hp.ne'
  have hrev := dist_comm (minus (diameter initial)) (plus (diameter initial))
  unfold test
  rcases labels x.fst with hx | hx <;> rcases labels x.snd with hx' | hx' <;>
    rcases labels y.fst with hy | hy <;> rcases labels y.snd with hy' | hy' <;>
    rw [hx, hx', hy, hy'] <;>
    norm_num [hne, Ne.symm hne, hrev, dist_plus_minus hp, hd, parameter]

-- BEGIN READER test_lipschitz
theorem test_lipschitz : LipschitzWith (NNReal.sqrt parameter)⁻¹ test := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_inv, Real.coe_sqrt, ← div_eq_inv_mul]
  have hp : 0 < (parameter : ℝ) := parameter_pos
  rw [le_div_iff₀ (by positivity)]
  have h := test_squared x y
  have hh : (|test x - test y| * Real.sqrt parameter) ^ 2 ≤ dist x y ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hp.le]
    exact h
  nlinarith [dist_nonneg (x := x) (y := y)]
-- END READER test_lipschitz

private theorem product_integral {t : Iio (0 : ℝ)} (h : initial ≤ t) (i : Space t) :
    (∫ y, gaussianProfile (test y) ∂flow.productKernel flow initial t h (vertex t i)) =
    let a := posWeight initial t i
    a ^ 2 * gaussianProfile (13 / 10) +
      2 * a * (1 - a) * gaussianProfile (6 / 5) + (1 - a) ^ 2 * gaussianProfile 1 := by
  have he := MetricFlow.productKernel_apply flow flow h (vertex t i)
  erw [he, integral_map_equiv]
  change (∫ z : Space initial × Space initial, gaussianProfile (test (WithLp.toLp 2 z))
    ∂(transition initial t h i).prod (transition initial t h i)) = _
  rw [integral_prod _ Integrable.of_finite]
  simp only [transition_integral]
  have hn := plus_ne_minus (diameter_pos initial).ne'
  simp [test, hn, Ne.symm hn]
  ring

private theorem times {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    ∃ t : Iio (0 : ℝ), initial < t ∧ (t : ℝ) = -w ^ 2 := by
  exact ⟨⟨-w ^ 2, neg_neg_of_pos (pow_pos hw.1 2)⟩, by
    change (-1 : ℝ) < -w ^ 2
    nlinarith [hw.1, hw.2], rfl⟩

/-- The independent product sends the indicated test to the two corner probabilities. -/
-- BEGIN READER corner_probabilities
theorem corner_probabilities {t : Iio (0 : ℝ)} (h : initial ≤ t)
    {w : ℝ} (hw : 0 < w) (ht : (t : ℝ) = -w ^ 2) :
    (∫ y, gaussianProfile (test y) ∂flow.productKernel flow initial t h
      (vertex t (plus (diameter t)))) = corner (13 / 10) 1 w ∧
    (∫ y, gaussianProfile (test y) ∂flow.productKernel flow initial t h
      (vertex t (minus (diameter t)))) = corner 1 (13 / 10) w := by
  have he : diameter t = w * diameter initial := by
    have hs : diameter t ^ 2 = (w * diameter initial) ^ 2 := by
      rw [mul_pow, diameter_sq, diameter_sq, ht]
      norm_num [initial]
      ring
    exact (sq_eq_sq₀ (diameter_pos t).le (mul_pos hw (diameter_pos initial)).le).mp hs
  have hp : posWeight initial t (plus (diameter t)) = (1 + w) / 2 := by
    have hpos := diameter_pos initial
    dsimp [posWeight, plus]
    rw [he]
    field_simp
  have hm : posWeight initial t (minus (diameter t)) = (1 - w) / 2 := by
    have hpos := diameter_pos initial
    dsimp [posWeight, minus]
    rw [he]
    field_simp
    ring
  constructor
  · refine (product_integral h _).trans ?_
    rw [hp]
    unfold corner
    ring
  · refine (product_integral h _).trans ?_
    rw [hm]
    unfold corner
    ring
-- END READER corner_probabilities

private theorem corner_bound {t : Iio (0 : ℝ)} {w : ℝ} (hw : 0 < w)
    (ht : (t : ℝ) = -w ^ 2) (g : Square t → ℝ)
    (hg : LipschitzWith
      (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (initial : ℝ)) + parameter))⁻¹ g) :
    g (vertex t (plus (diameter t))) - g (vertex t (minus (diameter t))) ≤ w * (3 / 10) := by
  have h := hg.dist_le_mul (vertex t (plus (diameter t))) (vertex t (minus (diameter t)))
  rw [Real.dist_eq, NNReal.coe_inv, Real.coe_sqrt, ← div_eq_inv_mul] at h
  refine (le_abs_self _).trans (h.trans ?_)
  have hp : 0 < (parameter : ℝ) := parameter_pos
  rw [NNReal.coe_add, div_le_iff₀ (by positivity)]
  have hn : 0 ≤ (Real.toNNReal ((t : ℝ) - (initial : ℝ)) : ℝ) := by positivity
  have ha : 0 ≤ w * (3 / 10) *
      Real.sqrt (Real.toNNReal ((t : ℝ) - (initial : ℝ)) + (parameter : ℝ)) := by positivity
  apply (sq_le_sq₀ dist_nonneg ha).mp
  rw [diagonal_length, ht, mul_pow, Real.sq_sqrt (by positivity)]
  have he : (parameter : ℝ) = 1600 / 3 := by norm_num [parameter]
  rw [he]
  rw [ht] at hn
  linarith [mul_nonneg (sq_nonneg w) hn]

/-- The Cartesian square of the shrinking pair does not satisfy the Gaussian axiom. -/
-- BEGIN READER square_fails
theorem square_fails :
    ¬ GaussianRegularizationLaw (Slice := MetricFlow.ProductSlice flow flow)
      (flow.productKernel flow) := by
  intro h
  obtain ⟨w, hw, hbad⟩ := diagonal_violation.exists
  obtain ⟨t, ht, htw⟩ := times hw
  obtain ⟨g, hg, he⟩ := h.restricted initial t ht parameter parameter_pos test test_lipschitz
  have hbound := corner_bound hw.1 htw g hg
  obtain ⟨hp, hm⟩ := corner_probabilities ht.le hw.1 htw
  have hl := (he (vertex t (plus (diameter t)))).symm.trans hp
  have hr := (he (vertex t (minus (diameter t)))).symm.trans hm
  unfold diagonalGap at hbad
  rw [← hl, ← hr, gaussianQuantileReal_gaussianProfile,
    gaussianQuantileReal_gaussianProfile] at hbad
  exact hbad.not_ge hbound
-- END READER square_fails

/-- Equal mass on both labels. -/
def uniform (t : Iio (0 : ℝ)) : ProbabilityMeasure (Space t) :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac (plus (diameter t)) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (minus (diameter t)), by
      refine ⟨?_⟩
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        measure_univ, measure_univ, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩

private theorem split_transition (s t : Iio (0 : ℝ)) (h : s ≤ t) :
    transition s t h (plus (diameter t)) + transition s t h (minus (diameter t)) =
      Measure.dirac (plus (diameter s)) + Measure.dirac (minus (diameter s)) := by
  let a := posWeight s t (plus (diameter t))
  have ha : 0 ≤ a := by
    have hp := diameter_pos s
    have ht := diameter_pos t
    dsimp [a, posWeight, plus]
    positivity
  have hb : 0 ≤ 1 - a := by
    have h₁ := (div_le_one (diameter_pos s)).mpr (diameter_antitone h)
    dsimp [a, posWeight, plus]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have he : posWeight s t (minus (diameter t)) = 1 - a := by
    dsimp [a, posWeight, plus, minus]
    ring
  have hu : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha hb]
    simp
  rw [transition_apply, transition_apply, he, sub_sub_cancel, add_add_add_comm]
  change ENNReal.ofReal a • _ + _ + (ENNReal.ofReal (1 - a) • _ + _) = _
  rw [← add_smul, ← add_smul, hu, add_comm (ENNReal.ofReal (1 - a)), hu, one_smul, one_smul]

-- BEGIN READER uniform_reproduction
theorem uniform_reproduction (s t : Iio (0 : ℝ)) (h : s ≤ t) :
    (uniform s : Measure (Space s)) = transition s t h ∘ₘ (uniform t : Measure (Space t)) := by
  have hd (x : Space t) : transition s t h ∘ₘ Measure.dirac x = transition s t h x :=
    Measure.dirac_bind (transition s t h).measurable x
  change _ + _ = transition s t h ∘ₘ (_ + _)
  rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul, hd, hd, ← smul_add, ← smul_add,
    split_transition]
-- END READER uniform_reproduction

/-- The potential flow of the shrinking pair. -/
def mark : flow.ConjugateHeatFlow where
  probability t := uniform t
  reproduction := uniform_reproduction

private def reindex (s t : Iio (0 : ℝ)) (x : Space s) : Space t :=
  if x = plus (diameter s) then plus (diameter t) else minus (diameter t)

private theorem reindex_plus (s t : Iio (0 : ℝ)) :
    reindex s t (plus (diameter s)) = plus (diameter t) := ite_eq_left rfl

private theorem reindex_minus (s t : Iio (0 : ℝ)) :
    reindex s t (minus (diameter s)) = minus (diameter t) :=
  ite_eq_right (plus_ne_minus (diameter_pos s).ne').symm

private theorem reindex_refl (s t : Iio (0 : ℝ)) (x : Space s) :
    reindex t s (reindex s t x) = x := by
  rcases eq_or_eq_swap (plus (diameter s)) x with rfl | rfl
  · rw [reindex_plus, reindex_plus]
  · rw [swap_plus, reindex_minus, reindex_minus]

private theorem scale (s : Iio (0 : ℝ)) :
    diameter s = (MetricFlow.solitonScale s : ℝ) * diameter initial := by
  have h := MetricFlow.solitonScale_pos s.2
  apply (sq_eq_sq₀ (diameter_pos s).le (mul_nonneg (by positivity) (diameter_pos initial).le)).mp
  rw [mul_pow, diameter_sq, diameter_sq, MetricFlow.solitonScale,
    Real.coe_sqrt, Real.sq_sqrt (by positivity),
    Real.coe_toNNReal _ (show 0 ≤ -(s : ℝ) by linarith [show (s : ℝ) < 0 from s.2])]
  dsimp [initial]
  ring

/-- Forgetting the current diameter identifies each slice with a rescaled fixed pair. -/
def sliceIso (s : Iio (0 : ℝ)) :
    Space s ≃ᵢ ScaledMetric (MetricFlow.solitonScale s) (Space initial) where
  toFun x := ScaledMetric.mk (reindex s initial x)
  invFun y := reindex initial s y.val
  left_inv := reindex_refl s initial
  right_inv y := ScaledMetric.ext (reindex_refl initial s y.val)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [ScaledMetric.dist_def, ScaledMetric.val_mk, ScaledMetric.val_mk]
    rcases eq_or_eq_swap (plus (diameter s)) x with rfl | rfl <;>
      rcases eq_or_eq_swap (plus (diameter s)) y with rfl | rfl <;>
      simp only [swap_plus, reindex_plus, reindex_minus, dist_self, mul_zero,
        dist_comm (minus (diameter s)) (plus (diameter s)),
        dist_comm (minus (diameter initial)) (plus (diameter initial)),
        dist_plus_minus (diameter_pos s), dist_plus_minus (diameter_pos initial)] <;>
      exact (scale s).symm

/-- The model row depends only on the logarithm of the ratio of the two times. -/
def modelRow (σ : ℝ) (hσ : 0 ≤ σ) (x : Space initial) : ProbabilityMeasure (Space initial) :=
  letI := isMarkovKernel_kernel (C := 12) (D := diameter initial) (by norm_num) hσ
  (TwoPointFlow.kernel 12 (diameter initial) σ x).toProbabilityMeasure

-- BEGIN READER logarithmic_weight
theorem logarithmic_weight (s t : Iio (0 : ℝ)) :
    weight 12 (diameter initial) (Real.log ((s : ℝ) / (t : ℝ))) =
      (1 + diameter t / diameter s) / 2 := by
  have hs : (s : ℝ) < 0 := s.2
  have ht : (t : ℝ) < 0 := t.2
  have hp : 0 < (s : ℝ) / (t : ℝ) := div_pos_of_neg_of_neg hs ht
  have hd : diameter initial ^ 2 = 24 := by rw [diameter_sq]; norm_num [initial]
  unfold weight
  rw [hd]
  congr 2
  apply (sq_eq_sq₀ (Real.exp_pos _).le
    (div_nonneg (diameter_pos t).le (diameter_pos s).le)).mp
  rw [sq, ← Real.exp_add, div_pow, diameter_sq, diameter_sq]
  rw [show -(12 * Real.log ((s : ℝ) / t)) / 24 + -(12 * Real.log ((s : ℝ) / t)) / 24 =
      -Real.log ((s : ℝ) / t) by ring, Real.exp_neg, Real.exp_log hp]
  field_simp
-- END READER logarithmic_weight

private theorem map_uniform (t : Iio (0 : ℝ)) :
    (uniform t : Measure (Space t)).map (fun y => (sliceIso t y).val) =
      (uniform initial : Measure (Space initial)) := by
  have hm : Measurable (reindex t initial) := measurable_of_countable _
  change Measure.map (reindex t initial) (_ + _) = _ + _
  rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac, Measure.map_dirac,
    reindex_plus, reindex_minus]

-- BEGIN READER map_transition
theorem map_transition (s t : Iio (0 : ℝ)) (h : s ≤ t) (x : Space t) :
    (transition s t h x).map (fun y => (sliceIso s y).val) =
      (modelRow (Real.log ((s : ℝ) / t)) (Real.log_div_nonneg_of_le_of_neg h t.2)
        (sliceIso t x).val : Measure (Space initial)) := by
  have hm : Measurable (reindex s initial) := measurable_of_countable _
  change Measure.map (reindex s initial) _ =
    TwoPointFlow.kernel _ _ _ (reindex t initial x)
  rw [transition_apply, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac, Measure.map_dirac,
    reindex_plus, reindex_minus, kernel_apply, logarithmic_weight s t]
  rcases eq_or_eq_swap (plus (diameter t)) x with rfl | rfl
  · rw [reindex_plus, swap_plus, show posWeight s t (plus (diameter t)) =
        (1 + diameter t / diameter s) / 2 by dsimp [posWeight, plus]; ring]
  · rw [swap_plus, reindex_minus, swap_minus, add_comm,
      show posWeight s t (minus (diameter t)) =
        1 - (1 + diameter t / diameter s) / 2 by dsimp [posWeight, minus]; ring,
      sub_sub_cancel]
-- END READER map_transition

/-- The shrinking pair with its equal masses is a metric soliton. -/
-- BEGIN READER soliton
theorem soliton : flow.IsMetricSoliton mark := by
  let hI : IsSolitonTimes (Iio (0 : ℝ)) := ⟨inferInstance, isLUB_Iio, by simp⟩
  refine ⟨hI, Space initial, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { slice := sliceIso
      potential := uniform initial
      map_probability := map_uniform
      measure := modelRow
      map_kernel := map_transition }
-- END READER soliton

/-- A concentrated metric soliton whose Cartesian square fails Gaussian regularization. -/
-- BEGIN READER soliton_square_counterexample
theorem soliton_square_counterexample :
    ∃ F : MetricFlow.{0} (Iio (0 : ℝ)), F.IsHConcentrated 12 ∧
      (∃ μ : F.ConjugateHeatFlow, F.IsMetricSoliton μ) ∧
      ¬ GaussianRegularizationLaw (Slice := F.ProductSlice F) (F.productKernel F) := by
  exact ⟨flow, concentrated, ⟨mark, soliton⟩, square_fails⟩
-- END READER soliton_square_counterexample

end Bamler.ShrinkingSquare
