/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Bamler.MetricFlow.TwoPointFlowAnalysis

/-!
# The two-point metric flow `X_{C,D}`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.50
(arXiv 2008.09298v2: the unlabelled example after `Ex_not_Hausdorff`).

Fix `C` with the constant condition (3.14) and `D > 0`. Every slice is the two-point set
`{-D/2, D/2} ⊆ ℝ` with the inherited distance, so the two points are at distance `D`. The
backward kernel from time `t` to time `s ≤ t` keeps a point with probability
`1/2 + 1/2 exp(-C(t - s)/D²)` and moves it to the other point with probability
`1/2 - 1/2 exp(-C(t - s)/D²)`.

`MetricFlow.twoPoint C D hC hD I` is this metric flow over an arbitrary time set `I`. The
reproduction formula is the source's product identity (`TwoPointFlow.kernel_comp`) and the full
Gaussian regularization law is proved from the two-point Gaussian step
`TwoPointFlow.abs_quantile_heat_sub_le` and journal Lemma 3.3 (`RestrictedGaussianLaw.full`).
Restricting the flow over `I` to `J ⊆ I` gives the flow over `J` (`MetricFlow.twoPoint_restrict`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.TwoPointFlow

/-! ## The slice -/

/-- The common slice `{-D/2, D/2} ⊆ ℝ` with the inherited metric and Borel structure. -/
abbrev Slice (D : ℝ) : Type := ↥({-(D / 2), D / 2} : Set ℝ)

variable {C D τ : ℝ}

theorem mem_slice_iff {D y : ℝ} : y ∈ ({-(D / 2), D / 2} : Set ℝ) ↔ y = -(D / 2) ∨ y = D / 2 :=
  Iff.rfl

/-- The point `D/2`. -/
def plus (D : ℝ) : Slice D := ⟨D / 2, Or.inr rfl⟩

/-- The point `-D/2`. -/
def minus (D : ℝ) : Slice D := ⟨-(D / 2), Or.inl rfl⟩

/-- The exchange of the two points, `y ↦ -y`. -/
def swap (x : Slice D) : Slice D :=
  ⟨-(x : ℝ), by
    rcases x.2 with h | h
    · right; change -(x : ℝ) = D / 2; rw [h, neg_neg]
    · left; change -(x : ℝ) = -(D / 2); rw [h]⟩

@[simp] theorem coe_swap (x : Slice D) : ((swap x : Slice D) : ℝ) = -(x : ℝ) := rfl

@[simp] theorem swap_swap (x : Slice D) : swap (swap x) = x := Subtype.ext (neg_neg _)

theorem swap_plus : swap (plus D) = minus D := rfl

theorem swap_minus : swap (minus D) = plus D := Subtype.ext (neg_neg _)

theorem abs_coe (x : Slice D) : |(x : ℝ)| = |D| / 2 := by
  rcases x.2 with h | h <;> rw [h] <;> simp [abs_div]

theorem coe_ne_zero (hD : D ≠ 0) (x : Slice D) : (x : ℝ) ≠ 0 := by
  intro h
  have := abs_coe x
  rw [h, abs_zero] at this
  have : |D| = 0 := by linarith
  exact hD (abs_eq_zero.mp this)

theorem swap_ne (hD : D ≠ 0) (x : Slice D) : swap x ≠ x := by
  intro h
  have h' : -(x : ℝ) = x := congrArg Subtype.val h
  exact coe_ne_zero hD x (by linarith)

theorem plus_ne_minus (hD : D ≠ 0) : plus D ≠ minus D := by
  intro h
  exact swap_ne hD (minus D) (by rw [swap_minus, h])

/-- Every point is the given point or the other one. -/
theorem eq_or_eq_swap (x y : Slice D) : y = x ∨ y = swap x := by
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
  · left; exact Subtype.ext (hy.trans hx.symm)
  · right; exact Subtype.ext (by rw [hy, coe_swap, hx, neg_neg])
  · right; exact Subtype.ext (by rw [hy, coe_swap, hx])
  · left; exact Subtype.ext (hy.trans hx.symm)

/-- The two points are at distance `D`. -/
theorem dist_swap (hD : 0 < D) (x : Slice D) : dist x (swap x) = D := by
  rw [Subtype.dist_eq, coe_swap, Real.dist_eq, sub_neg_eq_add, ← two_mul, abs_mul, abs_coe,
    abs_of_pos hD]
  norm_num
  ring

theorem edist_swap (hD : 0 < D) (x : Slice D) : edist x (swap x) = ENNReal.ofReal D := by
  rw [edist_dist, dist_swap hD]

theorem dist_plus_minus (hD : 0 < D) : dist (plus D) (minus D) = D := dist_swap hD (plus D)

/-! ## The backward kernel -/

/-- The backward kernel of Example 3.50 for elapsed time `τ`: weight
`1/2 + 1/2 exp(-C τ / D²)` at the starting point and the remaining weight at the other point. -/
def kernel (C D τ : ℝ) : Kernel (Slice D) (Slice D) :=
  Kernel.ofFunOfCountable fun x =>
    ENNReal.ofReal (weight C D τ) • Measure.dirac x +
      ENNReal.ofReal (1 - weight C D τ) • Measure.dirac (swap x)

theorem kernel_apply (x : Slice D) :
    kernel C D τ x = ENNReal.ofReal (weight C D τ) • Measure.dirac x +
      ENNReal.ofReal (1 - weight C D τ) • Measure.dirac (swap x) := rfl

/-- Row masses of points: the source's formulas for `ν_{±D/2,t;s}` on singletons. -/
theorem kernel_apply_singleton (hD : D ≠ 0) (x z : Slice D) :
    kernel C D τ x {z} = if z = x then ENNReal.ofReal (weight C D τ)
      else ENNReal.ofReal (1 - weight C D τ) := by
  have hne := swap_ne hD x
  rcases eq_or_eq_swap x z with rfl | rfl
  · simp [kernel_apply, hne]
  · simp [kernel_apply, hne, hne.symm]

theorem kernel_apply_self (hD : D ≠ 0) (x : Slice D) :
    kernel C D τ x {x} = ENNReal.ofReal ((1 + Real.exp (-(C * τ) / D ^ 2)) / 2) := by
  rw [kernel_apply_singleton hD, weight]
  simp

theorem kernel_apply_swap (hD : D ≠ 0) (x : Slice D) :
    kernel C D τ x {swap x} = ENNReal.ofReal ((1 - Real.exp (-(C * τ) / D ^ 2)) / 2) := by
  rw [kernel_apply_singleton hD, weight]
  simp only [swap_ne hD x, ↓reduceIte]
  congr 1
  ring

theorem isMarkovKernel_kernel (hC : 0 ≤ C) (hτ : 0 ≤ τ) : IsMarkovKernel (kernel C D τ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have h1 := weight_le_one (D := D) hC hτ
  have h0 := (weight_pos C D τ).le
  rw [kernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- Integration against a backward row is the weighted average of the two values. -/
theorem integral_kernel (hC : 0 ≤ C) (hτ : 0 ≤ τ) (x : Slice D) (u : Slice D → ℝ) :
    ∫ y, u y ∂kernel C D τ x =
      weight C D τ * u x + (1 - weight C D τ) * u (swap x) := by
  have h1 := weight_le_one (D := D) hC hτ
  have h0 := (weight_pos C D τ).le
  have hx : Integrable u (ENNReal.ofReal (weight C D τ) • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have hy : Integrable u (ENNReal.ofReal (1 - weight C D τ) • Measure.dirac (swap x)) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [kernel_apply, integral_add_measure hx hy,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

theorem kernel_zero : kernel C D 0 = Kernel.id := by
  ext1 x
  rw [kernel_apply, weight_zero, Kernel.id_apply]
  simp

/-- The reproduction formula: the source's product identity for Property (7). -/
theorem kernel_comp (hD : D ≠ 0) (hC : 0 ≤ C) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    kernel C D τ₁ ∘ₖ kernel C D τ₂ = kernel C D (τ₁ + τ₂) := by
  ext1 x
  refine Measure.ext_of_singleton fun z => ?_
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton z), kernel_apply (τ := τ₂),
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, kernel_apply_singleton hD, kernel_apply_singleton hD,
    kernel_apply_singleton hD]
  have hne := swap_ne hD x
  have hp₁ := (weight_pos C D τ₁).le
  have hp₂ := (weight_pos C D τ₂).le
  have hq₁ : 0 ≤ 1 - weight C D τ₁ := by linarith [weight_le_one (D := D) hC hτ₁]
  have hq₂ : 0 ≤ 1 - weight C D τ₂ := by linarith [weight_le_one (D := D) hC hτ₂]
  rcases eq_or_eq_swap x z with rfl | rfl
  · simp only [hne.symm, ↓reduceIte, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hp₂, ← ENNReal.ofReal_mul hq₂,
      ← ENNReal.ofReal_add (mul_nonneg hp₂ hp₁) (mul_nonneg hq₂ hq₁),
      ← weight_mul_add_one_sub_mul]
    congr 1
    ring
  · simp only [hne, ↓reduceIte, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hp₂, ← ENNReal.ofReal_mul hq₂,
      ← ENNReal.ofReal_add (mul_nonneg hp₂ hq₁) (mul_nonneg hq₂ hp₁),
      ← weight_mul_one_sub_add]
    congr 1
    ring

/-- For elapsed time `τ > 0` both points carry positive mass: rows are not point masses. -/
theorem kernel_apply_swap_pos (hD : D ≠ 0) (hC : 0 < C) (hτ : 0 < τ) (x : Slice D) :
    0 < kernel C D τ x {swap x} := by
  rw [kernel_apply_swap hD, ENNReal.ofReal_pos]
  have : Real.exp (-(C * τ) / D ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hC hτ))
      (pow_pos (abs_pos.mpr hD) 2 |>.trans_eq (sq_abs D)))
  linarith

theorem kernel_apply_self_pos (hD : D ≠ 0) (x : Slice D) : 0 < kernel C D τ x {x} := by
  rw [kernel_apply_self hD, ENNReal.ofReal_pos]
  have := Real.exp_pos (-(C * τ) / D ^ 2)
  linarith

/-! ## The Gaussian law -/

private theorem mem_Ioo_combination {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : p * a + (1 - p) * b ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have hq : 0 ≤ 1 - p := by linarith
  constructor
  · nlinarith [mul_nonneg hq hb0.le]
  · nlinarith [mul_le_mul_of_nonneg_left hb1.le hq]

/-- The restricted Gaussian law of journal Lemma 3.3 for the kernels of Example 3.50 over any
time set: if `u = Φ ∘ f` with `f` `T^{-1/2}`-Lipschitz, `T > 0`, then the heat evolution is
`Φ ∘ g` with `g` `(t - s + T)^{-1/2}`-Lipschitz. -/
theorem restrictedGaussianLaw (hC : ConstantCondition C) (hD : 0 < D) (I : Set ℝ) :
    RestrictedGaussianLaw (Slice := fun _ : I => Slice D)
      (fun s t _ => kernel C D ((t : ℝ) - s)) := by
  intro s t hst T hT f hf
  have hτ : 0 < (t : ℝ) - s := sub_pos.mpr hst
  have hC0 := hC.pos.le
  set τ := (t : ℝ) - s with hτdef
  set p := weight C D τ with hp
  have hp0 : 0 < p := weight_pos C D τ
  have hp1 : p ≤ 1 := weight_le_one hC0 hτ.le
  have hmem (x : Slice D) :
      p * gaussianProfile (f x) + (1 - p) * gaussianProfile (f (swap x)) ∈ Ioo (0 : ℝ) 1 :=
    mem_Ioo_combination hp0 hp1 (gaussianProfile_mem_Ioo _) (gaussianProfile_mem_Ioo _)
  refine ⟨fun x => gaussianQuantileReal
    (p * gaussianProfile (f x) + (1 - p) * gaussianProfile (f (swap x))),
    LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
  · rcases eq_or_eq_swap x y with rfl | rfl
    · simp
    · rw [dist_swap hD, swap_swap, Real.dist_eq]
      have hfx : |f x - f (swap x)| ≤ D / Real.sqrt T := by
        have h := hf.dist_le_mul x (swap x)
        rw [dist_swap hD, Real.dist_eq, NNReal.coe_inv, Real.coe_sqrt] at h
        rwa [div_eq_inv_mul]
      have h := abs_quantile_heat_sub_le hC hD (NNReal.coe_pos.mpr hT) hτ.le hfx
      have hK : ((NNReal.sqrt (Real.toNNReal τ + T))⁻¹ : ℝ≥0) * D =
          D / Real.sqrt (T + τ) := by
        rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_add, Real.coe_toNNReal _ hτ.le,
          add_comm, div_eq_inv_mul]
      rw [hK]
      exact h
  · change ∫ y, gaussianProfile (f y) ∂kernel C D τ x = _
    rw [integral_kernel hC0 hτ.le, gaussianProfile_gaussianQuantileReal (hmem x)]

end Bamler.TwoPointFlow

namespace Bamler.MetricFlow

open TwoPointFlow

variable {C D : ℝ} {I : Set ℝ}

/-- The two-point metric flow `X_{C,D}` of Example 3.50 over an arbitrary time set `I`: slices
`{-D/2, D/2}` at distance `D`, backward kernels keeping a point with probability
`1/2 + 1/2 exp(-C(t - s)/D²)`. The reproduction formula and the full Gaussian regularization
law are proved, from the constant condition (3.14) and `D > 0`. -/
@[reducible] def twoPoint (C D : ℝ) (hC : ConstantCondition C) (hD : 0 < D) (I : Set ℝ) :
    MetricFlow.{0} I where
  Slice _ := TwoPointFlow.Slice D
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t _ := TwoPointFlow.kernel C D ((t : ℝ) - s)
  markov _ _ hst := isMarkovKernel_kernel hC.pos.le (sub_nonneg.mpr hst)
  kernel_refl _ := by simp only [sub_self]; exact kernel_zero
  kernel_comp _ _ _ hrs hst := by
    rw [TwoPointFlow.kernel_comp hD.ne' hC.pos.le (sub_nonneg.mpr hrs) (sub_nonneg.mpr hst)]
    congr 1
    ring
  gaussian_regularization := by
    exact @RestrictedGaussianLaw.full I (fun _ => TwoPointFlow.Slice D) _ _ _ _
      (fun _ _ hst => isMarkovKernel_kernel hC.pos.le (sub_nonneg.mpr hst))
      (TwoPointFlow.restrictedGaussianLaw hC hD I)

variable {hC : ConstantCondition C} {hD : 0 < D}

theorem twoPoint_slice (t : I) :
    (twoPoint C D hC hD I).Slice t = TwoPointFlow.Slice D := rfl

theorem twoPoint_kernel (s t : I) (hst : s ≤ t) :
    (twoPoint C D hC hD I).kernel s t hst = TwoPointFlow.kernel C D ((t : ℝ) - s) := rfl

/-- The source's mass `ν_{±D/2,t;s}({±D/2}) = 1/2 + 1/2 exp(-C(t - s)/D²)`. -/
theorem twoPoint_kernel_apply_self (s t : I) (hst : s ≤ t)
    (x : (twoPoint C D hC hD I).Slice t) :
    (twoPoint C D hC hD I).kernel s t hst x {x} =
      ENNReal.ofReal (1 / 2 + 1 / 2 * Real.exp (-(C * ((t : ℝ) - s)) / D ^ 2)) := by
  rw [twoPoint_kernel, kernel_apply_self hD.ne']
  congr 1
  ring

/-- The source's mass `ν_{±D/2,t;s}({∓D/2}) = 1/2 - 1/2 exp(-C(t - s)/D²)`. -/
theorem twoPoint_kernel_apply_swap (s t : I) (hst : s ≤ t)
    (x : (twoPoint C D hC hD I).Slice t) :
    (twoPoint C D hC hD I).kernel s t hst x {swap x} =
      ENNReal.ofReal (1 / 2 - 1 / 2 * Real.exp (-(C * ((t : ℝ) - s)) / D ^ 2)) := by
  rw [twoPoint_kernel, kernel_apply_swap hD.ne']
  congr 1
  ring

/-- Restricting `X_{C,D}` over `I` to `J ⊆ I` gives `X_{C,D}` over `J`. -/
theorem twoPoint_restrict {J : Set ℝ} (hJI : J ⊆ I) :
    (twoPoint C D hC hD I).restrict hJI = twoPoint C D hC hD J := rfl

/-- For `s < t` no row of `X_{C,D}` is a point mass: both points carry positive mass. -/
theorem twoPoint_kernel_apply_pos {s t : I} (hst : s < t) (x y : TwoPointFlow.Slice D) :
    0 < (twoPoint C D hC hD I).kernel s t hst.le x {y} := by
  rcases eq_or_eq_swap x y with h | h <;> rw [h]
  · exact kernel_apply_self_pos hD.ne' x
  · exact kernel_apply_swap_pos hD.ne' hC.pos (sub_pos.mpr hst) x

end Bamler.MetricFlow
