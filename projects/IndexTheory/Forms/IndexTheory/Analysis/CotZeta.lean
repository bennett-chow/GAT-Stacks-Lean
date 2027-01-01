import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries

/-!
# Cotangent values of the periodic zeta functions

For `0 < a < 1`: the paired partial fractions `π cot (π a) = Σ_{n ≥ 0} (1/(n+a) - 1/(n+1-a))`
and `π² / sin² (π a) = Σ_{n ≥ 0} (1/(n+a)² + 1/(n+1-a)²)`; the odd Hurwitz zeta value
`ζ_odd(a, 1) = (π/2) cot (π a)` (a limit `s → 1⁺` by dominated convergence); `ζ_even(a, 2)`;
and through the functional equations `sinZeta a 0 = cot (π a)/2` and
`cosZeta a (-1) = -1/(4 sin² (π a))`. The twisted eta function
`etaTwist a s = -2 cosZeta(a, s - 1) + 2 cot (2π a) sinZeta(a, s)` is entire, is given by its
Dirichlet series for `Re s > 2`, and `etaTwist a 0 = cot² (π a)` for `0 < a < 1/2`.
-/

noncomputable section


/-! ## Cotangent values of the periodic zeta functions -/

noncomputable section

open Real Filter Topology Set

namespace IndexTheory

namespace CotZeta

/-- The telescoping series `Σ (1/(n+a) - 1/(n+1+a)) = 1/a`. -/
theorem hasSum_telescope {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => ((n : ℝ) + a)⁻¹ - ((n : ℝ) + 1 + a)⁻¹) a⁻¹ := by
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + a)⁻¹ - ((n : ℝ) + 1 + a)⁻¹ := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + a := by positivity
    rw [sub_nonneg]
    exact inv_anti₀ h1 (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, (((n : ℝ) + a)⁻¹ - ((n : ℝ) + 1 + a)⁻¹) =
      a⁻¹ - ((N : ℝ) + a)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  simp_rw [hsum]
  have h0 : Tendsto (fun N : ℕ => ((N : ℝ) + a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := a⁻¹)).sub h0

theorem mem_integerComplement_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (a : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have hr : (n : ℝ) = a := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n := hr ▸ ha.1
  have h2 : (n : ℝ) < 1 := hr ▸ ha.2
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-- **Partial fractions of the cotangent**, in paired form:
`π cot (π a) = Σ_{n ≥ 0} (1/(n + a) - 1/(n + 1 - a))` for `0 < a < 1`. -/
theorem hasSum_cot_pair {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + a)⁻¹ - ((n : ℝ) + 1 - a)⁻¹) (π * Real.cot (π * a)) := by
  have hx := mem_integerComplement_of_mem_Ioo ha
  have hS := (summable_cotTerm hx).hasSum
  rw [← cot_series_rep' hx] at hS
  have hR : HasSum (fun n : ℕ => (a - ((n : ℝ) + 1))⁻¹ + (a + ((n : ℝ) + 1))⁻¹)
      (π * Real.cot (π * a) - a⁻¹) := by
    rw [← Complex.hasSum_ofReal]
    convert hS using 1
    · funext n
      simp [cotTerm]
    · push_cast
      ring
  convert (hasSum_telescope ha.1).add hR using 1
  · funext n
    rw [show a - ((n : ℝ) + 1) = -((n : ℝ) + 1 - a) by ring,
      show a + ((n : ℝ) + 1) = (n : ℝ) + 1 + a by ring, inv_neg]
    ring
  · ring

end CotZeta

end IndexTheory

end

namespace IndexTheory

namespace CotZeta

open Real Filter Topology Set

/-- The derivative of `x ↦ π cot (π x)`. -/
theorem hasDerivAt_pi_mul_cot {a : ℝ} (ha : Real.sin (π * a) ≠ 0) :
    HasDerivAt (fun x => π * Real.cot (π * x)) (-(π ^ 2 / Real.sin (π * a) ^ 2)) a := by
  have hcos : HasDerivAt (fun x => Real.cos (π * x)) (-Real.sin (π * a) * π) a := by
    simpa using ((hasDerivAt_id a).const_mul π).cos
  have hsin : HasDerivAt (fun x => Real.sin (π * x)) (Real.cos (π * a) * π) a := by
    simpa using ((hasDerivAt_id a).const_mul π).sin
  have h := (hcos.div hsin ha).const_mul π
  have hcot : (fun x => π * Real.cot (π * x)) =
      fun x => π * (Real.cos (π * x) / Real.sin (π * x)) := by
    funext x
    rw [Real.cot_eq_cos_div_sin]
  rw [hcot]
  convert h using 1
  have hsc := Real.sin_sq_add_cos_sq (π * a)
  field_simp
  linear_combination hsc

/-- **Partial fractions of `π² / sin²`:** `Σ_{n ≥ 0} (1/(n+a)² + 1/(n+1-a)²) = π² / sin² (π a)`. -/
theorem hasSum_inv_sq_pair {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + a)⁻¹ ^ 2 + ((n : ℝ) + 1 - a)⁻¹ ^ 2)
      (π ^ 2 / Real.sin (π * a) ^ 2) := by
  set δ : ℝ := min a (1 - a) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min a (1 - a) := lt_min ha.1 (by linarith [ha.2])
    positivity
  have hδa : δ < a := by
    have : min a (1 - a) ≤ a := min_le_left _ _
    linarith
  have hδa' : a < 1 - δ := by
    have : min a (1 - a) ≤ 1 - a := min_le_right _ _
    linarith
  set t : Set ℝ := Ioo δ (1 - δ) with ht
  let g : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + x)⁻¹ - ((n : ℝ) + 1 - x)⁻¹
  let g' : ℕ → ℝ → ℝ := fun n x => -(((n : ℝ) + x)⁻¹ ^ 2 + ((n : ℝ) + 1 - x)⁻¹ ^ 2)
  let u : ℕ → ℝ := fun n => 2 * ((n : ℝ) + δ)⁻¹ ^ 2
  have hu : Summable u := by
    have h := (Real.summable_one_div_nat_add_rpow δ 2).mpr (by norm_num)
    refine (h.mul_left 2).congr fun n => ?_
    rw [abs_of_pos (by positivity), Real.rpow_two, one_div]
    simp only [u, inv_pow]
  have hpos : ∀ n : ℕ, ∀ x ∈ t, (0 < (n : ℝ) + x) ∧ (0 < (n : ℝ) + 1 - x) := by
    intro n x hx
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := hx.1
    have h2 := hx.2
    constructor
    · linarith
    · linarith
  have hg : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    obtain ⟨h1, h2⟩ := hpos n y hy
    have e1 : HasDerivAt (fun x => ((n : ℝ) + x)⁻¹) (-1 / ((n : ℝ) + y) ^ 2) y := by
      have h := ((hasDerivAt_id y).const_add (n : ℝ)).inv h1.ne'
      simp only [id] at h
      exact h
    have e2 : HasDerivAt (fun x => ((n : ℝ) + 1 - x)⁻¹) (1 / ((n : ℝ) + 1 - y) ^ 2) y := by
      have h := ((hasDerivAt_id y).const_sub ((n : ℝ) + 1)).inv h2.ne'
      simp only [id, neg_neg] at h
      exact h
    convert e1.sub e2 using 1
    simp only [g', inv_pow]
    ring
  have hg' : ∀ n y, y ∈ t → ‖g' n y‖ ≤ u n := by
    intro n y hy
    obtain ⟨h1, h2⟩ := hpos n y hy
    have hy1 := hy.1
    have hy2 := hy.2
    have b1 : ((n : ℝ) + y)⁻¹ ^ 2 ≤ ((n : ℝ) + δ)⁻¹ ^ 2 := by
      gcongr
    have b2 : ((n : ℝ) + 1 - y)⁻¹ ^ 2 ≤ ((n : ℝ) + δ)⁻¹ ^ 2 := by
      gcongr
      linarith
    simp only [g', u, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hat : a ∈ t := ⟨hδa, hδa'⟩
  have hg0 : Summable fun n => g n a := (hasSum_cot_pair ha).summable
  have hD := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hat hg0 hat
  have heq : (fun z => ∑' n, g n z) =ᶠ[𝓝 a] fun x => π * Real.cot (π * x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hat] with z hz
    have hz01 : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (hasSum_cot_pair hz01).tsum_eq
  have hsin : Real.sin (π * a) ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ha.1])
      (by nlinarith [Real.pi_pos, ha.2])).ne'
  have hD2 := (hD.congr_of_eventuallyEq heq.symm)
  have hval := hD2.unique (hasDerivAt_pi_mul_cot hsin)
  have hsum : Summable fun n => g' n a :=
    Summable.of_norm_bounded hu fun n => hg' n a hat
  have h3 := hsum.hasSum
  rw [hval] at h3
  have h4 := h3.neg
  simp only [g', neg_neg] at h4
  exact h4

end CotZeta

end IndexTheory

namespace IndexTheory

namespace CotZeta

open Real Filter Topology Set HurwitzZeta

/-- A difference bound for `x ↦ x^{-s}` from Bernoulli's inequality. -/
theorem rpow_neg_sub_rpow_neg_le {x y s : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2) : x ^ (-s) - y ^ (-s) ≤ 2 * (y - x) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have ht0 : 0 < x / y := div_pos hx0 hy0
  have ht1 : x / y ≤ 1 := (div_le_one hy0).mpr hxy
  -- `y^{-s} = x^{-s} (x/y)^s`
  have hyx : y ^ (-s) = x ^ (-s) * (x / y) ^ s := by
    rw [Real.div_rpow hx0.le hy0.le, Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
    field_simp
  -- Bernoulli: `(x/y)^s ≥ 1 + s (x/y - 1)`
  have hb := one_add_mul_self_le_rpow_one_add (s := x / y - 1) (by linarith) hs1
  rw [add_sub_cancel] at hb
  have hxs : x ^ (-s) ≤ x⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hxs0 : 0 ≤ x ^ (-s) := Real.rpow_nonneg hx0.le _
  rw [hyx]
  have h1 : x ^ (-s) - x ^ (-s) * (x / y) ^ s ≤ x ^ (-s) * (s * (1 - x / y)) := by
    nlinarith
  have h2 : s * (1 - x / y) ≤ 2 * ((y - x) / x) := by
    have e : 1 - x / y = (y - x) / y := by field_simp
    rw [e]
    have hyxn : 0 ≤ y - x := by linarith
    have e2 : (y - x) / y ≤ (y - x) / x := div_le_div_of_nonneg_left hyxn hx0 hxy
    have e3 : 0 ≤ (y - x) / y := div_nonneg hyxn hy0.le
    nlinarith
  have h3 : x ^ (-s) * (s * (1 - x / y)) ≤ x⁻¹ * (2 * ((y - x) / x)) := by
    have : 0 ≤ s * (1 - x / y) := mul_nonneg (by linarith) (by linarith)
    exact mul_le_mul hxs h2 this (inv_nonneg.mpr hx0.le)
  calc x ^ (-s) - x ^ (-s) * (x / y) ^ s ≤ x⁻¹ * (2 * ((y - x) / x)) := h1.trans h3
    _ = 2 * (y - x) / x ^ 2 := by field_simp

/-- The real terms of the paired odd Hurwitz series. -/
def oddTerm (a : ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  (((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s)) / 2

theorem abs_oddTerm_le {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    {n : ℕ} (hn : 1 ≤ n) : |oddTerm a s n| ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold oddTerm
  rw [abs_div, abs_two]
  rcases le_total a (1 / 2) with h | h
  · have hxy : (n : ℝ) + a ≤ (n : ℝ) + 1 - a := by linarith
    have hb := rpow_neg_sub_rpow_neg_le (x := (n : ℝ) + a) (by linarith [ha.1]) hxy hs1 hs2
    have hnn : 0 ≤ ((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s) := by
      rw [sub_nonneg]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hxy (by linarith)
    rw [abs_of_nonneg hnn]
    have h2 : 2 * ((n : ℝ) + 1 - a - ((n : ℝ) + a)) / ((n : ℝ) + a) ^ 2 ≤ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (pow_pos (by linarith [ha.1]) 2)]
      have : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) + a) ^ 2 ≥ 1 := by
        rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        nlinarith [ha.1]
      nlinarith [ha.1, ha.2]
    linarith
  · have hxy : (n : ℝ) + 1 - a ≤ (n : ℝ) + a := by linarith
    have hb := rpow_neg_sub_rpow_neg_le (x := (n : ℝ) + 1 - a) (by linarith [ha.2]) hxy hs1 hs2
    have hnp : ((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s) ≤ 0 := by
      rw [sub_nonpos]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.2]) hxy (by linarith)
    rw [abs_of_nonpos hnp]
    have h2 : 2 * ((n : ℝ) + a - ((n : ℝ) + 1 - a)) / ((n : ℝ) + 1 - a) ^ 2 ≤
        2 * ((n : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by nlinarith [ha.2])]
      have : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) + 1 - a) ^ 2 ≥ 1 := by
        rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        nlinarith [ha.2]
      nlinarith [ha.1, ha.2]
    linarith

theorem abs_oddTerm_zero_le {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs2 : s ≤ 2) :
    |oddTerm a s 0| ≤ a ^ (-2 : ℝ) + (1 - a) ^ (-2 : ℝ) := by
  unfold oddTerm
  simp only [Nat.cast_zero, zero_add]
  have h1 : a ^ (-s) ≤ a ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2.le (by linarith)
  have h2 : (1 - a) ^ (-s) ≤ (1 - a) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith [ha.2]) (by linarith [ha.1]) (by linarith)
  have h3 : 0 ≤ a ^ (-s) := Real.rpow_nonneg ha.1.le _
  have h4 : 0 ≤ (1 - a) ^ (-s) := Real.rpow_nonneg (by linarith [ha.2]) _
  rw [abs_div, abs_two]
  have := abs_sub (a ^ (-s)) ((1 - a) ^ (-s))
  rw [abs_of_nonneg h3, abs_of_nonneg h4] at this
  linarith

/-- **The odd Hurwitz zeta function at `s = 1`:** `ζ_odd(a, 1) = (π/2) cot (π a)`. -/
theorem hurwitzZetaOdd_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    hurwitzZetaOdd a 1 = ((π / 2 * Real.cot (π * a) : ℝ) : ℂ) := by
  -- the series for `s > 1`
  have hser : ∀ s : ℝ, 1 < s →
      HasSum (fun n : ℕ => ((oddTerm a s n : ℝ) : ℂ)) (hurwitzZetaOdd a s) := by
    intro s hs
    have h := hasSum_nat_hurwitzZetaOdd_of_mem_Icc ⟨ha.1.le, ha.2.le⟩
      (s := (s : ℂ)) (by simpa using hs)
    convert h using 1
    funext n
    have hna : (0 : ℝ) < (n : ℝ) + a := by linarith [ha.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have e1 : (((n : ℝ) + a) ^ (-s) : ℝ) = (1 / ((n : ℂ) + a) ^ (s : ℂ) : ℂ) := by
      rw [Real.rpow_neg hna.le, Complex.ofReal_inv, Complex.ofReal_cpow hna.le]
      push_cast
      ring
    have e2 : (((n : ℝ) + 1 - a) ^ (-s) : ℝ) = (1 / ((n : ℂ) + 1 - a) ^ (s : ℂ) : ℂ) := by
      rw [Real.rpow_neg (by linarith [ha.2]), Complex.ofReal_inv,
        Complex.ofReal_cpow (by linarith [ha.2])]
      push_cast
      rw [one_div]
    unfold oddTerm
    push_cast
    rw [← e1, ← e2]
  -- the bound
  let bound : ℕ → ℝ := fun n =>
    ((n : ℝ) ^ 2)⁻¹ + (if n = 0 then a ^ (-2 : ℝ) + (1 - a) ^ (-2 : ℝ) else 0)
  have hbound : Summable bound :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).add (hasSum_ite_eq 0 _).summable
  have hb : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → ∀ n, ‖((oddTerm a s n : ℝ) : ℂ)‖ ≤ bound n := by
    intro s hs1 hs2 n
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := abs_oddTerm_zero_le ha hs2
      simpa [bound] using this
    · have := abs_oddTerm_le ha hs1 hs2 hn
      simpa [bound, hn.ne'] using this
  -- pointwise limits
  have hlim : ∀ n : ℕ, Tendsto (fun s : ℝ => ((oddTerm a s n : ℝ) : ℂ)) (𝓝[>] 1)
      (𝓝 ((oddTerm a 1 n : ℝ) : ℂ)) := by
    intro n
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hna : (0 : ℝ) < (n : ℝ) + a := by linarith [ha.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have c1 : ContinuousAt (fun s : ℝ => ((n : ℝ) + a) ^ (-s)) 1 :=
      (Real.continuousAt_const_rpow hna.ne').comp continuous_neg.continuousAt
    have hna' : (0 : ℝ) < (n : ℝ) + 1 - a := by
      linarith [ha.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have c2 : ContinuousAt (fun s : ℝ => ((n : ℝ) + 1 - a) ^ (-s)) 1 :=
      (Real.continuousAt_const_rpow hna'.ne').comp continuous_neg.continuousAt
    exact ((c1.sub c2).div_const 2).tendsto
  have hT := tendsto_tsum_of_dominated_convergence hbound hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
    exact hb s hs.1.le hs.2.le)
  -- the analytic function
  have hcont : Tendsto (fun s : ℝ => hurwitzZetaOdd a s) (𝓝[>] 1) (𝓝 (hurwitzZetaOdd a 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have := ((differentiable_hurwitzZetaOdd a).continuous.tendsto (1 : ℂ)).comp
      (Complex.continuous_ofReal.tendsto (1 : ℝ))
    exact this
  have heq : (fun s : ℝ => hurwitzZetaOdd a s) =ᶠ[𝓝[>] 1]
      fun s => ∑' n, ((oddTerm a s n : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hser s hs).tsum_eq.symm
  have hlimit := tendsto_nhds_unique (hcont.congr' heq) hT
  rw [hlimit]
  -- the value at `s = 1`
  have hc := (hasSum_cot_pair ha).div_const 2
  have h1 : (fun n : ℕ => oddTerm a 1 n) =
      fun n : ℕ => (((n : ℝ) + a)⁻¹ - ((n : ℝ) + 1 - a)⁻¹) / 2 := by
    funext n
    unfold oddTerm
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [← Complex.ofReal_tsum, h1, hc.tsum_eq]
  congr 1
  ring

end CotZeta

end IndexTheory

namespace IndexTheory

namespace CotZeta

open Real Filter Topology Set HurwitzZeta

/-- **The even Hurwitz zeta function at `s = 2`:** `ζ_even(a, 2) = π² / (2 sin² (π a))`. -/
theorem hurwitzZetaEven_two {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    hurwitzZetaEven a 2 = ((π ^ 2 / (2 * Real.sin (π * a) ^ 2) : ℝ) : ℂ) := by
  have h := hasSum_nat_hurwitzZetaEven_of_mem_Icc ⟨ha.1.le, ha.2.le⟩ (s := 2) (by norm_num)
  have hr := ((hasSum_inv_sq_pair ha).div_const 2)
  rw [← Complex.hasSum_ofReal] at hr
  refine h.unique (hr.congr_fun fun n => ?_) |>.trans ?_
  · have e : ((2 : ℂ)) = ((2 : ℕ) : ℂ) := by norm_num
    rw [e, Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast
    rw [inv_pow, inv_pow]
    ring
  · push_cast
    ring

/-- **The sine zeta function at `s = 0`:** `Σ sin (2π a n) "=" cot (π a) / 2`. -/
theorem sinZeta_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    sinZeta a 0 = ((Real.cot (π * a) / 2 : ℝ) : ℂ) := by
  have h := sinZeta_one_sub (a : UnitAddCircle) (s := 1) (fun n => by
    intro h1
    have := congrArg Complex.re h1
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [sub_self] at h
  rw [h, hurwitzZetaOdd_one ha, Complex.Gamma_one, Complex.cpow_neg_one]
  have hs : Complex.sin (π * 1 / 2) = 1 := by
    rw [mul_one, Complex.sin_pi_div_two]
  rw [hs]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **The cosine zeta function at `s = -1`:** `Σ n cos (2π a n) "=" -1/(4 sin² (π a))`. -/
theorem cosZeta_neg_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    cosZeta a (-1) = ((-1 / (4 * Real.sin (π * a) ^ 2) : ℝ) : ℂ) := by
  have h := cosZeta_one_sub (a : UnitAddCircle) (s := 2) (fun n => by
    intro h1
    have := congrArg Complex.re h1
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [show (1 : ℂ) - 2 = -1 by norm_num] at h
  have hG : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    simp
  rw [h, hurwitzZetaEven_two ha, hG]
  have hc : Complex.cos (π * 2 / 2) = -1 := by
    rw [mul_div_assoc, div_self two_ne_zero, mul_one, Complex.cos_pi]
  rw [hc]
  have hp : (2 * (π : ℂ)) ^ (-(2 : ℂ)) = ((2 * (π : ℂ)) ^ 2)⁻¹ := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  rw [hp]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : Real.sin (π * a) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ha.1])
      (by nlinarith [Real.pi_pos, ha.2])).ne'
  have hsin' : ((Real.sin (π * a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  push_cast
  field_simp
  ring

/-- The twisted eta function `-2 cosZeta(a, s - 1) + 2 cot(2π a) sinZeta(a, s)` of a rotation by
the angle `θ = 2π a` (the `γ`-term of the equivariant eta function of `S³/Γ`). -/
def etaTwist (a : ℝ) (s : ℂ) : ℂ :=
  -2 * cosZeta a (s - 1) + 2 * (Real.cot (2 * π * a) : ℂ) * sinZeta a s

theorem differentiable_etaTwist {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Differentiable ℂ (etaTwist a) := by
  have ha0 : ((a : ℝ) : UnitAddCircle) ≠ 0 := by
    rw [ne_eq, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = a := by simpa using hn
    have h1 : (0 : ℝ) < n := hn' ▸ ha.1
    have h2 : (n : ℝ) < 1 := hn' ▸ ha.2
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  intro s
  unfold etaTwist
  refine ((differentiableAt_const _).mul ?_).add
    ((differentiableAt_const _).mul (differentiableAt_sinZeta _ s))
  exact (differentiableAt_cosZeta _ (Or.inr ha0)).comp s
    ((differentiableAt_id).sub (differentiableAt_const _))

/-- **The value at `s = 0`:** `etaTwist a 0 = cot² (π a)` for `0 < a < 1/2`. -/
theorem etaTwist_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    etaTwist a 0 = ((Real.cot (π * a) ^ 2 : ℝ) : ℂ) := by
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hs : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ha.1])
      (by nlinarith [Real.pi_pos, ha.2])
  have hc : 0 < Real.cos (π * a) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos, ha.1, ha.2]
  have hsc := Real.sin_sq_add_cos_sq (π * a)
  have hcot2 : Real.cot (2 * π * a) = (Real.cos (π * a) ^ 2 - Real.sin (π * a) ^ 2) /
      (2 * Real.sin (π * a) * Real.cos (π * a)) := by
    rw [Real.cot_eq_cos_div_sin, show 2 * π * a = 2 * (π * a) by ring, Real.cos_two_mul,
      Real.sin_two_mul]
    congr 1
    linear_combination hsc
  have key : -2 * (-1 / (4 * Real.sin (π * a) ^ 2)) +
      2 * Real.cot (2 * π * a) * (Real.cot (π * a) / 2) = Real.cot (π * a) ^ 2 := by
    rw [hcot2, Real.cot_eq_cos_div_sin]
    field_simp
    linear_combination (-4) * hsc
  unfold etaTwist
  rw [zero_sub, cosZeta_neg_one ha', sinZeta_zero ha', ← key]
  push_cast
  ring

/-- **Dirichlet series of the twisted eta function** for `Re s > 2`. -/
theorem hasSum_etaTwist (a : ℝ) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun m : ℕ => (-2 * (m : ℂ) * Real.cos (2 * π * a * m) +
        2 * (Real.cot (2 * π * a) : ℂ) * Real.sin (2 * π * a * m)) / (m : ℂ) ^ s)
      (etaTwist a s) := by
  have h1 := hasSum_nat_cosZeta a (s := s - 1) (by simp; linarith)
  have h2 := hasSum_nat_sinZeta a (s := s) (by linarith)
  have h := (h1.mul_left (-2)).add (h2.mul_left (2 * (Real.cot (2 * π * a) : ℂ)))
  unfold etaTwist
  refine h.congr_fun fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hs
      simp at hs
      linarith
    have hs1 : s - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    simp [Complex.zero_cpow hs0, Complex.zero_cpow hs1]
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hpow : (m : ℂ) ^ s = (m : ℂ) ^ (s - 1) * m := by
      calc (m : ℂ) ^ s = (m : ℂ) ^ ((s - 1) + 1) := by rw [sub_add_cancel]
        _ = (m : ℂ) ^ (s - 1) * (m : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hm0
        _ = (m : ℂ) ^ (s - 1) * m := by rw [Complex.cpow_one]
    rw [hpow]
    have hp0 : (m : ℂ) ^ (s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hm0 h.1
    field_simp

end CotZeta

end IndexTheory

end
