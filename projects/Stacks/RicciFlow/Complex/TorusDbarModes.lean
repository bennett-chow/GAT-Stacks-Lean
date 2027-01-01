/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Fourier modes of the barred derivative on a torus

Source: Differential Geometry Stacks Project, *Dolbeault cohomology*
(`complex-geometry/foundations/dolbeault-cohomology.html`, sections `#torus`, `#fourier`,
`#recover-fourier`, `#torus-mode-contraction` and `#torus-zero-mode-answer`).

Write `z = x + i y` and use the barred derivative `∂_z̄ = ½ (∂_x + i ∂_y)` on functions
`ℝ × ℝ → ℂ`. The square torus is `ℂ / (ℤ + iℤ)`, so a function on it is a function of
`(x, y)` of period one in each variable. This file checks the explicit steps of the page.

* **Modes.** For integers `m, n` the mode `e_{m,n}(x, y) = exp (2πi (m x + n y))` satisfies
  `∂_z̄ e_{m,n} = π (i m - n) e_{m,n}` (`dbar_mode`). The multiplier has
  `|π (i m - n)|² = π² (m² + n²)` (`norm_dbarMultiplier_sq`); it vanishes only at
  `(m, n) = (0, 0)` (`dbarMultiplier_eq_zero_iff`) and otherwise has modulus at least `π`
  (`pi_le_norm_dbarMultiplier`). Each mode has modulus one (`norm_mode`), and its conjugate is
  the mode `(-m, -n)` (`conj_mode`).
* **The class of `dz̄`.** If `u` has period one in `x` and in `y`, with continuous partial
  derivatives, then the integral of `½ (u_x + i u_y)` over the unit square is zero
  (`integral_dbar_eq_zero`). Hence no such `u` has `∂_z̄ u = 1`
  (`not_exists_periodic_dbar_primitive_one`): `dz̄` is not `∂̄`-exact on the torus.
  The identification of `H^{0,1}` with `ℂ · [dz̄]` is not proved here.
* **The kernel `K_j = c_j (1 + cos 2πx)^j`.** For `0 < δ < 1/2` put
  `q = (1 + cos 2πδ) / (1 + cos πδ)`. Then `0 ≤ q < 1` (`kernelRatio_nonneg_lt_one`). If the
  integral of `K_j` over `[-1/2, 1/2]` is one, then `c_j δ (1 + cos πδ)^j ≤ 1`
  (`kernel_central_bound`), and the integrals of `K_j` over `[-1/2, -δ]` and `[δ, 1/2]` add up
  to at most `q^j / δ` (`kernel_tail_le`), which tends to zero (`tendsto_kernel_tail_bound`).
  The uniform convergence of the convolutions is not proved here.
* **Modes on a general torus, complex dimension one.** A real covector `ℓ = a dx + b dy` is
  `ℓ(v) = conj μ · v + μ · conj v` with `μ = (a + b i) / 2` (`realCovector_eq`); `μ` is the
  coefficient of `dz̄`, so `ℓ^{0,1} = μ dz̄`, and these coefficients are unique
  (`dbarCoeff_unique`). We have `|μ|² = (a² + b²) / 4` (`norm_dbarCoeff_sq`), `μ = 0` only for
  `ℓ = 0` (`dbarCoeff_eq_zero_iff`), and `h μ = 0` with `ℓ ≠ 0` forces `h = 0`
  (`eq_zero_of_mul_dbarCoeff_eq_zero`): a nonzero mode carries no holomorphic function. For
  `ℓ = m dx + n dy` the factor `2πi μ` is the square-torus multiplier `π (i m - n)`
  (`two_pi_I_mul_dbarCoeff`).
-/

namespace RicciFlow.Complex.TorusDbarModes

open Real

/-- The Fourier mode `e_{m,n}(x, y) = exp (2πi (m x + n y))` on the square torus. It has period
one in `x` and in `y` because `m` and `n` are integers. -/
noncomputable def mode (m n : ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m * x + n * y))

/-- The multiplier `π (i m - n)` by which `∂_z̄ = ½ (∂_x + i ∂_y)` acts on the mode `e_{m,n}`. -/
noncomputable def dbarMultiplier (m n : ℤ) : ℂ := Real.pi * (Complex.I * m - n)

/-- The coefficient `μ = (a + b i) / 2` of `dz̄` in the real covector `ℓ = a dx + b dy`,
that is, `ℓ^{0,1} = μ dz̄`. Here `dx = (dz + dz̄) / 2` and `dy = (dz - dz̄) / (2i)`. -/
noncomputable def dbarCoeff (a b : ℝ) : ℂ := (a + b * Complex.I) / 2

/-- The `x`-derivative of a mode: `∂_x e_{m,n} = 2πi m e_{m,n}`. -/
theorem hasDerivAt_mode_x (m n : ℤ) (x y : ℝ) :
    HasDerivAt (fun x' => mode m n x' y) (2 * Real.pi * Complex.I * m * mode m n x y) x := by
  have h : HasDerivAt
      (fun w : ℂ => 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * w + (n : ℂ) * (y : ℂ)))
      (2 * Real.pi * Complex.I * ((m : ℂ) * 1)) (x : ℂ) :=
    (((hasDerivAt_id (x : ℂ)).const_mul (m : ℂ)).add_const _).const_mul _
  have h2 := h.cexp.comp_ofReal
  unfold mode
  convert h2 using 1
  ring

/-- The `y`-derivative of a mode: `∂_y e_{m,n} = 2πi n e_{m,n}`. -/
theorem hasDerivAt_mode_y (m n : ℤ) (x y : ℝ) :
    HasDerivAt (fun y' => mode m n x y') (2 * Real.pi * Complex.I * n * mode m n x y) y := by
  have h : HasDerivAt
      (fun w : ℂ => 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * w))
      (2 * Real.pi * Complex.I * ((n : ℂ) * 1)) (y : ℂ) :=
    (((hasDerivAt_id (y : ℂ)).const_mul (n : ℂ)).const_add _).const_mul _
  have h2 := h.cexp.comp_ofReal
  unfold mode
  convert h2 using 1
  ring

/-- **The barred derivative of a mode.** `½ (∂_x + i ∂_y) e_{m,n} = π (i m - n) e_{m,n}`:
the two partial derivatives give `½ (2πi m + i · 2πi n) = π (i m - n)`, using `i² = -1`. -/
theorem dbar_mode (m n : ℤ) (x y : ℝ) :
    (1 / 2 : ℂ) * (deriv (fun x' => mode m n x' y) x +
      Complex.I * deriv (fun y' => mode m n x y') y) = dbarMultiplier m n * mode m n x y := by
  rw [(hasDerivAt_mode_x m n x y).deriv, (hasDerivAt_mode_y m n x y).deriv, dbarMultiplier]
  linear_combination ((Real.pi : ℂ) * n * mode m n x y) * Complex.I_sq

/-- The squared modulus of the multiplier: `|π (i m - n)|² = π² (m² + n²)`. -/
theorem norm_dbarMultiplier_sq (m n : ℤ) :
    ‖dbarMultiplier m n‖ ^ 2 = Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [dbarMultiplier]
  ring

/-- For integers `(m, n) ≠ (0, 0)` we have `m² + n² ≥ 1`. -/
private lemma one_le_sq_add_sq {m n : ℤ} (h : (m, n) ≠ (0, 0)) :
    (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ m ^ 2 + n ^ 2 := by
    rcases eq_or_ne m 0 with rfl | hm
    · have hn : n ≠ 0 := fun hn => h (by simp [hn])
      have := Int.one_le_abs hn
      nlinarith [sq_abs n]
    · have := Int.one_le_abs hm
      nlinarith [sq_abs m, sq_nonneg n]
  exact_mod_cast this

/-- The multiplier vanishes exactly on the zero mode. So the zero coefficient cannot be divided
by it; the page keeps that coefficient as the cohomology class. -/
theorem dbarMultiplier_eq_zero_iff (m n : ℤ) : dbarMultiplier m n = 0 ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro h
    by_contra hmn
    have h1 := one_le_sq_add_sq (m := m) (n := n) (fun h' => hmn (Prod.mk.inj h'))
    have h2 := norm_dbarMultiplier_sq m n
    rw [h, norm_zero] at h2
    have hpi : 0 < Real.pi ^ 2 := by positivity
    nlinarith
  · rintro ⟨rfl, rfl⟩
    simp [dbarMultiplier]

/-- **The lower bound used to divide by the multiplier.** Off the zero mode,
`|π (i m - n)| ≥ π`, because `|π (i m - n)|² = π² (m² + n²)` and `m² + n² ≥ 1`. -/
theorem pi_le_norm_dbarMultiplier {m n : ℤ} (h : (m, n) ≠ (0, 0)) :
    Real.pi ≤ ‖dbarMultiplier m n‖ := by
  have h1 := one_le_sq_add_sq h
  have h2 := norm_dbarMultiplier_sq m n
  nlinarith [norm_nonneg (dbarMultiplier m n), Real.pi_pos,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)]

/-- Each mode has modulus one. -/
theorem norm_mode (m n : ℤ) (x y : ℝ) : ‖mode m n x y‖ = 1 := by
  have : (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) =
      ((2 * Real.pi * ((m : ℝ) * x + (n : ℝ) * y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [mode, this, Complex.norm_exp_ofReal_mul_I]

/-- The conjugate of the mode `(m, n)` is the mode `(-m, -n)`. This is why the Fourier
coefficient `f_{m,n}` is the integral of `f` against the conjugate mode. -/
theorem conj_mode (m n : ℤ) (x y : ℝ) :
    (starRingEnd ℂ) (mode m n x y) = mode (-m) (-n) x y := by
  rw [mode, mode, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast
  ring

/-- Integrating a continuous partial derivative over one period of a periodic function gives
zero (fundamental theorem of calculus in the inner variable). -/
private lemma integral_partial_eq_zero (f f' : ℝ → ℂ) (hp : f 1 = f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    (∫ t in (0 : ℝ)..1, f' t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1), hp, sub_self]

/-- **The mean of `∂_z̄ u` vanishes.** Let `u` have period one in `x` and in `y`, with
partial derivatives `u_x`, `u_y` (as `HasDerivAt` in each variable) that are jointly
continuous. Then the integral of `½ (u_x + i u_y)` over the unit square is zero.
The `u_x` term integrates to `u(1, y) - u(0, y) = 0` in `x`; the `u_y` term does so in `y`
after exchanging the order of integration (Fubini for a continuous function on the square). -/
theorem integral_dbar_eq_zero (u ux uy : ℝ → ℝ → ℂ)
    (hpx : ∀ x y, u (x + 1) y = u x y) (hpy : ∀ x y, u x (y + 1) = u x y)
    (hux : ∀ x y, HasDerivAt (fun x' => u x' y) (ux x y) x)
    (huy : ∀ x y, HasDerivAt (fun y' => u x y') (uy x y) y)
    (hcx : Continuous (Function.uncurry ux)) (hcy : Continuous (Function.uncurry uy)) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 / 2 : ℂ) * (ux x y + Complex.I * uy x y)) = 0 := by
  have hcxy : ∀ y, Continuous fun x => ux x y := fun y =>
    hcx.comp (continuous_id.prodMk continuous_const)
  have hcyx : ∀ y, Continuous fun x => uy x y := fun y =>
    hcy.comp (continuous_id.prodMk continuous_const)
  have hcyy : ∀ x, Continuous fun y => uy x y := fun x =>
    hcy.comp (continuous_const.prodMk continuous_id)
  have hA : ∀ y, (∫ x in (0 : ℝ)..1, ux x y) = 0 := fun y =>
    integral_partial_eq_zero (fun x => u x y) (fun x => ux x y)
      (by simpa using hpx 0 y) (fun x => hux x y) (hcxy y)
  have hB : ∀ x, (∫ y in (0 : ℝ)..1, uy x y) = 0 := fun x =>
    integral_partial_eq_zero (fun y => u x y) (fun y => uy x y)
      (by simpa using hpy x 0) (fun y => huy x y) (hcyy x)
  have inner : ∀ y, (∫ x in (0 : ℝ)..1, (1 / 2 : ℂ) * (ux x y + Complex.I * uy x y)) =
      (1 / 2 : ℂ) * Complex.I * ∫ x in (0 : ℝ)..1, uy x y := by
    intro y
    have i1 : IntervalIntegrable (fun x => ux x y) MeasureTheory.volume 0 1 :=
      (hcxy y).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun x => Complex.I * uy x y) MeasureTheory.volume 0 1 :=
      ((hcyx y).intervalIntegrable 0 1).const_mul Complex.I
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, hA y]
    ring
  have swap : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, uy x y) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, uy x y := by
    have hint : MeasureTheory.Integrable (Function.uncurry fun y x => uy x y)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      have hc : Continuous (Function.uncurry fun y x => uy x y) := hcy.comp continuous_swap
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact MeasureTheory.integral_integral_swap hint
  simp only [inner]
  rw [intervalIntegral.integral_const_mul, swap]
  simp [hB]

/-- **`dz̄` is not `∂̄`-exact on the square torus.** No function `u` of period one in `x` and
in `y`, with jointly continuous partial derivatives, satisfies `½ (u_x + i u_y) = 1`:
the integral of the left side over the unit square is `0` (`integral_dbar_eq_zero`) while
that of the right side is `1`. On the plane `u = z̄ = x - i y` is a primitive; it is not
periodic. -/
theorem not_exists_periodic_dbar_primitive_one :
    ¬ ∃ u ux uy : ℝ → ℝ → ℂ, (∀ x y, u (x + 1) y = u x y) ∧ (∀ x y, u x (y + 1) = u x y) ∧
      (∀ x y, HasDerivAt (fun x' => u x' y) (ux x y) x) ∧
      (∀ x y, HasDerivAt (fun y' => u x y') (uy x y) y) ∧
      Continuous (Function.uncurry ux) ∧ Continuous (Function.uncurry uy) ∧
      ∀ x y, (1 / 2 : ℂ) * (ux x y + Complex.I * uy x y) = 1 := by
  rintro ⟨u, ux, uy, hpx, hpy, hux, huy, hcx, hcy, h1⟩
  have := integral_dbar_eq_zero u ux uy hpx hpy hux huy hcx hcy
  simp only [h1] at this
  simp at this

/-- For `0 < δ < 1/2`: `1 + cos πδ > 0` and `cos 2πδ < cos πδ`, since `0 < πδ < 2πδ < π`
and cosine is decreasing on `[0, π]` and positive on `(-π/2, π/2)`. -/
private lemma cos_facts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    0 < 1 + Real.cos (Real.pi * δ) ∧ Real.cos (2 * Real.pi * δ) < Real.cos (Real.pi * δ) := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · have : 0 < Real.cos (Real.pi * δ) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    linarith
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)

/-- **The kernel ratio.** For `0 < δ < 1/2`, `q = (1 + cos 2πδ) / (1 + cos πδ)` satisfies
`0 ≤ q < 1`. At `δ = 0` one would get `q = 1`, so `δ > 0` is needed. -/
theorem kernelRatio_nonneg_lt_one {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    0 ≤ (1 + Real.cos (2 * Real.pi * δ)) / (1 + Real.cos (Real.pi * δ)) ∧
      (1 + Real.cos (2 * Real.pi * δ)) / (1 + Real.cos (Real.pi * δ)) < 1 := by
  obtain ⟨hA, hlt⟩ := cos_facts hδ hδ'
  refine ⟨div_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * δ)]) hA.le, ?_⟩
  rw [div_lt_one hA]
  linarith

/-- A normalized kernel has a nonnegative constant: if
`∫_{-1/2}^{1/2} c (1 + cos 2πx)^j dx = 1` then `c ≥ 0`, since the integrand without `c`
is nonnegative. -/
private lemma kernel_coeff_nonneg {c : ℝ} (j : ℕ)
    (hc : (∫ x in (-1 / 2 : ℝ)..(1 / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) = 1) :
    0 ≤ c := by
  rw [intervalIntegral.integral_const_mul] at hc
  have hI : 0 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2), (1 + Real.cos (2 * Real.pi * x)) ^ j :=
    intervalIntegral.integral_nonneg (by norm_num)
      (fun x _ => pow_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * x)]) j)
  by_contra hneg
  nlinarith [not_le.mp hneg]

/-- On `|x| ≤ δ / 2` with `δ < 1/2`: `cos 2πx ≥ cos πδ` (as `|2πx| ≤ πδ ≤ π`). -/
private lemma cos_pi_le {δ x : ℝ} (hδ' : δ < 1 / 2) (h : |x| ≤ δ / 2) :
    Real.cos (Real.pi * δ) ≤ Real.cos (2 * Real.pi * x) := by
  have hpi := Real.pi_pos
  have habs : |2 * Real.pi * x| = 2 * Real.pi * |x| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [← Real.cos_abs (2 * Real.pi * x), habs]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- On `δ ≤ |x| ≤ 1/2` with `δ > 0`: `cos 2πx ≤ cos 2πδ` (as `2πδ ≤ |2πx| ≤ π`). -/
private lemma cos_two_pi_le {δ x : ℝ} (hδ : 0 < δ) (h1 : δ ≤ |x|) (h2 : |x| ≤ 1 / 2) :
    Real.cos (2 * Real.pi * x) ≤ Real.cos (2 * Real.pi * δ) := by
  have hpi := Real.pi_pos
  have habs : |2 * Real.pi * x| = 2 * Real.pi * |x| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [← Real.cos_abs (2 * Real.pi * x), habs]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)

/-- **The central mass of the kernel.** Let `0 < δ < 1/2` and let `c` normalize
`K(x) = c (1 + cos 2πx)^j` on `[-1/2, 1/2]`. On the central interval `|x| ≤ δ/2` (length `δ`)
the kernel is at least `c (1 + cos πδ)^j`, and its integral there is at most the total
integral `1` (the kernel is nonnegative). Hence `c δ (1 + cos πδ)^j ≤ 1`. -/
theorem kernel_central_bound {δ c : ℝ} (j : ℕ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hc : (∫ x in (-1 / 2 : ℝ)..(1 / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) = 1) :
    c * δ * (1 + Real.cos (Real.pi * δ)) ^ j ≤ 1 := by
  obtain ⟨hA, -⟩ := cos_facts hδ hδ'
  have hc0 := kernel_coeff_nonneg j hc
  have hcont : Continuous fun x : ℝ => c * (1 + Real.cos (2 * Real.pi * x)) ^ j := by fun_prop
  have hK : ∀ x : ℝ, 0 ≤ c * (1 + Real.cos (2 * Real.pi * x)) ^ j := fun x =>
    mul_nonneg hc0 (pow_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * x)]) j)
  have hlow : (∫ _ in (-δ / 2)..(δ / 2), c * (1 + Real.cos (Real.pi * δ)) ^ j) ≤
      ∫ x in (-δ / 2)..(δ / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j :=
    intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) (fun x hx =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le (by
          have := cos_pi_le (x := x) hδ' (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
          linarith) j) hc0)
  have hsub : (∫ x in (-δ / 2)..(δ / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) ≤
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun x => hK x) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  nlinarith

/-- **The tail of the kernel.** Let `0 < δ < 1/2` and let `c` normalize
`K(x) = c (1 + cos 2πx)^j` on `[-1/2, 1/2]`. Then
`∫_{-1/2}^{-δ} K + ∫_{δ}^{1/2} K ≤ q^j / δ` with `q = (1 + cos 2πδ) / (1 + cos πδ)`.
On the two outer intervals `K ≤ c (1 + cos 2πδ)^j`, and their total length `1 - 2δ` is less
than one; then `c ≤ 1 / (δ (1 + cos πδ)^j)` from `kernel_central_bound`. -/
theorem kernel_tail_le {δ c : ℝ} (j : ℕ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hc : (∫ x in (-1 / 2 : ℝ)..(1 / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) = 1) :
    (∫ x in (-1 / 2 : ℝ)..(-δ), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) +
        (∫ x in δ..(1 / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) ≤
      ((1 + Real.cos (2 * Real.pi * δ)) / (1 + Real.cos (Real.pi * δ))) ^ j / δ := by
  obtain ⟨hA, -⟩ := cos_facts hδ hδ'
  have hc0 := kernel_coeff_nonneg j hc
  have hcen := kernel_central_bound j hδ hδ' hc
  have hcont : Continuous fun x : ℝ => c * (1 + Real.cos (2 * Real.pi * x)) ^ j := by fun_prop
  have hB : 0 ≤ (1 + Real.cos (2 * Real.pi * δ)) ^ j :=
    pow_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * δ)]) j
  have hApos : 0 < (1 + Real.cos (Real.pi * δ)) ^ j := pow_pos hA j
  have hM : 0 ≤ c * (1 + Real.cos (2 * Real.pi * δ)) ^ j := mul_nonneg hc0 hB
  have hpt : ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 / 2 →
      c * (1 + Real.cos (2 * Real.pi * x)) ^ j ≤ c * (1 + Real.cos (2 * Real.pi * δ)) ^ j := by
    intro x h1 h2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [Real.neg_one_le_cos (2 * Real.pi * x)])
      (by linarith [cos_two_pi_le hδ h1 h2]) j) hc0
  have h1 : (∫ x in (-1 / 2 : ℝ)..(-δ), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) ≤
      ∫ _ in (-1 / 2 : ℝ)..(-δ), c * (1 + Real.cos (2 * Real.pi * δ)) ^ j :=
    intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x hx =>
        hpt x (le_abs.mpr (Or.inr (by linarith [hx.2])))
          (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have h2 : (∫ x in δ..(1 / 2), c * (1 + Real.cos (2 * Real.pi * x)) ^ j) ≤
      ∫ _ in δ..(1 / 2), c * (1 + Real.cos (2 * Real.pi * δ)) ^ j :=
    intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x hx =>
        hpt x (le_abs.mpr (Or.inl hx.1))
          (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  have hcB : c * (1 + Real.cos (2 * Real.pi * δ)) ^ j ≤
      ((1 + Real.cos (2 * Real.pi * δ)) / (1 + Real.cos (Real.pi * δ))) ^ j / δ := by
    rw [div_pow, div_div, le_div_iff₀ (mul_pos hApos hδ)]
    nlinarith [mul_le_mul_of_nonneg_left hcen hB]
  refine le_trans ?_ hcB
  nlinarith

/-- **The tail bound tends to zero.** For `0 < δ < 1/2`, `q^j / δ → 0` as `j → ∞`,
because `0 ≤ q < 1` (`kernelRatio_nonneg_lt_one`). -/
theorem tendsto_kernel_tail_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    Filter.Tendsto
      (fun j : ℕ => ((1 + Real.cos (2 * Real.pi * δ)) / (1 + Real.cos (Real.pi * δ))) ^ j / δ)
      Filter.atTop (nhds 0) := by
  obtain ⟨h0, h1⟩ := kernelRatio_nonneg_lt_one hδ hδ'
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).div_const δ
  rwa [zero_div] at this

/-- The conjugate of `μ = (a + b i) / 2` is `(a - b i) / 2`, the coefficient of `dz`. -/
private lemma conj_dbarCoeff (a b : ℝ) :
    (starRingEnd ℂ) (dbarCoeff a b) = (a - b * Complex.I) / 2 := by
  rw [dbarCoeff, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

/-- **Type decomposition of a real covector.** For `ℓ = a dx + b dy` and `v ∈ ℂ`,
`ℓ(v) = a Re v + b Im v = conj μ · v + μ · conj v` with `μ = (a + b i) / 2`. Thus
`ℓ^{1,0} = conj μ dz` and `ℓ^{0,1} = μ dz̄` are conjugate. -/
theorem realCovector_eq (a b : ℝ) (v : ℂ) :
    ((a * v.re + b * v.im : ℝ) : ℂ) =
      (starRingEnd ℂ) (dbarCoeff a b) * v + dbarCoeff a b * (starRingEnd ℂ) v := by
  have key : ∀ p q : ℝ, ((a * p + b * q : ℝ) : ℂ) =
      (a - b * Complex.I) / 2 * (p + q * Complex.I) +
        (a + b * Complex.I) / 2 * (p - q * Complex.I) := by
    intro p q
    push_cast
    linear_combination ((b : ℂ) * q) * Complex.I_sq
  have hc : (starRingEnd ℂ) v = (v.re : ℂ) - (v.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have := key v.re v.im
  rw [Complex.re_add_im] at this
  rw [conj_dbarCoeff, hc, dbarCoeff]
  exact this

/-- **Uniqueness of the type decomposition.** If `ℓ(v) = l · v + μ' · conj v` for all `v`,
then `l = conj μ` and `μ' = μ` with `μ = (a + b i) / 2`; test with `v = 1` and `v = i`. -/
theorem dbarCoeff_unique (a b : ℝ) (l μ : ℂ)
    (h : ∀ v : ℂ, l * v + μ * (starRingEnd ℂ) v = ((a * v.re + b * v.im : ℝ) : ℂ)) :
    l = (starRingEnd ℂ) (dbarCoeff a b) ∧ μ = dbarCoeff a b := by
  have h1 := h 1
  have h2 := h Complex.I
  simp only [map_one, mul_one, Complex.one_re, Complex.one_im, mul_zero, add_zero,
    Complex.conj_I, Complex.I_re, Complex.I_im, zero_add] at h1 h2
  rw [conj_dbarCoeff, dbarCoeff]
  constructor
  · linear_combination (1 / 2 : ℂ) * h1 + (-Complex.I / 2) * h2 + ((l - μ) / 2) * Complex.I_sq
  · linear_combination (1 / 2 : ℂ) * h1 + (Complex.I / 2) * h2 + ((μ - l) / 2) * Complex.I_sq

/-- The squared modulus `|μ|² = (a² + b²) / 4` of the coefficient `μ = (a + b i) / 2`.
(With the Euclidean norm, `|dz̄| = √2`, so `|μ dz̄| = |ℓ| / √2`; that remark is not proved
here.) -/
theorem norm_dbarCoeff_sq (a b : ℝ) : ‖dbarCoeff a b‖ ^ 2 = (a ^ 2 + b ^ 2) / 4 := by
  rw [dbarCoeff, norm_div, div_pow, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.norm_two]
  norm_num

/-- `ℓ^{0,1} = 0` only for `ℓ = 0`: the coefficient `μ = (a + b i) / 2` vanishes exactly when
`a = b = 0`. -/
theorem dbarCoeff_eq_zero_iff (a b : ℝ) : dbarCoeff a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h2 := norm_dbarCoeff_sq a b
    rw [h, norm_zero] at h2
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · rintro ⟨rfl, rfl⟩
    simp [dbarCoeff]

/-- **Nonzero modes carry no holomorphic functions.** If `∂̄ h = 0`, the coefficient `h` of a
nonzero mode satisfies `h · μ = 0` with `μ = ℓ^{0,1}`; since `ℓ ≠ 0` forces `μ ≠ 0`,
we get `h = 0`. -/
theorem eq_zero_of_mul_dbarCoeff_eq_zero {a b : ℝ} {h : ℂ} (hab : (a, b) ≠ (0, 0))
    (hμ : h * dbarCoeff a b = 0) : h = 0 := by
  refine (mul_eq_zero.mp hμ).resolve_right fun h0 => hab ?_
  obtain ⟨rfl, rfl⟩ := (dbarCoeff_eq_zero_iff a b).mp h0
  rfl

/-- **Consistency with the square torus.** For `ℓ = m dx + n dy` the general factor `2πi μ`,
with `μ = (m + n i) / 2`, is the square-torus multiplier `π (i m - n)`. -/
theorem two_pi_I_mul_dbarCoeff (m n : ℤ) :
    2 * Real.pi * Complex.I * dbarCoeff m n = dbarMultiplier m n := by
  rw [dbarCoeff, dbarMultiplier]
  push_cast
  linear_combination ((Real.pi : ℂ) * n) * Complex.I_sq

end RicciFlow.Complex.TorusDbarModes
