/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The decisive computations in the centre estimate for Gage's inequality

Source: Differential Geometry Stacks Project, *Gage's inequality*,
`mean-curvature-flow/curve-shortening-flow/gage.html` (sections `#inequality`, `#proof`,
`#disk`, `#kernel`, `#kernel-series`, `#fourier`). The page labels its Fourier proof of the
centre estimate as an unverified AI-assisted derivation. This file checks the finite,
explicit steps of that derivation. It does not prove Gage's inequality itself.

Gage's inequality says that a closed convex plane curve of length `L`, enclosed area `A`
and curvature `κ` satisfies `∫ κ² ds ≥ π L / A`. Write `p` for the support function about a
chosen centre, `q = L / (2π)` for the radius of the circle of length `L`, and
`D = q² - A / π`, which is nonnegative by the isoperimetric inequality.

* **Bonnesen algebra.** `L z - A - π z² = π (D - (z - q)²)` (`bonnesen_factor`). Hence
  `|z - q| ≤ √D` gives `L z - A - π z² ≥ 0` (`bonnesen_nonneg`). Integrated over arclength,
  with `∫ p ds = 2A` and `∫ 1 ds = L`, this gives `π ∫ p² ds ≤ L A`
  (`integral_bonnesen_le`). With the Cauchy–Schwarz inequality `L² ≤ (∫ p²)(∫ κ²)`, this
  gives `∫ κ² ≥ π L / A` (`pi_mul_div_le_of_cauchySchwarz`, a real-number statement).
* **Telescoping.** `1 / (j² - 1) = ½ (1/(j - 1) - 1/(j + 1))` and `∑_{j ≥ 2} 1/(j² - 1) = 3/4`.
* **The kernel** `F(d) = (1 - (π - d) sin d) / 2`. It solves `F'' + F = ½ + cos d`, has
  `F(0) = F(2π) = ½`, `F'(0) = -π/2`, `F'(2π) = π/2` and `F(2π - d) = F(d)`. Its Fourier
  coefficients on `[0, 2π]` are `∫ F = 0`, `∫ F cos d = -π/4`,
  `∫ F cos (j d) = π / (j² - 1)` for `j ≥ 2`, and `∫ F sin (j d) = 0`. The identification of
  `F` with the series `-¼ cos d + ∑_{j ≥ 2} cos (j d) / (j² - 1)` is not proved here.
* **The bound** `|F| ≤ ½` on `[0, 2π]`, from `0 ≤ (π - d) sin d ≤ 2`. This replaces the naive
  value `G(0) = 3/4` of the kernel without the first harmonic.
* **The quadratic-form step.** `|V_j|² = ∑_{i,l} m_i m_l cos (j (α_i - α_l))` for
  `V_j = ∑_i m_i (cos (j α_i), sin (j α_i))`, and `∑_{i,l} m_i m_l F(|α_i - α_l|) ≤
  ½ (∑ |m_i|)²` when all angles lie in `[0, 2π]`.
-/

namespace RicciFlow.MeanCurvatureFlow.GageCenterKernel

open MeasureTheory Filter Topology

/-! ## Bonnesen algebra and the Cauchy–Schwarz step -/

/-- **Bonnesen factorization.** For the circle radius `q = L / (2π)` and the Bonnesen defect
`D = q² - A / π`, the quadratic `B(z) = L z - A - π z²` equals `π (D - (z - q)²)`.
No hypothesis is needed; `π ≠ 0` is used to clear denominators. -/
theorem bonnesen_factor (L A z : ℝ) :
    L * z - A - Real.pi * z ^ 2 =
      Real.pi * ((L / (2 * Real.pi)) ^ 2 - A / Real.pi - (z - L / (2 * Real.pi)) ^ 2) := by
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **Pointwise Bonnesen inequality.** If the defect `D = q² - A / π` is nonnegative and
`z` lies within `√D` of `q = L / (2π)`, then `L z - A - π z² ≥ 0`. The hypothesis `D ≥ 0`
is what turns `|z - q| ≤ √D` into `(z - q)² ≤ D`. -/
theorem bonnesen_nonneg {L A z : ℝ} (hD : 0 ≤ (L / (2 * Real.pi)) ^ 2 - A / Real.pi)
    (hz : |z - L / (2 * Real.pi)| ≤ Real.sqrt ((L / (2 * Real.pi)) ^ 2 - A / Real.pi)) :
    0 ≤ L * z - A - Real.pi * z ^ 2 := by
  rw [bonnesen_factor]
  have h1 : (z - L / (2 * Real.pi)) ^ 2 ≤ (L / (2 * Real.pi)) ^ 2 - A / Real.pi := by
    have := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
    rwa [Real.sq_sqrt hD] at this
  exact mul_nonneg Real.pi_pos.le (by linarith)

/-- **Integrated Bonnesen inequality.** Let `μ` be a finite measure (arclength on the curve)
of total mass `L`, and let `p` (the support function) satisfy `∫ p dμ = 2A`. If `D ≥ 0` and
`|p - q| ≤ √D` almost everywhere, then `π ∫ p² dμ ≤ L A`. The proof integrates
`bonnesen_nonneg`: `∫ (L p - A - π p²) = 2 L A - L A - π ∫ p²`. -/
theorem integral_bonnesen_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : X → ℝ} {L A : ℝ} (hp : Integrable p μ)
    (hp2 : Integrable (fun x => p x ^ 2) μ) (hL : μ.real Set.univ = L)
    (hA : ∫ x, p x ∂μ = 2 * A) (hD : 0 ≤ (L / (2 * Real.pi)) ^ 2 - A / Real.pi)
    (hcenter : ∀ᵐ x ∂μ, |p x - L / (2 * Real.pi)| ≤
      Real.sqrt ((L / (2 * Real.pi)) ^ 2 - A / Real.pi)) :
    Real.pi * ∫ x, p x ^ 2 ∂μ ≤ L * A := by
  have hnn : 0 ≤ ∫ x, (L * p x - A - Real.pi * p x ^ 2) ∂μ :=
    integral_nonneg_of_ae (hcenter.mono fun x hx => bonnesen_nonneg hD hx)
  have e : ∫ x, (L * p x - A - Real.pi * p x ^ 2) ∂μ =
      L * ∫ x, p x ∂μ - μ.real Set.univ * A - Real.pi * ∫ x, p x ^ 2 ∂μ := by
    rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul, integral_const,
      smul_eq_mul]
    · exact hp.const_mul L
    · exact integrable_const A
    · exact (hp.const_mul L).sub (integrable_const A)
    · exact hp2.const_mul Real.pi
  rw [e, hA, hL] at hnn
  linarith

/-- **From Bonnesen to Gage.** If `L, A > 0`, `P = ∫ p² ≥ 0`, the Cauchy–Schwarz inequality
`L² ≤ P K` holds with `K = ∫ κ²`, and `π P ≤ L A` (from `integral_bonnesen_le`), then
`π L / A ≤ K`. Positivity of `L` makes `P K > 0`, hence `K > 0`, and lets one divide by `L`. -/
theorem pi_mul_div_le_of_cauchySchwarz {L A P K : ℝ} (hL : 0 < L) (hA : 0 < A) (hP : 0 ≤ P)
    (hCS : L ^ 2 ≤ P * K) (hB : Real.pi * P ≤ L * A) : Real.pi * L / A ≤ K := by
  have hK : 0 < K := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hP (not_lt.mp h)]
  rw [div_le_iff₀ hA]
  by_contra h0
  have h := not_le.mp h0
  nlinarith [mul_lt_mul_of_pos_left h hL, mul_le_mul_of_nonneg_right hB hK.le,
    mul_le_mul_of_nonneg_left hCS Real.pi_pos.le]

/-! ## The telescoping sum -/

/-- Partial fractions: `1 / (j² - 1) = ½ (1/(j - 1) - 1/(j + 1))` for `j > 1`. -/
theorem one_div_sq_sub_one {j : ℝ} (hj : 1 < j) :
    1 / (j ^ 2 - 1) = 1 / 2 * (1 / (j - 1) - 1 / (j + 1)) := by
  have h1 : j - 1 ≠ 0 := by linarith
  have h2 : j + 1 ≠ 0 := by linarith
  have h3 : j ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- `∑_{j ≥ 2} 1 / (j² - 1) = 3/4`. The sum telescopes: the partial sum up to `j = N + 1` is
`3/4 - ½ (1/(N + 1) + 1/(N + 2))`. This is the value `G(0)` of the kernel without its first
harmonic. -/
theorem hasSum_one_div_sq_sub_one :
    HasSum (fun j : ℕ => 1 / (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) (3 / 4) := by
  have hf : ∀ n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) ^ 2 - 1) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
    intro n
    push_cast
    ring
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / (((n + 2 : ℕ) : ℝ) ^ 2 - 1) =
      3 / 4 - 1 / 2 * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hf]
      push_cast
      field_simp
      ring
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (((n + 2 : ℕ) : ℝ) ^ 2 - 1) := by
    intro n
    rw [hf]
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [hpart]
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have := (tendsto_const_nhds (x := (3 / 4 : ℝ))).sub ((h1.add h2).const_mul (1 / 2))
  simpa using this

/-! ## The kernel -/

/-- The **Gage kernel** `F(d) = (1 - (π - d) sin d) / 2`, used for angles `d ∈ [0, 2π]`. -/
noncomputable def kernel (d : ℝ) : ℝ := (1 - (Real.pi - d) * Real.sin d) / 2

/-- The derivative `F'(d) = (sin d - (π - d) cos d) / 2` of the Gage kernel. -/
noncomputable def kernelDeriv (d : ℝ) : ℝ := (Real.sin d - (Real.pi - d) * Real.cos d) / 2

/-- The Gage kernel is continuous on `ℝ`. -/
theorem continuous_kernel : Continuous kernel := by
  unfold kernel
  fun_prop

/-- `F' = kernelDeriv`. -/
theorem hasDerivAt_kernel (d : ℝ) : HasDerivAt kernel (kernelDeriv d) d := by
  have h := ((((hasDerivAt_id' d).const_sub Real.pi).mul (Real.hasDerivAt_sin d)).const_sub
    1).div_const 2
  exact h.congr_deriv (by unfold kernelDeriv; ring)

/-- The kernel equation `F'' + F = ½ + cos d`, written as `F'' = ½ + cos d - F`. It holds for
every real `d`. -/
theorem hasDerivAt_kernelDeriv (d : ℝ) :
    HasDerivAt kernelDeriv (1 / 2 + Real.cos d - kernel d) d := by
  have h := ((Real.hasDerivAt_sin d).sub (((hasDerivAt_id' d).const_sub Real.pi).mul
    (Real.hasDerivAt_cos d))).div_const 2
  exact h.congr_deriv (by unfold kernel; ring)

/-- Boundary values: `F(0) = F(2π) = ½`, `F'(0) = -π/2`, `F'(2π) = π/2`. The jump
`F'(2π) - F'(0) = π` is the boundary term in the Fourier coefficients. -/
theorem kernel_boundary : kernel 0 = 1 / 2 ∧ kernel (2 * Real.pi) = 1 / 2 ∧
    kernelDeriv 0 = -(Real.pi / 2) ∧ kernelDeriv (2 * Real.pi) = Real.pi / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [kernel, kernelDeriv] <;> ring

/-- Reflection symmetry `F(2π - d) = F(d)`: both `π - d` and `sin d` change sign. -/
theorem kernel_two_pi_sub (d : ℝ) : kernel (2 * Real.pi - d) = kernel d := by
  unfold kernel
  rw [Real.sin_two_pi_sub]
  ring

/-- The mean of the kernel vanishes: `∫₀^{2π} F = 0`. An antiderivative of `F` is
`d/2 + ((π - d) cos d + sin d)/2`, which takes the value `π/2` at both ends. -/
theorem integral_kernel : ∫ d in (0 : ℝ)..2 * Real.pi, kernel d = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt
      (fun d => d / 2 + ((Real.pi - d) * Real.cos d + Real.sin d) / 2) (kernel x) x := by
    intro x _
    have h := ((hasDerivAt_id' x).div_const 2).add (((((hasDerivAt_id' x).const_sub
      Real.pi).mul (Real.hasDerivAt_cos x)).add (Real.hasDerivAt_sin x)).div_const 2)
    exact h.congr_deriv (by unfold kernel; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_kernel.intervalIntegrable _ _)]
  simp
  ring

/-- The first cosine coefficient: `∫₀^{2π} F(d) cos d = -π/4`. Since
`F cos d = cos d / 2 - (π - d) sin (2d) / 4`, an antiderivative is
`sin d / 2 + (π - d) cos (2d) / 8 + sin (2d) / 16`. -/
theorem integral_kernel_mul_cos_one :
    ∫ d in (0 : ℝ)..2 * Real.pi, kernel d * Real.cos d = -(Real.pi / 4) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt
      (fun d => Real.sin d / 2 + (Real.pi - d) * Real.cos (2 * d) / 8 + Real.sin (2 * d) / 16)
      (kernel x * Real.cos x) x := by
    intro x _
    have h := (((Real.hasDerivAt_sin x).div_const 2).add ((((hasDerivAt_id' x).const_sub
      Real.pi).mul ((hasDerivAt_id' x).const_mul 2).cos).div_const 8)).add
      (((hasDerivAt_id' x).const_mul 2).sin.div_const 16)
    refine h.congr_deriv ?_
    unfold kernel
    rw [Real.sin_two_mul, Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_kernel.mul Real.continuous_cos).intervalIntegrable _ _)]
  have c4 : Real.cos (2 * (2 * Real.pi)) = 1 := by simpa using Real.cos_nat_mul_two_pi 2
  have s4 : Real.sin (2 * (2 * Real.pi)) = 0 := by simpa using Real.sin_nat_mul_two_pi_sub 0 2
  simp [c4, s4]
  ring

/-- The higher cosine coefficients: `∫₀^{2π} F(d) cos (j d) = π / (j² - 1)` for `j ≥ 2`.
Proof: integrate the kernel equation `F'' + F = ½ + cos d` against `cos (j d)` by parts. With
`K = F' cos (j d) + j F sin (j d) - (sin (j d)/(2j) + sin ((j+1) d)/(2(j+1)) +
sin ((j-1) d)/(2(j-1)))` one has `K' = (j² - 1) F cos (j d)`, and `K(2π) - K(0) =
F'(2π) - F'(0) = π`. The hypothesis `j ≥ 2` keeps `j - 1` and `j² - 1` nonzero. -/
theorem integral_kernel_mul_cos {j : ℕ} (hj : 2 ≤ j) :
    ∫ d in (0 : ℝ)..2 * Real.pi, kernel d * Real.cos (j * d) = Real.pi / ((j : ℝ) ^ 2 - 1) := by
  have hr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h0 : (j : ℝ) ≠ 0 := by linarith
  have h1 : (j : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (j : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (j : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt
      (fun d => kernelDeriv d * Real.cos (j * d) + j * kernel d * Real.sin (j * d) -
        (Real.sin (j * d) / (2 * j) + Real.sin ((j + 1) * d) / (2 * (j + 1)) +
          Real.sin ((j - 1) * d) / (2 * (j - 1))))
      ((j ^ 2 - 1) * (kernel x * Real.cos (j * x))) x := by
    intro x _
    have hc := ((hasDerivAt_id' x).const_mul (j : ℝ)).cos
    have hs := ((hasDerivAt_id' x).const_mul (j : ℝ)).sin
    have hs1 := ((hasDerivAt_id' x).const_mul ((j : ℝ) + 1)).sin
    have hs2 := ((hasDerivAt_id' x).const_mul ((j : ℝ) - 1)).sin
    have h := (((hasDerivAt_kernelDeriv x).mul hc).add
      (((hasDerivAt_kernel x).const_mul (j : ℝ)).mul hs)).sub
      (((hs.div_const (2 * (j : ℝ))).add (hs1.div_const (2 * ((j : ℝ) + 1)))).add
        (hs2.div_const (2 * ((j : ℝ) - 1))))
    refine h.congr_deriv ?_
    have a1 : ((j : ℝ) + 1) * x = j * x + x := by ring
    have a2 : ((j : ℝ) - 1) * x = j * x - x := by ring
    rw [a1, a2, Real.cos_add, Real.cos_sub]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => ((j : ℝ) ^ 2 - 1) * (kernel x * Real.cos (j * x)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_kernel.mul (by fun_prop))).intervalIntegrable _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at key
  have hs : ∀ n : ℕ, Real.sin (n * (2 * Real.pi)) = 0 := fun n => by
    simpa using Real.sin_nat_mul_two_pi_sub 0 n
  have e0 : Real.sin (j * (2 * Real.pi)) = 0 := hs j
  have e1 : Real.sin (((j : ℝ) + 1) * (2 * Real.pi)) = 0 := by simpa using hs (j + 1)
  have e2 : Real.sin (((j : ℝ) - 1) * (2 * Real.pi)) = 0 := by
    have := hs (j - 1)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have c0 : Real.cos (j * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi j
  obtain ⟨-, -, b0, b1⟩ := kernel_boundary
  simp only [e0, e1, e2, c0, b0, b1, mul_zero, Real.sin_zero, Real.cos_zero, zero_div,
    add_zero, mul_one, sub_zero] at key
  rw [eq_div_iff h3]
  linarith

/-- The sine coefficients vanish: `∫₀^{2π} F(d) sin (j d) = 0` for every natural `j`. The
substitution `d ↦ 2π - d` fixes `F` (`kernel_two_pi_sub`) and changes the sign of
`sin (j d)`. -/
theorem integral_kernel_mul_sin (j : ℕ) :
    ∫ d in (0 : ℝ)..2 * Real.pi, kernel d * Real.sin (j * d) = 0 := by
  have key := intervalIntegral.integral_comp_sub_left
    (fun d => kernel d * Real.sin (j * d)) (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  have h2 : ∀ d, kernel (2 * Real.pi - d) * Real.sin (j * (2 * Real.pi - d)) =
      -(kernel d * Real.sin (j * d)) := by
    intro d
    rw [kernel_two_pi_sub, mul_sub, Real.sin_nat_mul_two_pi_sub]
    ring
  simp only [h2, intervalIntegral.integral_neg, sub_self, sub_zero] at key
  linarith

/-! ## The bound `|F| ≤ ½` -/

/-- Tangent line of `sin` at `π/3`: `sin d ≤ √3/2 + (d - π/3)/2` on `[0, π]`, where `sin` is
concave. -/
theorem sin_le_tangent {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ Real.pi) :
    Real.sin d ≤ Real.sqrt 3 / 2 + (d - Real.pi / 3) / 2 := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have hp3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hd : d ∈ Set.Icc 0 Real.pi := ⟨h0, h1⟩
  have hD := Real.hasDerivAt_sin (Real.pi / 3)
  rw [Real.cos_pi_div_three] at hD
  rcases lt_trichotomy d (Real.pi / 3) with h | h | h
  · have := hc.le_slope_of_hasDerivAt hd hp3 h hD
    rw [slope_def_field, Real.sin_pi_div_three, le_div_iff₀ (by linarith)] at this
    linarith
  · rw [h, Real.sin_pi_div_three]
    linarith
  · have := hc.slope_le_of_hasDerivAt hp3 hd h hD
    rw [slope_def_field, Real.sin_pi_div_three, div_le_iff₀ (by linarith)] at this
    linarith

/-- `(π - d) sin d ≤ 2` on `[0, π]`. With the tangent line, `(π - d) sin d ≤ u (c - u) / 2`
for `u = π - d` and `c = √3 + 2π/3 < 4`, and `u (c - u) ≤ c²/4 < 4`. -/
theorem pi_sub_mul_sin_le_two {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ Real.pi) :
    (Real.pi - d) * Real.sin d ≤ 2 := by
  have ht := sin_le_tangent h0 h1
  have hs3 : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hmul : (Real.pi - d) * Real.sin d ≤
      (Real.pi - d) * (Real.sqrt 3 / 2 + (d - Real.pi / 3) / 2) :=
    mul_le_mul_of_nonneg_left ht (by linarith)
  nlinarith [sq_nonneg (Real.pi - d - (Real.sqrt 3 + 2 * Real.pi / 3) / 2)]

/-- **Range of the oscillating term.** For `d ∈ [0, 2π]`, `0 ≤ (π - d) sin d ≤ 2`. On
`[0, π]` both factors are nonnegative; on `[π, 2π]` both are nonpositive. The upper bound on
`[π, 2π]` follows from the one on `[0, π]` by the reflection `d ↦ 2π - d`. -/
theorem pi_sub_mul_sin_mem {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 2 * Real.pi) :
    0 ≤ (Real.pi - d) * Real.sin d ∧ (Real.pi - d) * Real.sin d ≤ 2 := by
  rcases le_total d Real.pi with h | h
  · exact ⟨mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi h0 h),
      pi_sub_mul_sin_le_two h0 h⟩
  · have e : (Real.pi - d) * Real.sin d =
        (Real.pi - (2 * Real.pi - d)) * Real.sin (2 * Real.pi - d) := by
      rw [Real.sin_two_pi_sub]
      ring
    rw [e]
    exact ⟨mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith)), pi_sub_mul_sin_le_two (by linarith) (by linarith)⟩

/-- **The kernel bound** `|F(d)| ≤ ½` for `d ∈ [0, 2π]`: `F = (1 - t)/2` with `t ∈ [0, 2]`. -/
theorem abs_kernel_le {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 2 * Real.pi) : |kernel d| ≤ 1 / 2 := by
  obtain ⟨ha, hb⟩ := pi_sub_mul_sin_mem h0 h1
  unfold kernel
  rw [abs_le]
  constructor <;> linarith

/-! ## The quadratic-form step -/

/-- **Harmonic sums.** For weights `m_i` and angles `α_i`, the vector
`V_j = ∑_i m_i (cos (j α_i), sin (j α_i))` has
`|V_j|² = ∑_{i,l} m_i m_l cos (j (α_i - α_l))`. -/
theorem harmonic_sq_add_sq {ι : Type*} [Fintype ι] (m α : ι → ℝ) (j : ℝ) :
    (∑ i, m i * Real.cos (j * α i)) ^ 2 + (∑ i, m i * Real.sin (j * α i)) ^ 2 =
      ∑ i, ∑ l, m i * m l * Real.cos (j * (α i - α l)) := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_sub, Real.cos_sub]
  ring

/-- **Quadratic-form bound.** If a kernel `G` satisfies `|G(α_i - α_l)| ≤ ½` for all pairs,
then `∑_{i,l} m_i m_l G(α_i - α_l) ≤ ½ (∑_i |m_i|)²`. Each term is at most `½ |m_i| |m_l|`. -/
theorem quadForm_le {ι : Type*} [Fintype ι] (m α : ι → ℝ) (G : ℝ → ℝ)
    (hG : ∀ i l, |G (α i - α l)| ≤ 1 / 2) :
    ∑ i, ∑ l, m i * m l * G (α i - α l) ≤ 1 / 2 * (∑ i, |m i|) ^ 2 := by
  have hterm : ∀ i l, m i * m l * G (α i - α l) ≤ 1 / 2 * (|m i| * |m l|) := by
    intro i l
    calc m i * m l * G (α i - α l) ≤ |m i * m l * G (α i - α l)| := le_abs_self _
      _ = |m i| * |m l| * |G (α i - α l)| := by rw [abs_mul, abs_mul]
      _ ≤ |m i| * |m l| * (1 / 2) := mul_le_mul_of_nonneg_left (hG i l) (by positivity)
      _ = 1 / 2 * (|m i| * |m l|) := by ring
  calc ∑ i, ∑ l, m i * m l * G (α i - α l) ≤ ∑ i, ∑ l, 1 / 2 * (|m i| * |m l|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hterm i l
    _ = 1 / 2 * (∑ i, |m i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]

/-- **Quadratic-form bound for the Gage kernel.** If all angles lie in `[0, 2π]`, then
`∑_{i,l} m_i m_l F(|α_i - α_l|) ≤ ½ (∑_i |m_i|)²`. The differences `|α_i - α_l|` lie in
`[0, 2π]`, where `abs_kernel_le` applies. (On the circle, `F(|t|)` is the `2π`-periodic even
extension of `F`, by `kernel_two_pi_sub`; that identification is not used here.) -/
theorem quadForm_kernel_le {ι : Type*} [Fintype ι] (m α : ι → ℝ)
    (hα : ∀ i, α i ∈ Set.Icc 0 (2 * Real.pi)) :
    ∑ i, ∑ l, m i * m l * kernel |α i - α l| ≤ 1 / 2 * (∑ i, |m i|) ^ 2 :=
  quadForm_le m α (fun t => kernel |t|) fun i l => abs_kernel_le (abs_nonneg _)
    (abs_sub_le_iff.mpr ⟨by linarith [(hα i).2, (hα l).1], by linarith [(hα i).1, (hα l).2]⟩)

end RicciFlow.MeanCurvatureFlow.GageCenterKernel
