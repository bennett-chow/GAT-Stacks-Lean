/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # One-variable steps of two-sided area growth on a surface

Source: DG Stacks, geometric analysis, harmonic functions, "Two-sided area growth on a surface"
(`threetheorems/geometric-analysis/harmonic-functions/surface-area.html`, items `#theorem`,
`#ratio`, `#chord`, `#product-test`, `#bound`, `#product`).

On a complete surface with Gaussian curvature `K ≥ -a²` (`a > 0`), let `Σ` be a closed curve of
length `L` that separates the surface into two sides, and let `A₊(R)`, `A₋(R)` be the areas of
the parts of the `R`-tube about `Σ` on the two sides, `A = A₊ + A₋`. The page compares `A`
with the hyperbolic cylinder, whose circumference at distance `t` from the middle circle is
`L cosh(at)`, and whose one-sided area is `L S(R)` with

  `S(R) = sinh(aR) / a`.

This file proves only the one-variable steps of that comparison. The geometry (the weak
inequality `A'' ≤ a² A` through the cut locus, Gauss–Bonnet, rigidity) is **not proved here**.

* Model (`#theorem`). `S 0 = 0`; for `a ≠ 0`, `S' = cosh(a ·)`, `(cosh(a ·))' = a² S`, so
  `S'' = a² S`, and `∫₀ᴿ L cosh(at) dt = L S(R)`; for `a > 0`, `S R > 0` when `R > 0` and
  `S R → ∞` as `R → ∞`.
* Wronskian (`#ratio`). If `A'' ≤ a² A` then `W = S A' - S' A` has `W' = S (A'' - a² A)`.
  If also `A 0 = 0`, then `W ≤ 0` on `[0, b]`, and since `(A / S)' = W / S²`, the ratio
  `A / S` is antitone on `(0, b]` (and on `(0, ∞)` when the hypotheses hold for all `t ≥ 0`).
  This is the smooth case of the page's statement that `q = A / (2 L S)` is nonincreasing.
* Comparison (`#chord`, "Why is the weak inequality enough?", in `#ratio`). The solution `Y` of
  `Y'' = a² Y` with `Y u = y_u`, `Y v = y_v` is
  `Y t = S(v - t)/S(v - u) · y_u + S(t - u)/S(v - u) · y_v`. If `f` is twice differentiable
  on `[u, v]` with `f'' ≤ a² f` on `(u, v)`, then `f ≥ Y` on `[u, v]` for the endpoint values
  of `f`. Here we prove this by applying the Wronskian monotonicity to `f - Y` shifted to
  start at `u`, instead of the page's minimum-principle argument; the page's mollification
  step for a merely weak inequality is **not proved here**.
* Product test (`#product-test`, `#bound`). For `x₊, x₋ ≥ 0` with `q = (x₊ + x₋)/2`,
  `√(x₊ x₋) ≤ q` and `(x₊ - x₋)² = 4 (q² - x₊ x₋)`. Along any filter, if `q ≤ 1` and
  `√(x₊ x₋) → 1`, then `x₊ → 1` and `x₋ → 1`. If one area stays bounded by `B` and the other is
  at most `2 L S(R)` with `R → ∞`, then `√(A₊ A₋) / (L S(R)) → 0`.
-/

namespace RicciFlow.Geometry.Surface.TwoSidedAreaRatio

/-- The model one-sided area `S a R = sinh(aR) / a` of the hyperbolic cylinder of curvature
`-a²` per unit length of the middle circle. For `a ≠ 0` it solves `S'' = a² S`, `S 0 = 0`,
`S' 0 = 1`. (At `a = 0` Lean's `x / 0 = 0` makes it identically zero; every derivative
statement below that needs the true model assumes `a ≠ 0` or `0 < a`.) -/
noncomputable def S (a R : ℝ) : ℝ := Real.sinh (a * R) / a

/-- The model area vanishes at radius zero. -/
theorem S_zero (a : ℝ) : S a 0 = 0 := by simp [S]

/-- For `a > 0` the model area is positive at every positive radius. -/
theorem S_pos {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : 0 < S a R :=
  div_pos (Real.sinh_pos_iff.mpr (mul_pos ha hR)) ha

/-- The derivative of the model area is the model circumference per unit length:
`S'(R) = cosh(aR)`, for `a ≠ 0`. -/
theorem hasDerivAt_S {a : ℝ} (ha : a ≠ 0) (R : ℝ) :
    HasDerivAt (S a) (Real.cosh (a * R)) R := by
  have h := (((hasDerivAt_id' R).const_mul a).sinh).div_const a
  refine h.congr_deriv ?_
  rw [mul_one, mul_div_assoc, div_self ha, mul_one]

/-- The derivative of the model circumference `cosh(a t)` is `a² S`. Together with
`hasDerivAt_S` this is `S'' = a² S`. It holds for every real `a` (both sides vanish at
`a = 0`). -/
theorem hasDerivAt_cosh_mul (a R : ℝ) :
    HasDerivAt (fun t => Real.cosh (a * t)) (a ^ 2 * S a R) R := by
  have h := ((hasDerivAt_id' R).const_mul a).cosh
  refine h.congr_deriv ?_
  unfold S
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp

/-- The area of one side of the model tube: integrating the model circumference
`L cosh(a t)` from `0` to `R` gives `L S(R)`, for `a ≠ 0` and every real `L`, `R`. -/
theorem integral_mul_cosh {a : ℝ} (ha : a ≠ 0) (L R : ℝ) :
    (∫ t in (0 : ℝ)..R, L * Real.cosh (a * t)) = L * S a R := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => L * S a t)
    (fun x _ => (hasDerivAt_S ha x).const_mul L)
    ((by fun_prop : Continuous fun t => L * Real.cosh (a * t)).intervalIntegrable 0 R)]
  simp [S_zero]

/-- For `a > 0` the model area tends to infinity: `S a R ≥ R` for `R ≥ 0`, since
`sinh x ≥ x` for `x ≥ 0`. -/
theorem tendsto_S_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (S a) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop 0] with R hR
  rw [id, S, le_div_iff₀ ha, mul_comm R a]
  exact Real.self_le_sinh_iff.mpr (mul_nonneg ha.le hR)

/-- The Wronskian identity. Let `a ≠ 0`. If `A` has derivative `A' t` at `t` and `A'` has
derivative `A'' t` at `t`, then the Wronskian `W = S A' - S' A` of `A` against the model `S`
(with `S' = cosh(a ·)`) has
`W'(t) = S(t) (A''(t) - a² A(t))`. The terms `S' A'` cancel, and `S'' = a² S` produces the
`- a² S A` term. -/
theorem hasDerivAt_wronskian {a : ℝ} (ha : a ≠ 0) {A A' A'' : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (A' t) t) (hA' : HasDerivAt A' (A'' t) t) :
    HasDerivAt (fun s => S a s * A' s - Real.cosh (a * s) * A s)
      (S a t * (A'' t - a ^ 2 * A t)) t := by
  have h := ((hasDerivAt_S ha t).mul hA').sub ((hasDerivAt_cosh_mul a t).mul hA)
  refine h.congr_deriv ?_
  ring

/-- The Wronskian is nonpositive. Let `a > 0` and let `A` be twice differentiable at every
point of `[0, b]` (derivatives `A'`, `A''`) with `A 0 = 0` and the area comparison
`A'' ≤ a² A` on `(0, b)`. Then `S A' - cosh(a ·) A ≤ 0` on `[0, b]`.
Proof: the derivative `S (A'' - a² A)` is `≤ 0` on `(0, b)` because `S > 0` there and
`A'' - a² A ≤ 0`; so the Wronskian is antitone on `[0, b]`, and its value at `0` is
`S 0 A'(0) - A 0 = 0` (here `A 0 = 0` is used). -/
theorem wronskian_nonpos {a b : ℝ} (ha : 0 < a) {A A' A'' : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ t ∈ Set.Icc 0 b, HasDerivAt A (A' t) t)
    (hA' : ∀ t ∈ Set.Icc 0 b, HasDerivAt A' (A'' t) t)
    (hle : ∀ t ∈ Set.Ioo 0 b, A'' t ≤ a ^ 2 * A t) :
    ∀ t ∈ Set.Icc 0 b, S a t * A' t - Real.cosh (a * t) * A t ≤ 0 := by
  have hW : AntitoneOn (fun s => S a s * A' s - Real.cosh (a * s) * A s) (Set.Icc 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (fun s hs => (hasDerivAt_wronskian ha.ne' (hA s hs) (hA' s hs)).continuousAt
        |>.continuousWithinAt) (f' := fun s => S a s * (A'' s - a ^ 2 * A s)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs ⊢
      exact (hasDerivAt_wronskian ha.ne' (hA s (Set.Ioo_subset_Icc_self hs))
        (hA' s (Set.Ioo_subset_Icc_self hs))).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (S_pos ha hs.1).le (sub_nonpos.mpr (hle s hs))
  intro t ht
  have h := hW (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa [S_zero, hA0] using h

/-- Smooth monotonicity of the area ratio on an interval. Under the hypotheses of
`wronskian_nonpos` (`a > 0`, `A` twice differentiable on `[0, b]`, `A 0 = 0`,
`A'' ≤ a² A` on `(0, b)`), the ratio `A / S` is antitone on `(0, b]`.
Proof: on `(0, b)`, `(A / S)' = (A' S - A cosh(a ·)) / S²`, whose numerator is the
Wronskian, `≤ 0` by `wronskian_nonpos`; continuity on `(0, b]` uses `S > 0` there. -/
theorem antitoneOn_ratio_Ioc {a b : ℝ} (ha : 0 < a) {A A' A'' : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ t ∈ Set.Icc 0 b, HasDerivAt A (A' t) t)
    (hA' : ∀ t ∈ Set.Icc 0 b, HasDerivAt A' (A'' t) t)
    (hle : ∀ t ∈ Set.Ioo 0 b, A'' t ≤ a ^ 2 * A t) :
    AntitoneOn (fun R => A R / S a R) (Set.Ioc 0 b) := by
  have hd : ∀ s ∈ Set.Ioc 0 b, HasDerivAt (fun R => A R / S a R)
      ((A' s * S a s - A s * Real.cosh (a * s)) / S a s ^ 2) s := fun s hs =>
    (hA s ⟨hs.1.le, hs.2⟩).div (hasDerivAt_S ha.ne' s) (S_pos ha hs.1).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 b)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (f' := fun s => (A' s * S a s - A s * Real.cosh (a * s)) / S a s ^ 2) ?_ ?_
  · intro s hs
    rw [interior_Ioc] at hs ⊢
    exact (hd s (Set.Ioo_subset_Ioc_self hs)).hasDerivWithinAt
  · intro s hs
    rw [interior_Ioc] at hs
    have hW := wronskian_nonpos ha hA0 hA hA' hle s (Set.Ioo_subset_Icc_self hs)
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    linarith [mul_comm (A' s) (S a s), mul_comm (A s) (Real.cosh (a * s))]

/-- Smooth monotonicity of the area ratio (`#ratio`). If `a > 0`, `A` is twice differentiable
at every `t ≥ 0`, `A 0 = 0`, and `A'' ≤ a² A` for `t > 0`, then `A / S` is antitone on
`(0, ∞)`. With `A` the two-sided tube area this is the smooth case of "`q = A / (2 L S)` is
nonincreasing"; the factor `2 L` is a positive constant and is omitted. -/
theorem antitoneOn_ratio {a : ℝ} (ha : 0 < a) {A A' A'' : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (A' t) t)
    (hA' : ∀ t, 0 ≤ t → HasDerivAt A' (A'' t) t)
    (hle : ∀ t, 0 < t → A'' t ≤ a ^ 2 * A t) :
    AntitoneOn (fun R => A R / S a R) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact antitoneOn_ratio_Ioc (b := y) ha hA0 (fun t ht => hA t ht.1) (fun t ht => hA' t ht.1)
    (fun t ht => hle t ht.1) ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy

/-- The solution of `Y'' = a² Y` on `[u, v]` with `Y u = yu`, `Y v = yv`:
`Y t = S(v - t)/S(v - u) · yu + S(t - u)/S(v - u) · yv`. (The endpoint values need
`S(v - u) ≠ 0`, e.g. `a > 0` and `u < v`.) -/
noncomputable def interp (a u v yu yv t : ℝ) : ℝ :=
  S a (v - t) / S a (v - u) * yu + S a (t - u) / S a (v - u) * yv

/-- The derivative of `interp`:
`Y' t = -cosh(a(v - t))/S(v - u) · yu + cosh(a(t - u))/S(v - u) · yv`. -/
noncomputable def interpDeriv (a u v yu yv t : ℝ) : ℝ :=
  -Real.cosh (a * (v - t)) / S a (v - u) * yu + Real.cosh (a * (t - u)) / S a (v - u) * yv

/-- The interpolant takes the value `yu` at the left endpoint (`a > 0`, `u < v`). -/
theorem interp_left {a u v : ℝ} (ha : 0 < a) (huv : u < v) (yu yv : ℝ) :
    interp a u v yu yv u = yu := by
  have h : S a (v - u) ≠ 0 := (S_pos ha (sub_pos.mpr huv)).ne'
  simp [interp, S_zero, h]

/-- The interpolant takes the value `yv` at the right endpoint (`a > 0`, `u < v`). -/
theorem interp_right {a u v : ℝ} (ha : 0 < a) (huv : u < v) (yu yv : ℝ) :
    interp a u v yu yv v = yv := by
  have h : S a (v - u) ≠ 0 := (S_pos ha (sub_pos.mpr huv)).ne'
  simp [interp, S_zero, h]

/-- `interpDeriv` is the derivative of `interp`, for every real `a` (at `a = 0` both are
identically zero because of Lean's division by zero). -/
theorem hasDerivAt_interp (a u v yu yv t : ℝ) :
    HasDerivAt (interp a u v yu yv) (interpDeriv a u v yu yv t) t := by
  have h1 := ((((hasDerivAt_id' t).const_sub v).const_mul a).sinh.div_const a).div_const
    (S a (v - u)) |>.mul_const yu
  have h2 := ((((hasDerivAt_id' t).sub_const u).const_mul a).sinh.div_const a).div_const
    (S a (v - u)) |>.mul_const yv
  refine (h1.add h2).congr_deriv ?_
  unfold interpDeriv
  rcases eq_or_ne a 0 with rfl | ha
  · simp [S]
  · field_simp

/-- The interpolant solves `Y'' = a² Y`: the derivative of `interpDeriv` is `a² · interp`,
for every real `a`. -/
theorem hasDerivAt_interpDeriv (a u v yu yv t : ℝ) :
    HasDerivAt (interpDeriv a u v yu yv) (a ^ 2 * interp a u v yu yv t) t := by
  have h1 := (((((hasDerivAt_id' t).const_sub v).const_mul a).cosh.neg).div_const
    (S a (v - u))).mul_const yu
  have h2 := (((((hasDerivAt_id' t).sub_const u).const_mul a).cosh).div_const
    (S a (v - u))).mul_const yv
  refine (h1.add h2).congr_deriv ?_
  unfold interp S
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp

/-- Comparison with the model solution (`#chord` in `#ratio`).
Let `a > 0`, `u < v`, and let `f` be twice differentiable at every point of `[u, v]`
(derivatives `f'`, `f''`) with `f'' ≤ a² f` on `(u, v)`. Then on `[u, v]`, `f` lies above the
solution of `Y'' = a² Y` with the same endpoint values:
`S(v - t)/S(v - u) · f u + S(t - u)/S(v - u) · f v ≤ f t`.
Proof: `g(s) = f(u + s) - Y(u + s)` has `g 0 = 0` and `g'' ≤ a² g` on `(0, v - u)`, since
`Y'' = a² Y`; by `antitoneOn_ratio_Ioc`, `g / S` is antitone on `(0, v - u]`, and
`g(v - u) = 0`, so `g ≥ 0`. (The page argues by a minimum principle instead.) -/
theorem interp_le {a u v : ℝ} (ha : 0 < a) (huv : u < v) {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc u v, HasDerivAt f' (f'' t) t)
    (hle : ∀ t ∈ Set.Ioo u v, f'' t ≤ a ^ 2 * f t) :
    ∀ t ∈ Set.Icc u v,
      S a (v - t) / S a (v - u) * f u + S a (t - u) / S a (v - u) * f v ≤ f t := by
  have hmem : ∀ s ∈ Set.Icc 0 (v - u), u + s ∈ Set.Icc u v := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0 : f (u + 0) - interp a u v (f u) (f v) (u + 0) = 0 := by
    rw [add_zero, interp_left ha huv, sub_self]
  have h1 : ∀ s ∈ Set.Icc 0 (v - u), HasDerivAt
      (fun s => f (u + s) - interp a u v (f u) (f v) (u + s))
      (f' (u + s) - interpDeriv a u v (f u) (f v) (u + s)) s := fun s hs =>
    (HasDerivAt.comp_const_add u s (hf _ (hmem s hs))).sub
      (HasDerivAt.comp_const_add u s (hasDerivAt_interp a u v (f u) (f v) (u + s)))
  have h2 : ∀ s ∈ Set.Icc 0 (v - u), HasDerivAt
      (fun s => f' (u + s) - interpDeriv a u v (f u) (f v) (u + s))
      (f'' (u + s) - a ^ 2 * interp a u v (f u) (f v) (u + s)) s := fun s hs =>
    (HasDerivAt.comp_const_add u s (hf' _ (hmem s hs))).sub
      (HasDerivAt.comp_const_add u s (hasDerivAt_interpDeriv a u v (f u) (f v) (u + s)))
  have h3 : ∀ s ∈ Set.Ioo 0 (v - u),
      f'' (u + s) - a ^ 2 * interp a u v (f u) (f v) (u + s) ≤
        a ^ 2 * (f (u + s) - interp a u v (f u) (f v) (u + s)) := by
    intro s hs
    have := hle (u + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [mul_sub]
    linarith
  have key := antitoneOn_ratio_Ioc ha h0 h1 h2 h3
  intro t ht
  change interp a u v (f u) (f v) t ≤ f t
  rcases eq_or_lt_of_le ht.1 with rfl | htu
  · rw [interp_left ha huv]
  have hs : t - u ∈ Set.Ioc 0 (v - u) := ⟨sub_pos.mpr htu, by linarith [ht.2]⟩
  have hv : v - u ∈ Set.Ioc 0 (v - u) := ⟨sub_pos.mpr huv, le_rfl⟩
  have h := key hs hv (by linarith [ht.2])
  have e1 : u + (v - u) = v := by ring
  have e2 : u + (t - u) = t := by ring
  simp only [e1, e2, interp_right ha huv, sub_self, zero_div] at h
  have h' := (le_div_iff₀ (S_pos ha (sub_pos.mpr htu))).mp h
  linarith

/-- The arithmetic–geometric mean inequality used in the product test (`#product-test`):
for `x₊, x₋ ≥ 0`, `√(x₊ x₋) ≤ (x₊ + x₋) / 2`. -/
theorem sqrt_mul_le_half_add {xp xm : ℝ} (hp : 0 ≤ xp) (hm : 0 ≤ xm) :
    Real.sqrt (xp * xm) ≤ (xp + xm) / 2 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (xp - xm)]

/-- The identity of the product test: with `q = (x₊ + x₋) / 2`,
`(x₊ - x₋)² = 4 (q² - x₊ x₋)`. -/
theorem sub_sq_eq_four_mul (xp xm : ℝ) :
    (xp - xm) ^ 2 = 4 * (((xp + xm) / 2) ^ 2 - xp * xm) := by
  ring

/-- The product test (`#product-test`). Along any filter, if `x₊, x₋ ≥ 0`,
`q = (x₊ + x₋)/2 ≤ 1` and `√(x₊ x₋) → 1`, then `x₊ → 1` and `x₋ → 1`.
Proof: `√(x₊ x₋) ≤ q ≤ 1` squeezes `q → 1`; then `(x₊ - x₋)² = 4 (q² - x₊ x₋) → 0`,
so `x₊ - x₋ → 0`, and `x± = q ± (x₊ - x₋)/2`. On the page, `x± = A±(R)/(L S(R))` and the
bound `q ≤ 1` is the area comparison, which is **not proved here**. -/
theorem tendsto_one_of_sqrt_mul {ι : Type*} {l : Filter ι} {xp xm : ι → ℝ}
    (hp : ∀ n, 0 ≤ xp n) (hm : ∀ n, 0 ≤ xm n) (hq : ∀ n, (xp n + xm n) / 2 ≤ 1)
    (hlim : Filter.Tendsto (fun n => Real.sqrt (xp n * xm n)) l (nhds 1)) :
    Filter.Tendsto xp l (nhds 1) ∧ Filter.Tendsto xm l (nhds 1) := by
  have hq' : Filter.Tendsto (fun n => (xp n + xm n) / 2) l (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun n => sqrt_mul_le_half_add (hp n) (hm n)) hq
  have e : ∀ n, 4 * (((xp n + xm n) / 2) ^ 2 - Real.sqrt (xp n * xm n) ^ 2) =
      (xp n - xm n) ^ 2 := by
    intro n
    rw [Real.sq_sqrt (mul_nonneg (hp n) (hm n))]
    exact (sub_sq_eq_four_mul _ _).symm
  have hd2 : Filter.Tendsto (fun n => (xp n - xm n) ^ 2) l (nhds 0) := by
    have h := (tendsto_const_nhds (f := l) (x := (4 : ℝ))).mul ((hq'.pow 2).sub (hlim.pow 2))
    rw [show (4 : ℝ) * (1 ^ 2 - 1 ^ 2) = 0 by norm_num] at h
    exact h.congr e
  have habs : Filter.Tendsto (fun n => |xp n - xm n|) l (nhds 0) := by
    have h := hd2.sqrt
    rw [Real.sqrt_zero] at h
    exact h.congr fun n => Real.sqrt_sq_eq_abs _
  have hd : Filter.Tendsto (fun n => xp n - xm n) l (nhds 0) := by
    have hneg := habs.neg
    rw [neg_zero] at hneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg habs (fun n => neg_abs_le _)
      (fun n => le_abs_self _)
  have h1 := hq'.add (hd.div_const 2)
  have h2 := hq'.sub (hd.div_const 2)
  rw [zero_div, add_zero] at h1
  rw [zero_div, sub_zero] at h2
  exact ⟨h1.congr fun n => by ring, h2.congr fun n => by ring⟩

/-- The bounded-side case of the two-number test (`#theorem`, the paragraph after `#product`).
Let `a > 0`, `L > 0` and `R → ∞` along a filter. If `0 ≤ A₊ ≤ B` and `0 ≤ A₋ ≤ 2 L S(R)`, then
`√(A₊ A₋) / (L S(R)) → 0`.
Proof: once `L S(R) > 0`, `A₊ A₋ ≤ 2 B L S(R)`, so the ratio is at most
`√(2 B / (L S(R)))`, which tends to `0` because `S(R) → ∞`. -/
theorem tendsto_sqrt_mul_div_zero {a L B : ℝ} (ha : 0 < a) (hL : 0 < L) {ι : Type*}
    {l : Filter ι} {R Ap Am : ι → ℝ} (hR : Filter.Tendsto R l Filter.atTop)
    (hAp0 : ∀ n, 0 ≤ Ap n) (hApB : ∀ n, Ap n ≤ B) (hAm0 : ∀ n, 0 ≤ Am n)
    (hAm : ∀ n, Am n ≤ 2 * L * S a (R n)) :
    Filter.Tendsto (fun n => Real.sqrt (Ap n * Am n) / (L * S a (R n))) l (nhds 0) := by
  have key : ∀ n, 0 < L * S a (R n) →
      Real.sqrt (Ap n * Am n) / (L * S a (R n)) ≤ Real.sqrt (2 * B / (L * S a (R n))) := by
    intro n hx
    have hB : 0 ≤ B := (hAp0 n).trans (hApB n)
    have hAm' : Am n ≤ 2 * (L * S a (R n)) := by linarith [hAm n, mul_assoc 2 L (S a (R n))]
    have hP : Ap n * Am n ≤ B * (2 * (L * S a (R n))) :=
      mul_le_mul (hApB n) hAm' (hAm0 n) hB
    rw [Real.le_sqrt (div_nonneg (Real.sqrt_nonneg _) hx.le)
      (div_nonneg (by linarith) hx.le), div_pow,
      Real.sq_sqrt (mul_nonneg (hAp0 n) (hAm0 n)), div_le_div_iff₀ (pow_pos hx 2) hx]
    nlinarith
  have hx : Filter.Tendsto (fun n => L * S a (R n)) l Filter.atTop :=
    ((tendsto_S_atTop ha).comp hR).const_mul_atTop hL
  have hup : Filter.Tendsto (fun n => Real.sqrt (2 * B / (L * S a (R n)))) l (nhds 0) := by
    have h := (hx.const_div_atTop (2 * B)).sqrt
    rwa [Real.sqrt_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hx.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Real.sqrt_nonneg _) hn.le
  · filter_upwards [hx.eventually_gt_atTop 0] with n hn
    exact key n hn

end RicciFlow.Geometry.Surface.TwoSidedAreaRatio
