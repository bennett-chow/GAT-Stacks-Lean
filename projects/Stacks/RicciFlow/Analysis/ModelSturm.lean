/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The model functions `S_k`, `C_k` and scalar Sturm comparison

Source: `threetheorems/riemannian-geometry/foundations/model-spaces/#lean-functions` (Lean
section) and `threetheorems/riemannian-geometry/foundations/rauch/#models` ("Upper and lower
bounds by model spaces").

**Model functions.** For a real number `k` (the constant sectional curvature of the model
space) let `S_k` be the solution of `S'' + k S = 0`, `S(0) = 0`, `S'(0) = 1`:
* `S_k(t) = sin(√k t)/√k` if `k > 0`,
* `S_k(t) = t` if `k = 0`,
* `S_k(t) = sinh(√(-k) t)/√(-k)` if `k < 0`,

and let `C_k = S_k'`, which is `cos(√k t)`, `1`, `cosh(√(-k) t)` in the three cases.
We define both by this case split, so each value is a closed formula. The uniform facts are
then proved once per case: `S_k' = C_k`, `C_k' = -k S_k` (hence `S_k'' + k S_k = 0`),
`S_k(0) = 0`, `C_k(0) = 1` and the energy identity `C_k² + k S_k² = 1`. The first positive zero
of `S_k` is `r_k = π/√k` when `k > 0`; there is none when `k ≤ 0`. So `S_k > 0` on `(0, r_k)`,
and `S_k(t)/t → 1` as `t → 0⁺`.

**Sturm comparison.** Let `b ≤ r_k` (that is, `√k b ≤ π` when `k > 0`). Let `f` be
continuous on `[0,b]`, with `f(0) = 0`, right derivative `1` at `0`, and first and second
derivatives `f'`, `f''` on `(0,b)`. The decisive quantity is the Wronskian
`W = f' S_k - f C_k`. By `C_k' = -k S_k`,
`W' = f'' S_k + f' C_k - f' C_k + k f S_k = (f'' + k f) S_k`.
* (lower form) If `f'' + k f ≥ 0` on `(0,b)`, then `W` is nondecreasing, `W ≥ 0`, so `f/S_k`
  (whose derivative is `W/S_k²`) is nondecreasing on `(0,b)`, and `f ≥ S_k` on `[0,b]`.
* (upper form) If `f'' + k f ≤ 0` on `(0,b)`, then `f/S_k` is nonincreasing and `f ≤ S_k`
  on `[0,b]`.

No sign of `f` is assumed. The sign of `W` near `0` comes only from `f(0) = 0`: for
`t₀ ∈ (0,b)` and `w = W(t₀)`, the function `(f + w C_k)/S_k` has derivative `(W - w)/S_k²`
(by the energy identity), which is `≤ 0` on `(0,t₀)` in the lower form. Hence
`f + w C_k ≥ c S_k` on `(0,t₀]` for a constant `c`, and letting `t → 0⁺` gives `w ≥ 0`.
The normalization `f'(0⁺) = 1` enters only through the limit `f/S_k → 1` at `0⁺`.
The upper form follows from the lower form applied to `2 S_k - f`.

**Geometric scope.** Let `J` be a normal Jacobi field along a unit-speed geodesic `γ` with
`f = |J| > 0`, and write `J = f U` with `|U| = 1`. Then
`f'' + k f = (k - K(γ', U) + |D_t U|²) f`, where `K` is sectional curvature. So the lower form
applies when `K ≤ k`. A lower curvature bound `K ≥ k` alone does not give `f'' + k f ≤ 0`,
because of the term `|D_t U|²`. The upper Rauch bound in the source passage still needs index
comparison and the absence of conjugate points; it is not a consequence of this file.
-/

open Filter Topology Set

namespace RicciFlow.Analysis.ModelSturm

/-- The model function `S_k(t)`: the solution of `S'' + k S = 0`, `S(0) = 0`, `S'(0) = 1`.
It equals `sin(√k t)/√k` for `k > 0`, `t` for `k = 0` and `sinh(√(-k) t)/√(-k)` for `k < 0`.
In the model space of constant curvature `k`, take a unit-speed geodesic and a normal Jacobi
field `J` along it with `J(0) = 0` and `|J'(0)| = 1`. If `E` is the parallel translate of
`J'(0)`, then `J(t) = S_k(t) E(t)`, so `|J(t)| = |S_k(t)|`. This equals `S_k(t)` only where
`S_k(t) ≥ 0`: for all `t ≥ 0` when `k ≤ 0`, and on `[0, π/√k]` when `k > 0`. For example
`S_1(3π/2) = -1`. -/
noncomputable def S (k t : ℝ) : ℝ :=
  if 0 < k then Real.sin (√k * t) / √k
  else if k = 0 then t
  else Real.sinh (√(-k) * t) / √(-k)

/-- The model function `C_k = S_k'`: `cos(√k t)` for `k > 0`, `1` for `k = 0` and
`cosh(√(-k) t)` for `k < 0`. -/
noncomputable def C (k t : ℝ) : ℝ :=
  if 0 < k then Real.cos (√k * t)
  else if k = 0 then 1
  else Real.cosh (√(-k) * t)

/-- The formula for `S_k` when `k > 0`. -/
lemma S_of_pos {k : ℝ} (hk : 0 < k) : S k = fun t => Real.sin (√k * t) / √k := by
  funext t; simp [S, hk]

/-- The formula for `S_k` when `k = 0`: `S_0(t) = t`. -/
lemma S_of_eq_zero : S 0 = fun t => t := by
  funext t; simp [S]

/-- The formula for `S_k` when `k < 0`. -/
lemma S_of_neg {k : ℝ} (hk : k < 0) : S k = fun t => Real.sinh (√(-k) * t) / √(-k) := by
  funext t; simp [S, hk.ne, not_lt.2 hk.le]

/-- The formula for `C_k` when `k > 0`. -/
lemma C_of_pos {k : ℝ} (hk : 0 < k) : C k = fun t => Real.cos (√k * t) := by
  funext t; simp [C, hk]

/-- The formula for `C_k` when `k = 0`: `C_0 = 1`. -/
lemma C_of_eq_zero : C 0 = fun _ => 1 := by
  funext t; simp [C]

/-- The formula for `C_k` when `k < 0`. -/
lemma C_of_neg {k : ℝ} (hk : k < 0) : C k = fun t => Real.cosh (√(-k) * t) := by
  funext t; simp [C, hk.ne, not_lt.2 hk.le]

private lemma hasDerivAt_const_mul_self (a t : ℝ) : HasDerivAt (fun x => a * x) a t := by
  simpa using (hasDerivAt_id' (x := t)).const_mul a

/-- `S_k' = C_k` at every point. -/
lemma hasDerivAt_S (k t : ℝ) : HasDerivAt (S k) (C k t) t := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [S_of_neg hk, C_of_neg hk]
    have hs : √(-k) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hk)).ne'
    have h := ((hasDerivAt_const_mul_self √(-k) t).sinh).div_const √(-k)
    convert h using 1
    field_simp
  · rw [S_of_eq_zero, C_of_eq_zero]
    exact hasDerivAt_id t
  · rw [S_of_pos hk, C_of_pos hk]
    have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have h := ((hasDerivAt_const_mul_self √k t).sin).div_const √k
    convert h using 1
    field_simp

/-- `C_k' = -k S_k` at every point. Together with `S_k' = C_k` this is `S_k'' + k S_k = 0`. -/
lemma hasDerivAt_C (k t : ℝ) : HasDerivAt (C k) (-(k * S k t)) t := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [S_of_neg hk, C_of_neg hk]
    have hs : √(-k) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hk)).ne'
    have hsq : √(-k) ^ 2 = -k := Real.sq_sqrt (neg_nonneg.2 hk.le)
    have h := (hasDerivAt_const_mul_self √(-k) t).cosh
    convert h using 1
    field_simp
    linear_combination (-Real.sinh (√(-k) * t)) * hsq
  · rw [S_of_eq_zero, C_of_eq_zero]
    simpa using hasDerivAt_const t (1 : ℝ)
  · rw [S_of_pos hk, C_of_pos hk]
    have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have hsq : √k ^ 2 = k := Real.sq_sqrt hk.le
    have h := (hasDerivAt_const_mul_self √k t).cos
    convert h using 1
    field_simp
    linear_combination Real.sin (√k * t) * hsq

/-- `S_k(0) = 0`. -/
lemma S_zero (k : ℝ) : S k 0 = 0 := by
  simp [S]

/-- `C_k(0) = 1`. -/
lemma C_zero (k : ℝ) : C k 0 = 1 := by
  simp [C]

/-- The energy identity `C_k² + k S_k² = 1` (it is `cos² + sin² = 1`, `1 = 1`, or
`cosh² - sinh² = 1`). -/
lemma C_sq_add_mul_S_sq (k t : ℝ) : C k t ^ 2 + k * S k t ^ 2 = 1 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [S_of_neg hk, C_of_neg hk]
    have hs : √(-k) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hk)).ne'
    have hsq : √(-k) ^ 2 = -k := Real.sq_sqrt (neg_nonneg.2 hk.le)
    have h := Real.cosh_sq_sub_sinh_sq (√(-k) * t)
    field_simp
    rw [hsq]; linear_combination (-k) * h
  · simp [C_of_eq_zero]
  · rw [S_of_pos hk, C_of_pos hk]
    have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have hsq : √k ^ 2 = k := Real.sq_sqrt hk.le
    have h := Real.sin_sq_add_cos_sq (√k * t)
    field_simp
    rw [hsq]; linear_combination k * h

/-- `S_k` is continuous (it is differentiable everywhere). -/
lemma continuous_S (k : ℝ) : Continuous (S k) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_S k t).continuousAt

/-- `deriv S_k = C_k` as functions. -/
lemma deriv_S (k : ℝ) : deriv (S k) = C k :=
  funext fun t => (hasDerivAt_S k t).deriv

/-- The defining properties of the model functions, uniformly in `k`:
`S_k' = C_k`, `C_k' = -k S_k`, `S_k'' + k S_k = 0`, `S_k(0) = 0`, `C_k(0) = S_k'(0) = 1`
and the energy identity `C_k² + k S_k² = 1`. -/
theorem model_spec (k : ℝ) :
    (∀ t : ℝ, HasDerivAt (S k) (C k t) t) ∧
    (∀ t : ℝ, HasDerivAt (C k) (-(k * S k t)) t) ∧
    (∀ t : ℝ, deriv (deriv (S k)) t + k * S k t = 0) ∧
    S k 0 = 0 ∧ C k 0 = 1 ∧ deriv (S k) 0 = 1 ∧
    (∀ t : ℝ, C k t ^ 2 + k * S k t ^ 2 = 1) := by
  refine ⟨hasDerivAt_S k, hasDerivAt_C k, fun t => ?_, S_zero k, C_zero k, ?_,
    C_sq_add_mul_S_sq k⟩
  · rw [deriv_S, (hasDerivAt_C k t).deriv]; ring
  · rw [deriv_S, C_zero]

/-- Positivity of `S_k` before its first zero: `S_k(t) > 0` for `t > 0`, provided
`√k t < π` when `k > 0` (that is, `t < r_k = π/√k`). No upper bound on `t` is needed when
`k ≤ 0`. -/
theorem S_pos (k t : ℝ) (ht : 0 < t) (hk : 0 < k → Real.sqrt k * t < Real.pi) :
    0 < S k t := by
  rcases lt_trichotomy k 0 with hk' | rfl | hk'
  · rw [S_of_neg hk']
    have hs : 0 < √(-k) := Real.sqrt_pos.2 (neg_pos.2 hk')
    exact div_pos (Real.sinh_pos_iff.2 (mul_pos hs ht)) hs
  · rw [S_of_eq_zero]; exact ht
  · rw [S_of_pos hk']
    have hs : 0 < √k := Real.sqrt_pos.2 hk'
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs ht) (hk hk')) hs

/-- For `k > 0` the model function vanishes at `r_k = π/√k`: `S_k(π/√k) = sin π/√k = 0`. -/
theorem S_pi_div_sqrt (k : ℝ) (hk : 0 < k) : S k (Real.pi / Real.sqrt k) = 0 := by
  have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have h : √k * (Real.pi / √k) = Real.pi := by field_simp
  rw [S_of_pos hk]
  simp [h]

/-- `S_k(t)/t → 1` as `t → 0⁺`; this is `S_k(0) = 0` and `S_k'(0) = 1`. -/
theorem tendsto_S_div_self (k : ℝ) :
    Tendsto (fun t : ℝ => S k t / t) (𝓝[>] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_S k 0)
  rw [C_zero] at h
  refine (h.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).congr' ?_
  filter_upwards with t
  simp [slope_def_field, S_zero]

/-! ### Sturm comparison -/

section Sturm

variable {k b : ℝ} {f f' f'' : ℝ → ℝ}

/-- Under `b ≤ r_k`, the model function is positive on `(0,b)`. -/
lemma S_pos_of_mem_Ioo (hb : 0 < k → Real.sqrt k * b ≤ Real.pi) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    0 < S k t :=
  S_pos k t ht.1 fun hk =>
    lt_of_lt_of_le (mul_lt_mul_of_pos_left ht.2 (Real.sqrt_pos.2 hk)) (hb hk)

/-- The Wronskian `W = f' S_k - f C_k` has derivative `(f'' + k f) S_k`. -/
lemma hasDerivAt_wronskian {t : ℝ} (h1 : HasDerivAt f (f' t) t)
    (h2 : HasDerivAt f' (f'' t) t) :
    HasDerivAt (fun s => f' s * S k s - f s * C k s) ((f'' t + k * f t) * S k t) t := by
  have h := (h2.mul (hasDerivAt_S k t)).sub (h1.mul (hasDerivAt_C k t))
  convert h using 1
  ring

/-- **Sign of the Wronskian.** If `f(0) = 0`, `f` is right-continuous at `0` and
`f'' + k f ≥ 0` on `(0,b)` with `b ≤ r_k`, then `W = f' S_k - f C_k ≥ 0` on `(0,b)`.

Proof: `W' = (f'' + k f) S_k ≥ 0`, so `W` is nondecreasing. Fix `t₀` and put `w = W(t₀)`.
By the energy identity `(f + w C_k)/S_k` has derivative `(W - w)/S_k² ≤ 0` on `(0,t₀)`, so
`f + w C_k ≥ p S_k` on `(0,t₀)` with `p` the value at `t₀`. As `t → 0⁺` the left side tends to
`f(0) + w = w` and the right side to `0`. -/
lemma wronskian_nonneg (hb : 0 < k → Real.sqrt k * b ≤ Real.pi) (h0 : f 0 = 0)
    (hc : ContinuousWithinAt f (Ioi 0) 0)
    (hf' : ∀ t ∈ Ioo 0 b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Ioo 0 b, HasDerivAt f' (f'' t) t)
    (hineq : ∀ t ∈ Ioo 0 b, 0 ≤ f'' t + k * f t) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 b) :
    0 ≤ f' t₀ * S k t₀ - f t₀ * C k t₀ := by
  set W : ℝ → ℝ := fun s => f' s * S k s - f s * C k s with hW
  have hWd : ∀ t ∈ Ioo 0 b, HasDerivAt W ((f'' t + k * f t) * S k t) t := fun t ht =>
    hasDerivAt_wronskian (hf' t ht) (hf'' t ht)
  have hWmono : MonotoneOn W (Ioo 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 b)
      (f' := fun t => (f'' t + k * f t) * S k t)
      (fun t ht => (hWd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]; exact fun t ht => (hWd t ht).hasDerivWithinAt
    · rw [interior_Ioo]
      exact fun t ht => mul_nonneg (hineq t ht) (S_pos_of_mem_Ioo hb ht).le
  set w := W t₀ with hw
  set p : ℝ → ℝ := fun s => (f s + w * C k s) / S k s with hp
  have hpd : ∀ s ∈ Ioo 0 b, HasDerivAt p ((W s - w) / S k s ^ 2) s := by
    intro s hs
    have h := ((hf' s hs).add ((hasDerivAt_C k s).const_mul w)).div (hasDerivAt_S k s)
      (S_pos_of_mem_Ioo hb hs).ne'
    convert h using 2
    have he := C_sq_add_mul_S_sq k s
    simp only [hW, Pi.add_apply]
    linear_combination w * he
  have hsub : Ioc 0 t₀ ⊆ Ioo 0 b := fun s hs => ⟨hs.1, hs.2.trans_lt ht₀.2⟩
  have hpanti : AntitoneOn p (Ioc 0 t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 t₀)
      (f' := fun s => (W s - w) / S k s ^ 2)
      (fun s hs => (hpd s (hsub hs)).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioc]
      exact fun s hs => (hpd s (hsub (Ioo_subset_Ioc_self hs))).hasDerivWithinAt
    · rw [interior_Ioc]
      intro s hs
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      exact sub_nonpos.2 (hWmono (hsub (Ioo_subset_Ioc_self hs)) ht₀ hs.2.le)
  have hev : ∀ᶠ s in 𝓝[>] 0, p t₀ * S k s ≤ f s + w * C k s := by
    filter_upwards [Ioo_mem_nhdsGT ht₀.1] with s hs
    have hS := S_pos_of_mem_Ioo hb (hsub (Ioo_subset_Ioc_self hs))
    have h := hpanti (Ioo_subset_Ioc_self hs) ⟨ht₀.1, le_rfl⟩ hs.2.le
    rwa [hp, le_div_iff₀ hS] at h
  have hSlim : Tendsto (fun s => p t₀ * S k s) (𝓝[>] 0) (𝓝 (p t₀ * 0)) := by
    have := ((continuous_S k).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [S_zero] at this
    exact this.const_mul _
  have hflim : Tendsto (fun s => f s + w * C k s) (𝓝[>] 0) (𝓝 (f 0 + w * 1)) := by
    have hC := ((hasDerivAt_C k 0).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [C_zero] at hC
    exact hc.tendsto.add (hC.const_mul w)
  have := le_of_tendsto_of_tendsto hSlim hflim hev
  rw [h0] at this
  linarith

/-- **Sturm comparison, lower form.** Let `b ≤ r_k` (`√k b ≤ π` when `k > 0`). Let `f` be
continuous on `[0,b]` with `f(0) = 0` and right derivative `1` at `0`, and let `f'`, `f''` be
its first and second derivatives on `(0,b)`. If `f'' + k f ≥ 0` on `(0,b)`, then `f/S_k` is
nondecreasing on `(0,b)` and `S_k ≤ f` on `[0,b]`.

The ratio has derivative `W/S_k²` with `W = f' S_k - f C_k ≥ 0` (`wronskian_nonneg`, which uses
`f(0) = 0` and the differential inequality). The right derivative `1` gives `f/S_k → 1` at `0⁺`,
so `f/S_k ≥ 1` on `(0,b)`. Continuity of `f` on `[0,b]` carries the bound to the endpoints. -/
theorem sturm_lower (hb : 0 < k → Real.sqrt k * b ≤ Real.pi)
    (hf : ContinuousOn f (Icc 0 b)) (h0 : f 0 = 0) (h1 : HasDerivWithinAt f 1 (Ici 0) 0)
    (hf' : ∀ t ∈ Ioo 0 b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Ioo 0 b, HasDerivAt f' (f'' t) t)
    (hineq : ∀ t ∈ Ioo 0 b, 0 ≤ f'' t + k * f t) :
    MonotoneOn (fun t : ℝ => f t / S k t) (Ioo 0 b) ∧ ∀ t ∈ Icc 0 b, S k t ≤ f t := by
  have hc : ContinuousWithinAt f (Ioi 0) 0 := h1.continuousWithinAt.mono Ioi_subset_Ici_self
  have hqd : ∀ t ∈ Ioo 0 b, HasDerivAt (fun t : ℝ => f t / S k t)
      ((f' t * S k t - f t * C k t) / S k t ^ 2) t := fun t ht =>
    (hf' t ht).div (hasDerivAt_S k t) (S_pos_of_mem_Ioo hb ht).ne'
  have hmono : MonotoneOn (fun t : ℝ => f t / S k t) (Ioo 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 b)
      (f' := fun t => (f' t * S k t - f t * C k t) / S k t ^ 2)
      (fun t ht => (hqd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]; exact fun t ht => (hqd t ht).hasDerivWithinAt
    · rw [interior_Ioo]
      exact fun t ht =>
        div_nonneg (wronskian_nonneg hb h0 hc hf' hf'' hineq ht) (sq_nonneg _)
  refine ⟨hmono, ?_⟩
  -- `f/S_k → 1` at `0⁺`: both `f(t)/t` and `S_k(t)/t` tend to `1`.
  have hfdiv : Tendsto (fun t : ℝ => f t / t) (𝓝[>] 0) (𝓝 1) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.1 h1
    refine (h.mono_left (nhdsWithin_mono _ fun x hx => ⟨le_of_lt hx, ne_of_gt hx⟩)).congr' ?_
    filter_upwards with t
    simp [slope_def_field, h0]
  have hlim : Tendsto (fun t : ℝ => f t / S k t) (𝓝[>] 0) (𝓝 1) := by
    have h := hfdiv.div (tendsto_S_div_self k) one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' : t ≠ 0 := ht.ne'
    rw [Pi.div_apply, div_div_div_cancel_right₀ ht']
  have hIoo : ∀ t ∈ Ioo 0 b, S k t ≤ f t := by
    intro t ht
    have hS := S_pos_of_mem_Ioo hb ht
    have h : 1 ≤ f t / S k t := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      exact hmono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
    rwa [le_div_iff₀ hS, one_mul] at h
  rcases le_or_gt b 0 with hb0 | hb0
  · intro t ht
    obtain rfl : t = 0 := le_antisymm (ht.2.trans hb0) ht.1
    simp [h0, S_zero]
  · have hcl : closure (Ioo 0 b) = Icc 0 b := closure_Ioo hb0.ne
    intro t ht
    rw [← hcl] at ht
    refine le_on_closure hIoo ?_ ?_ ht
    · rw [hcl]; exact (continuous_S k).continuousOn
    · rw [hcl]; exact hf

/-- **Sturm comparison, upper form.** Under the hypotheses of `sturm_lower` but with
`f'' + k f ≤ 0` on `(0,b)`, `f/S_k` is nonincreasing on `(0,b)` and `f ≤ S_k` on `[0,b]`.

Proof: `g = 2 S_k - f` satisfies `g(0) = 0`, `g'(0⁺) = 2 - 1 = 1` and
`g'' + k g = -(f'' + k f) ≥ 0`, so `sturm_lower` gives `S_k ≤ g` and `g/S_k = 2 - f/S_k`
nondecreasing. -/
theorem sturm_upper (hb : 0 < k → Real.sqrt k * b ≤ Real.pi)
    (hf : ContinuousOn f (Icc 0 b)) (h0 : f 0 = 0) (h1 : HasDerivWithinAt f 1 (Ici 0) 0)
    (hf' : ∀ t ∈ Ioo 0 b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Ioo 0 b, HasDerivAt f' (f'' t) t)
    (hineq : ∀ t ∈ Ioo 0 b, f'' t + k * f t ≤ 0) :
    AntitoneOn (fun t : ℝ => f t / S k t) (Ioo 0 b) ∧ ∀ t ∈ Icc 0 b, f t ≤ S k t := by
  obtain ⟨hm, hle⟩ := sturm_lower (k := k) (b := b) (f := fun t => 2 * S k t - f t)
    (f' := fun t => 2 * C k t - f' t) (f'' := fun t => 2 * -(k * S k t) - f'' t) hb
    ((continuous_const.mul (continuous_S k)).continuousOn.sub hf)
    (by simp [S_zero, h0])
    (by
      have h := (((hasDerivAt_S k 0).hasDerivWithinAt (s := Ici 0)).const_mul 2).sub h1
      rw [C_zero] at h
      convert h using 1
      norm_num)
    (fun t ht => ((hasDerivAt_S k t).const_mul 2).sub (hf' t ht))
    (fun t ht => ((hasDerivAt_C k t).const_mul 2).sub (hf'' t ht))
    (fun t ht => by
      have h := hineq t ht
      have e : 2 * -(k * S k t) - f'' t + k * (2 * S k t - f t) = -(f'' t + k * f t) := by
        ring
      rw [e]
      exact neg_nonneg.2 h)
  refine ⟨fun s hs t ht hst => ?_, fun t ht => by linarith [hle t ht]⟩
  have h := hm hs ht hst
  have hSs := (S_pos_of_mem_Ioo hb hs).ne'
  have hSt := (S_pos_of_mem_Ioo hb ht).ne'
  simp only [sub_div, mul_div_assoc, div_self hSs, div_self hSt] at h
  linarith

end Sturm

end RicciFlow.Analysis.ModelSturm
