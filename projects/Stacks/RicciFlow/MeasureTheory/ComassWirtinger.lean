/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The Kähler form has comass one: the Wirtinger inequality for 2-vectors

Source: Differential Geometry Stacks, *geometric-measure-theory/comass* (Chapter 6 §2,
sections `#square`, `#definition`, `#simple` and `#calibration`).

Let `V` be a real inner product space and `J : V → V` a linear map with `J (J u) = -u`
(a complex structure) and `⟪J u, J v⟫ = ⟪u, v⟫` (compatible with the inner product). The
**Kähler form** is the bilinear form `ω(u, v) = ⟪J u, v⟫`. For a pair `u, v` the number
`|u ∧ v|² = ‖u‖² ‖v‖² - ⟪u, v⟫²` is the squared area of the parallelogram spanned by `u` and
`v` (the squared norm of the simple 2-vector `u ∧ v`).

We prove:

* `kahlerForm_alternating`: `ω(u, u) = 0` and `ω(v, u) = -ω(u, v)`, so `ω` is a 2-form;
* `kahlerForm_sq_le` (Wirtinger's inequality): `ω(u, v)² ≤ ‖u‖² ‖v‖² - ⟪u, v⟫²`. So
  `|ω(ξ)| ≤ |ξ|` on every simple 2-vector `ξ = u ∧ v`: the comass of `ω` is at most one.
  The proof: `u` and `J u` are orthogonal with the same length. For `u ≠ 0`, orthogonal
  projection onto the plane they span cannot increase the length of `v`, and preserves it
  exactly when `v` lies in that plane (Bessel's inequality for an orthogonal pair; the case
  `u = 0` is separate):
  `0 ≤ ‖ ‖u‖² v - ⟪u, v⟫ u - ⟪J u, v⟫ J u ‖² = ‖u‖² (‖u‖² ‖v‖² - ⟪u, v⟫² - ⟪J u, v⟫²)`;
* `kahlerForm_sq_eq_iff`: for `u ≠ 0`, equality holds exactly when `v` lies in the complex
  line `span {u, J u}`;
* `kahlerForm_eq_sqrt_pos_iff`: for `u ≠ 0`, `ω(u, v) = |u ∧ v| > 0` exactly when
  `v = s u + t J u` with `t > 0`. So `ω` calibrates exactly the positively oriented complex
  lines;
* on `ℝ⁴` with `J(v₁, v₂, v₃, v₄) = (-v₂, v₁, -v₄, v₃)` (`J4`, `J4_complexStructure`) the
  Kähler form is `dx₁ ∧ dx₂ + dx₃ ∧ dx₄` (`kahlerForm_J4`). On the unit simple 2-vector
  `(c e₁ + s e₃) ∧ (c e₂ + s e₄)` with `c² + s² = 1` it takes the value `1`, and on
  `(c e₁ + s e₃) ∧ (c e₂ - s e₄)` the value `c² - s²` (`kahlerForm_J4_tilted`);
* `not_simple`: `e₁ ∧ e₂ + e₃ ∧ e₄` is not a simple 2-vector. If `u ∧ v` had these
  Plücker coordinates, Lagrange's identity would give `|u ∧ v|² = 2` while `ω(u, v) = 2`,
  against Wirtinger's inequality.

Lean indexes coordinates of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` by `0, 1, 2, 3`; the page's
`e₁, …, e₄` are the coordinates `0, …, 3`.
-/

open scoped RealInnerProductSpace

namespace RicciFlow.MeasureTheory.ComassWirtinger

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **Kähler form** of a linear map `J`: the bilinear form `ω(u, v) = ⟪J u, v⟫`.
With the convention of the page, on `ℝ⁴` with the standard `J` it is
`dx₁ ∧ dx₂ + dx₃ ∧ dx₄` (see `kahlerForm_J4`). -/
def kahlerForm (J : V →ₗ[ℝ] V) (u v : V) : ℝ := ⟪J u, v⟫

section General

variable {J : V →ₗ[ℝ] V}

/-- A compatible complex structure rotates every vector to an orthogonal one:
`⟪J u, u⟫ = 0`. Uses both `J (J u) = -u` and `⟪J u, J v⟫ = ⟪u, v⟫`. -/
lemma inner_apply_self (hJJ : ∀ u, J (J u) = -u) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (u : V) :
    ⟪J u, u⟫ = 0 := by
  have h := hJ (J u) u
  rw [hJJ, inner_neg_left, real_inner_comm] at h
  linarith

/-- A compatible complex structure preserves squared length: `‖J u‖² = ‖u‖²`. -/
lemma norm_apply_sq (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (u : V) :
    ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ]

/-- The Kähler form is alternating: `ω(u, u) = 0` (since `J u ⊥ u`) and
`ω(v, u) = -ω(u, v)` (apply the isometry `J` to `⟪J v, u⟫` and use `J (J u) = -u`). -/
theorem kahlerForm_alternating (hJJ : ∀ u, J (J u) = -u)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) :
    (∀ u, kahlerForm J u u = 0) ∧ ∀ u v, kahlerForm J v u = -kahlerForm J u v := by
  refine ⟨inner_apply_self hJJ hJ, fun u v => ?_⟩
  have h := hJ v (J u)
  rw [hJJ, inner_neg_right, real_inner_comm (J u) v] at h
  simp only [kahlerForm]
  linarith

/-- The projection identity behind Wirtinger's inequality. With `n = ‖u‖²`, `a = ⟪u, v⟫` and
`b = ω(u, v) = ⟪J u, v⟫`, the vector `n v - a u - b J u` has squared length
`n (n ‖v‖² - a² - b²)`. The cross terms vanish because `⟪u, J u⟫ = 0`, and
`‖J u‖² = ‖u‖²`. -/
lemma norm_sq_residual (hJJ : ∀ u, J (J u) = -u) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (u v : V) :
    ‖‖u‖ ^ 2 • v - ⟪u, v⟫ • u - kahlerForm J u v • J u‖ ^ 2 =
      ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 - kahlerForm J u v ^ 2) := by
  have h1 : ⟪J u, u⟫ = 0 := inner_apply_self hJJ hJ u
  have h2 : ⟪u, J u⟫ = 0 := by rw [real_inner_comm]; exact h1
  have h3 : ⟪J u, J u⟫ = ‖u‖ ^ 2 := by rw [hJ, real_inner_self_eq_norm_sq]
  simp only [kahlerForm]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h1, h2, h3, real_inner_comm u v, real_inner_comm (J u) v]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- **Wirtinger's inequality** for a compatible complex structure:
`ω(u, v)² ≤ ‖u‖² ‖v‖² - ⟪u, v⟫² = |u ∧ v|²`. The Kähler form is bounded by the area on
every simple 2-vector, so its comass is at most one. For `u ≠ 0` this is
`0 ≤ ‖n v - ⟪u, v⟫ u - ω(u, v) J u‖² = n (n ‖v‖² - ⟪u, v⟫² - ω(u, v)²)` with `n = ‖u‖² > 0`
(`norm_sq_residual`); for `u = 0` both sides vanish. -/
theorem kahlerForm_sq_le (hJJ : ∀ u, J (J u) = -u) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (u v : V) :
    kahlerForm J u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [kahlerForm]
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  have h := norm_sq_residual hJJ hJ u v
  have h0 : 0 ≤ ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 - kahlerForm J u v ^ 2) :=
    h ▸ sq_nonneg _
  have := (mul_nonneg_iff_of_pos_left hn).1 h0
  linarith

/-- For `v = s u + t J u` in the complex line of `u`, the Kähler form is `ω(u, v) = t ‖u‖²`. -/
lemma kahlerForm_line (hJJ : ∀ u, J (J u) = -u) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (u : V) (s t : ℝ) :
    kahlerForm J u (s • u + t • J u) = t * ‖u‖ ^ 2 := by
  simp only [kahlerForm, inner_add_right, real_inner_smul_right, inner_apply_self hJJ hJ,
    hJ, real_inner_self_eq_norm_sq]
  ring

/-- Equality in Wirtinger's inequality, for `u ≠ 0`: `ω(u, v)² = |u ∧ v|²` exactly when `v`
lies in the complex line `span {u, J u}`. Forward: equality makes the residual
`‖u‖² v - ⟪u, v⟫ u - ω(u, v) J u` of `norm_sq_residual` zero, so `v` is a combination of `u`
and `J u`. Backward: for `v = s u + t J u` both sides equal `t² ‖u‖⁴`. -/
theorem kahlerForm_sq_eq_iff (hJJ : ∀ u, J (J u) = -u) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    {u : V} (hu : u ≠ 0) (v : V) :
    kahlerForm J u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 ↔
      v ∈ Submodule.span ℝ ({u, J u} : Set V) := by
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  rw [Submodule.mem_span_pair]
  constructor
  · intro h
    have hr := norm_sq_residual hJJ hJ u v
    rw [← h, sub_self, mul_zero, sq_eq_zero_iff, norm_eq_zero, sub_sub, sub_eq_zero] at hr
    refine ⟨⟪u, v⟫ / ‖u‖ ^ 2, kahlerForm J u v / ‖u‖ ^ 2, ?_⟩
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← hr, smul_smul,
      inv_mul_cancel₀ hn.ne', one_smul]
  · rintro ⟨s, t, rfl⟩
    rw [kahlerForm_line hJJ hJ]
    have h1 : ⟪J u, u⟫ = 0 := inner_apply_self hJJ hJ u
    have h2 : ⟪u, J u⟫ = 0 := by rw [real_inner_comm]; exact h1
    have h3 : ⟪J u, J u⟫ = ‖u‖ ^ 2 := by rw [hJ, real_inner_self_eq_norm_sq]
    rw [← real_inner_self_eq_norm_sq (s • u + t • J u)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h1, h2, h3]
    simp only [real_inner_self_eq_norm_sq]
    ring

/-- **Calibrated planes.** For `u ≠ 0`, `ω(u, v) = |u ∧ v|` with `ω(u, v) > 0` exactly when
`v = s u + t J u` with `t > 0`: the Kähler form attains its comass bound, with a nonzero area,
exactly on the positively oriented complex lines. Here `|u ∧ v| = √(‖u‖² ‖v‖² - ⟪u, v⟫²)`.
Uses `kahlerForm_sq_eq_iff` for the plane and `ω(u, s u + t J u) = t ‖u‖²` for the sign. -/
theorem kahlerForm_eq_sqrt_pos_iff (hJJ : ∀ u, J (J u) = -u)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) {u : V} (hu : u ≠ 0) (v : V) :
    (kahlerForm J u v = √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) ∧ 0 < kahlerForm J u v) ↔
      ∃ s t : ℝ, 0 < t ∧ v = s • u + t • J u := by
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  constructor
  · rintro ⟨h, hpos⟩
    have hle := kahlerForm_sq_le hJJ hJ u v
    have hsq : kahlerForm J u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
      rw [h, Real.sq_sqrt (le_trans (sq_nonneg _) hle)]
    obtain ⟨s, t, hv⟩ := Submodule.mem_span_pair.1 ((kahlerForm_sq_eq_iff hJJ hJ hu v).1 hsq)
    subst hv
    rw [kahlerForm_line hJJ hJ] at hpos
    exact ⟨s, t, pos_of_mul_pos_left hpos hn.le, rfl⟩
  · rintro ⟨s, t, ht, rfl⟩
    have hpos : 0 < kahlerForm J u (s • u + t • J u) := by
      rw [kahlerForm_line hJJ hJ]; positivity
    have hsq := (kahlerForm_sq_eq_iff hJJ hJ hu (s • u + t • J u)).2
      (Submodule.mem_span_pair.2 ⟨s, t, rfl⟩)
    refine ⟨?_, hpos⟩
    rw [← hsq, Real.sqrt_sq hpos.le]

end General

section Four

/-- The standard complex structure on `ℝ⁴`: `J(v₁, v₂, v₃, v₄) = (-v₂, v₁, -v₄, v₃)`, that is
`J e₁ = e₂`, `J e₂ = -e₁`, `J e₃ = e₄`, `J e₄ = -e₃` (Lean indices `0, …, 3`). -/
noncomputable def J4 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[-v 1, v 0, -v 3, v 2]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

lemma J4_apply (v : EuclideanSpace ℝ (Fin 4)) : J4 v = !₂[-v 1, v 0, -v 3, v 2] := rfl

/-- `J4` is a complex structure compatible with the Euclidean inner product:
`J4 (J4 u) = -u` and `⟪J4 u, J4 v⟫ = ⟪u, v⟫`. So `J4` satisfies the hypotheses of the general
results above. -/
theorem J4_complexStructure :
    (∀ u, J4 (J4 u) = -u) ∧ ∀ u v, ⟪J4 u, J4 v⟫ = ⟪u, v⟫ := by
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · ext i
    fin_cases i <;> simp [J4_apply]
  · simp only [J4_apply, PiLp.inner_apply, Fin.sum_univ_four]
    simp
    ring

/-- The Kähler form of `J4` is `dx₁ ∧ dx₂ + dx₃ ∧ dx₄`:
`ω(v, w) = (v₁ w₂ - v₂ w₁) + (v₃ w₄ - v₄ w₃)` (Lean indices `0, …, 3`). -/
theorem kahlerForm_J4 (v w : EuclideanSpace ℝ (Fin 4)) :
    kahlerForm J4 v w = (v 0 * w 1 - v 1 * w 0) + (v 2 * w 3 - v 3 * w 2) := by
  simp only [kahlerForm, J4_apply, PiLp.inner_apply, Fin.sum_univ_four]
  simp
  ring

/-- Two tilted unit 2-vectors in `ℝ⁴`. For `c² + s² = 1` put `v = c e₁ + s e₃`,
`w = c e₂ + s e₄` and `w' = c e₂ - s e₄`. These are unit vectors, `v ⊥ w` and `v ⊥ w'`, so
`v ∧ w` and `v ∧ w'` are unit simple 2-vectors. The Kähler form takes the value `1` on
`v ∧ w` (a complex line, `w = J v`) and `c² - s²` on `v ∧ w'` (which is `0` at `c = s`). -/
theorem kahlerForm_J4_tilted (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ‖!₂[c, 0, s, 0]‖ = 1 ∧ ‖!₂[0, c, 0, s]‖ = 1 ∧ ‖!₂[0, c, 0, -s]‖ = 1 ∧
    ⟪!₂[c, 0, s, 0], !₂[0, c, 0, s]⟫ = 0 ∧ ⟪!₂[c, 0, s, 0], !₂[0, c, 0, -s]⟫ = 0 ∧
    kahlerForm J4 !₂[c, 0, s, 0] !₂[0, c, 0, s] = 1 ∧
    kahlerForm J4 !₂[c, 0, s, 0] !₂[0, c, 0, -s] = c ^ 2 - s ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, h]
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, h]
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, h]
  · simp [PiLp.inner_apply, Fin.sum_univ_four]
  · simp [PiLp.inner_apply, Fin.sum_univ_four]
  · rw [kahlerForm_J4]
    simp
    linarith
  · rw [kahlerForm_J4]
    simp
    ring

/-- **`e₁ ∧ e₂ + e₃ ∧ e₄` is not simple.** No `u, v ∈ ℝ⁴` have Plücker coordinates
`(m₁₂, m₁₃, m₁₄, m₂₃, m₂₄, m₃₄) = (1, 0, 0, 0, 0, 1)`, where `m_{ij} = u_i v_j - u_j v_i`.
Otherwise `ω(u, v) = m₁₂ + m₃₄ = 2` for the Kähler form of `J4`, while Lagrange's identity
`‖u‖² ‖v‖² - ⟪u, v⟫² = Σ_{i<j} m_{ij}² = 2` gives `|u ∧ v|² = 2 < 4`, against Wirtinger's
inequality `kahlerForm_sq_le`. -/
theorem not_simple : ¬ ∃ u v : Fin 4 → ℝ,
    u 0 * v 1 - u 1 * v 0 = 1 ∧ u 0 * v 2 - u 2 * v 0 = 0 ∧ u 0 * v 3 - u 3 * v 0 = 0 ∧
    u 1 * v 2 - u 2 * v 1 = 0 ∧ u 1 * v 3 - u 3 * v 1 = 0 ∧ u 2 * v 3 - u 3 * v 2 = 1 := by
  rintro ⟨u, v, h12, h13, h14, h23, h24, h34⟩
  have hW := kahlerForm_sq_le J4_complexStructure.1 J4_complexStructure.2
    (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [kahlerForm_J4, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hW
  simp only [PiLp.inner_apply, Fin.sum_univ_four] at hW
  simp only [RCLike.inner_apply, conj_trivial] at hW
  have hL : (u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3) *
      (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3) -
      (v 0 * u 0 + v 1 * u 1 + v 2 * u 2 + v 3 * u 3) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
      (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by ring
  rw [h12, h13, h14, h23, h24, h34] at hL
  rw [h12, h34] at hW
  linarith

end Four

end RicciFlow.MeasureTheory.ComassWirtinger
