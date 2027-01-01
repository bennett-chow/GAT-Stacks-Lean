/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.ComassWirtinger

/-! # The mass norm of 2-vectors: the sum of two squares has mass two

Source: Differential Geometry Stacks, *geometric-measure-theory/comass* (Chapter 6 §2,
sections `#dual`, `#different`, `#simple` and `#unit`).

Let `V` be a real inner product space. A **constant 2-form** on `V` is an alternating bilinear
form `α : V × V → ℝ`, that is `α(v, v) = 0` for every `v`. Its **comass** is the supremum of
`|α(u, v)|` over orthonormal pairs `u, v`, that is over unit simple 2-vectors `u ∧ v`. We call
`α` **admissible** (comass at most one) when `|α(u, v)| ≤ ‖u‖ ‖v‖` for all `u, v`
(`admissibleForms`). By `mem_admissibleForms_iff` this is the same as `|α(u, v)| ≤ 1` on all
orthonormal pairs, the page's condition. The **mass** of a 2-vector `ξ` is the dual norm
`sup {|α(ξ)| : α admissible}`.

The page's example is the 2-vector `ξ₀ = e₁ ∧ e₂ + e₃ ∧ e₄` in `ℝ⁴`. Its Euclidean length
(the length of its coefficient vector `(1, 0, 0, 0, 0, 1)`) is `√2`, but its mass is `2`.

We prove:

* `mem_admissibleForms_iff`: an alternating form has `|α(u, v)| ≤ ‖u‖ ‖v‖` for all `u, v`
  exactly when `|α(u, v)| ≤ 1` for all orthonormal `u, v`. For the converse write
  `v = c u + w` with `w ⊥ u`; then `α(u, v) = α(u, w)` since `α(u, u) = 0`, and
  `‖u‖ ‖w‖ = √(‖u‖² ‖v‖² - ⟪u, v⟫²) ≤ ‖u‖ ‖v‖`;
* `simpleMass_eq` (`#simple`): the mass of a simple 2-vector `u ∧ v` is its area
  `|u ∧ v| = √(‖u‖² ‖v‖² - ⟪u, v⟫²)`. The bound `≤` is the same reduction to `w ⊥ u`. For `≥`
  the form `û♭ ∧ ŵ♭` built from the unit vectors `û = u / ‖u‖`, `ŵ = w / ‖w‖`
  (`wedgeForm`) is admissible by Bessel's inequality and takes the value `‖u‖ ‖w‖` on `u ∧ v`;
* `massTwoSquares_eq` (`#dual`): the mass of `e₁ ∧ e₂ + e₃ ∧ e₄` is exactly `2`. Each
  admissible `α` has `|α(e₁, e₂)| ≤ 1` and `|α(e₃, e₄)| ≤ 1`, so the mass is at most `2`.
  The Kähler form `ω = dx₁ ∧ dx₂ + dx₃ ∧ dx₄` (`kahlerBilin`) is admissible by Wirtinger's
  inequality and has `ω(ξ₀) = 2`;
* `coefficientNormTwoSquares_eq` (`#different`, for contrast): if instead the forms are
  normalized by the Euclidean norm of their coefficients, `Σ_{i<j} α(eᵢ, eⱼ)² ≤ 1`, the same
  supremum is `√2`, the Euclidean length of `ξ₀`. The bound is `|a + b| ≤ √(2 (a² + b²))`
  (Cauchy–Schwarz on two coefficients), attained by `ω / √2`.

The mass of a simple 2-vector is its area (`simpleMass_eq`), which is also its Euclidean
length; that the coefficient convention gives the area on every simple 2-vector is not proved
here. The two conventions differ on `ξ₀`, which is not simple (`ComassWirtinger.not_simple`).

Lean indexes coordinates of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` by `0, …, 3`; the page's
`e₁, …, e₄` are `EuclideanSpace.single 0 1, …, EuclideanSpace.single 3 1`.
-/

open scoped RealInnerProductSpace

namespace RicciFlow.MeasureTheory.MassNorm

open ComassWirtinger

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The **admissible constant 2-forms** on `V`: bilinear forms `α` that are alternating,
`α(v, v) = 0`, and satisfy `|α(u, v)| ≤ ‖u‖ ‖v‖` for all `u, v`. These are the 2-forms of
comass at most one; `mem_admissibleForms_iff` shows the bound need only be checked on
orthonormal pairs. The mass norm is the dual norm with respect to this set. -/
def admissibleForms : Set (LinearMap.BilinForm ℝ V) :=
  {α | (∀ v, α v v = 0) ∧ ∀ u v, |α u v| ≤ ‖u‖ * ‖v‖}

/-- The **mass of the simple 2-vector** `u ∧ v`: the supremum of `|α(u, v)|` over the admissible
2-forms `α` (comass at most one). By `simpleMass_eq` it equals the area
`√(‖u‖² ‖v‖² - ⟪u, v⟫²)` of the parallelogram spanned by `u` and `v`. -/
noncomputable def simpleMass (u v : V) : ℝ :=
  sSup ((fun α : LinearMap.BilinForm ℝ V => |α u v|) '' admissibleForms V)

/-- The 2-form `a♭ ∧ b♭`: `(x, y) ↦ ⟪a, x⟫ ⟪b, y⟫ - ⟪a, y⟫ ⟪b, x⟫`. For an orthonormal pair
`a, b` it is the area form of the plane `span {a, b}`, evaluated after orthogonal projection. -/
def wedgeForm (a b : V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y => ⟪a, x⟫ * ⟪b, y⟫ - ⟪a, y⟫ * ⟪b, x⟫)
    (fun x x' y => by simp only [inner_add_right]; ring)
    (fun c x y => by simp only [real_inner_smul_right, smul_eq_mul]; ring)
    (fun x y y' => by simp only [inner_add_right]; ring)
    (fun c x y => by simp only [real_inner_smul_right, smul_eq_mul]; ring)

lemma wedgeForm_apply (a b x y : V) :
    wedgeForm a b x y = ⟪a, x⟫ * ⟪b, y⟫ - ⟪a, y⟫ * ⟪b, x⟫ := rfl

/-- **Bessel's inequality for an orthonormal pair**: `⟪a, x⟫² + ⟪b, x⟫² ≤ ‖x‖²` when
`‖a‖ = ‖b‖ = 1` and `⟪a, b⟫ = 0`. It is `0 ≤ ‖x - ⟪a, x⟫ a - ⟪b, x⟫ b‖²` expanded. -/
lemma inner_sq_add_inner_sq_le {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (x : V) : ⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h0 : 0 ≤ ‖x - ⟪a, x⟫ • a - ⟪b, x⟫ • b‖ ^ 2 := sq_nonneg _
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  rw [← real_inner_self_eq_norm_sq] at h0
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    haa, hbb, hab, hba, real_inner_comm a x, real_inner_comm b x] at h0
  nlinarith [h0, real_inner_self_eq_norm_sq x]

/-- For an orthonormal pair `a, b` the form `a♭ ∧ b♭` is admissible. It is alternating by its
formula. For the bound put `p = ⟪a, x⟫`, `q = ⟪b, x⟫`, `p' = ⟪a, y⟫`, `q' = ⟪b, y⟫`; then
`(p q' - p' q)² ≤ (p² + q²)(p'² + q'²) ≤ ‖x‖² ‖y‖²` by Lagrange's identity and Bessel's
inequality (`inner_sq_add_inner_sq_le`), which uses the orthonormality. -/
theorem wedgeForm_mem {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    wedgeForm a b ∈ admissibleForms V := by
  refine ⟨fun v => by rw [wedgeForm_apply]; ring, fun x y => ?_⟩
  rw [wedgeForm_apply]
  have hx := inner_sq_add_inner_sq_le ha hb hab x
  have hy := inner_sq_add_inner_sq_le ha hb hab y
  have hL : (⟪a, x⟫ * ⟪b, y⟫ - ⟪a, y⟫ * ⟪b, x⟫) ^ 2 ≤
      (⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2) * (⟪a, y⟫ ^ 2 + ⟪b, y⟫ ^ 2) := by
    nlinarith [sq_nonneg (⟪a, x⟫ * ⟪a, y⟫ + ⟪b, x⟫ * ⟪b, y⟫)]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := hL
    _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
        mul_le_mul hx hy (by positivity) (by positivity)
    _ = (‖x‖ * ‖y‖) ^ 2 := by ring

/-- The area bound `√(‖u‖² ‖v‖² - ⟪u, v⟫²) ≤ ‖u‖ ‖v‖`: dropping `⟪u, v⟫² ≥ 0`. -/
lemma sqrt_area_le (u v : V) : √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) ≤ ‖u‖ * ‖v‖ := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg ⟪u, v⟫]

/-- **The component of `v` orthogonal to `u`.** For `u ≠ 0` put
`w = v - (⟪u, v⟫ / ‖u‖²) u`. Then `⟪u, w⟫ = 0` and
`(‖u‖ ‖w‖)² = ‖u‖² ‖v‖² - ⟪u, v⟫²`, the squared area of `u ∧ v`. -/
lemma orthogonal_component {u : V} (hu : u ≠ 0) (v : V) :
    ⟪u, v - (⟪u, v⟫ / ‖u‖ ^ 2) • u⟫ = 0 ∧
      (‖u‖ * ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hn : ‖u‖ ^ 2 ≠ 0 := by positivity
  constructor
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  · rw [mul_pow, ← real_inner_self_eq_norm_sq (v - _)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v]
    simp only [real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- If `|α(a, b)| ≤ 1` on orthonormal pairs, then `|α(u, w)| ≤ ‖u‖ ‖w‖` whenever `u ⊥ w`:
rescale `u` and `w` to unit length and use bilinearity. -/
lemma abs_apply_le_of_inner_eq_zero {α : LinearMap.BilinForm ℝ V}
    (h1 : ∀ u v : V, ⟪u, v⟫ = 0 → ‖u‖ = 1 → ‖v‖ = 1 → |α u v| ≤ 1)
    {u w : V} (huw : ⟪u, w⟫ = 0) : |α u w| ≤ ‖u‖ * ‖w‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnu : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']
  have hnw : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
  have hi : ⟪‖u‖⁻¹ • u, ‖w‖⁻¹ • w⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, huw]; ring
  have h := h1 _ _ hi hnu hnw
  rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    abs_inv, abs_inv, abs_norm, abs_norm] at h
  have hpos : 0 < ‖u‖ * ‖w‖ := mul_pos hu' hw'
  calc |α u w| = (‖u‖ * ‖w‖) * (‖u‖⁻¹ * (‖w‖⁻¹ * |α u w|)) := by field_simp
    _ ≤ (‖u‖ * ‖w‖) * 1 := mul_le_mul_of_nonneg_left h hpos.le
    _ = ‖u‖ * ‖w‖ := mul_one _

/-- **The area bound for alternating forms.** If `α` is alternating and `|α| ≤ 1` on
orthonormal pairs, then `|α(u, v)| ≤ √(‖u‖² ‖v‖² - ⟪u, v⟫²) = |u ∧ v|`. With `w` the
component of `v` orthogonal to `u` (`orthogonal_component`), `α(u, v) = α(u, w)` because
`α(u, u) = 0` (here alternation is used), and `|α(u, w)| ≤ ‖u‖ ‖w‖` by rescaling. -/
theorem abs_apply_le_sqrt {α : LinearMap.BilinForm ℝ V} (hα : ∀ v, α v v = 0)
    (h1 : ∀ u v : V, ⟪u, v⟫ = 0 → ‖u‖ = 1 → ‖v‖ = 1 → |α u v| ≤ 1) (u v : V) :
    |α u v| ≤ √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨hperp, harea⟩ := orthogonal_component hu v
  have heq : α u v = α u (v - (⟪u, v⟫ / ‖u‖ ^ 2) • u) := by
    rw [map_sub, map_smul, hα, smul_zero, sub_zero]
  rw [heq, ← harea, Real.sqrt_sq (by positivity)]
  exact abs_apply_le_of_inner_eq_zero h1 hperp

/-- **Comass at most one, two ways.** An alternating form satisfies `|α(u, v)| ≤ ‖u‖ ‖v‖` for
all `u, v` exactly when `|α(u, v)| ≤ 1` for every orthonormal pair `u, v` (every unit simple
2-vector `u ∧ v`), which is the page's definition of comass at most one. The forward direction
is the special case; the converse is `abs_apply_le_sqrt` followed by `sqrt_area_le`. -/
theorem mem_admissibleForms_iff (α : LinearMap.BilinForm ℝ V) :
    α ∈ admissibleForms V ↔
      (∀ v, α v v = 0) ∧ ∀ u v : V, ⟪u, v⟫ = 0 → ‖u‖ = 1 → ‖v‖ = 1 → |α u v| ≤ 1 := by
  constructor
  · rintro ⟨hα, h⟩
    refine ⟨hα, fun u v _ hu hv => ?_⟩
    simpa [hu, hv] using h u v
  · rintro ⟨hα, h1⟩
    exact ⟨hα, fun u v => (abs_apply_le_sqrt hα h1 u v).trans (sqrt_area_le u v)⟩

/-- **Mass equals area on simple 2-vectors** (`#simple`): the mass of `u ∧ v` is
`√(‖u‖² ‖v‖² - ⟪u, v⟫²)`. Upper bound: `abs_apply_le_sqrt` for every admissible form. The
supremum is attained: by the zero form when the area is `0`, and otherwise by
`wedgeForm û ŵ` with `û = u / ‖u‖` and `ŵ = w / ‖w‖`, `w` the component of `v` orthogonal to
`u`, which takes the value `‖u‖ ‖w‖` on `(u, v)`. -/
theorem simpleMass_eq (u v : V) :
    simpleMass u v = √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  swap
  · rintro _ ⟨α, hα, rfl⟩
    obtain ⟨hα0, h1⟩ := (mem_admissibleForms_iff α).1 hα
    exact abs_apply_le_sqrt hα0 h1 u v
  by_cases hs : √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) = 0
  · refine ⟨0, ⟨fun _ => rfl, fun x y => ?_⟩, ?_⟩
    · simp only [LinearMap.zero_apply, abs_zero]
      positivity
    simp [hs]
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hs
  obtain ⟨hperp, harea⟩ := orthogonal_component hu v
  set w := v - (⟪u, v⟫ / ‖u‖ ^ 2) • u with hw_def
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hw : w ≠ 0 := by
    rintro hw0
    rw [hw0, norm_zero, mul_zero, sq, mul_zero, eq_comm] at harea
    rw [harea, Real.sqrt_zero] at hs
    exact hs rfl
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnu : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']
  have hnw : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
  have hi : ⟪‖u‖⁻¹ • u, ‖w‖⁻¹ • w⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hperp]; ring
  refine ⟨_, wedgeForm_mem hnu hnw hi, ?_⟩
  have hwv : ⟪w, v⟫ = ‖w‖ ^ 2 := by
    have hv : v = w + (⟪u, v⟫ / ‖u‖ ^ 2) • u := by rw [hw_def]; abel
    conv_lhs => rw [hv]
    rw [inner_add_right, real_inner_smul_right, real_inner_comm u w, hperp,
      real_inner_self_eq_norm_sq]
    ring
  have hval : wedgeForm (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) u v = ‖u‖ * ‖w‖ := by
    rw [wedgeForm_apply]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hwv, real_inner_comm u w,
      hperp]
    field_simp
    ring
  simp only
  rw [hval, ← harea, Real.sqrt_sq (by positivity), abs_of_nonneg (by positivity)]

end General

section Four

/-- The **Kähler form** `ω = dx₁ ∧ dx₂ + dx₃ ∧ dx₄` on `ℝ⁴` as a bilinear form:
`ω(v, w) = ⟪J4 v, w⟫` for the standard complex structure `J4` (`ComassWirtinger.kahlerForm`). -/
noncomputable def kahlerBilin : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mk₂ ℝ (kahlerForm J4)
    (fun x x' y => by simp only [kahlerForm, map_add, inner_add_left])
    (fun c x y => by simp only [kahlerForm, map_smul, real_inner_smul_left, smul_eq_mul])
    (fun x y y' => by simp only [kahlerForm, inner_add_right])
    (fun c x y => by simp only [kahlerForm, real_inner_smul_right, smul_eq_mul])

/-- In coordinates, `ω(v, w) = (v₁ w₂ - v₂ w₁) + (v₃ w₄ - v₄ w₃)` (Lean indices `0, …, 3`). -/
lemma kahlerBilin_apply (v w : EuclideanSpace ℝ (Fin 4)) :
    kahlerBilin v w = (v 0 * w 1 - v 1 * w 0) + (v 2 * w 3 - v 3 * w 2) :=
  kahlerForm_J4 v w

/-- **The Kähler form is admissible** (comass at most one). It is alternating
(`kahlerForm_alternating`), and Wirtinger's inequality `kahlerForm_sq_le` gives
`|ω(u, v)| ≤ √(‖u‖² ‖v‖² - ⟪u, v⟫²) ≤ ‖u‖ ‖v‖`. Both use that `J4` is a complex structure
compatible with the inner product (`J4_complexStructure`). -/
theorem kahlerBilin_mem : kahlerBilin ∈ admissibleForms (EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨hJJ, hJ⟩ := J4_complexStructure
  refine ⟨(kahlerForm_alternating hJJ hJ).1, fun u v => ?_⟩
  exact (Real.abs_le_sqrt (kahlerForm_sq_le hJJ hJ u v)).trans (sqrt_area_le u v)

/-- The **mass of `e₁ ∧ e₂ + e₃ ∧ e₄`**: the supremum of `|α(e₁, e₂) + α(e₃, e₄)|` over the
admissible 2-forms `α` on `ℝ⁴` (comass at most one). By `massTwoSquares_eq` it is `2`. -/
noncomputable def massTwoSquares : ℝ :=
  sSup ((fun α : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) =>
      |α (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        α (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1)|) ''
    admissibleForms (EuclideanSpace ℝ (Fin 4)))

/-- The alternating 2-forms on `ℝ⁴` whose coefficient vector `(α(eᵢ, eⱼ))_{i<j}` has Euclidean
length at most one: the unit ball of the Euclidean norm on 2-forms, which the coefficient
convention (`#different`) uses in place of the comass. -/
def coefficientForms : Set (LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) :=
  {α | (∀ v, α v v = 0) ∧
    ∑ i : Fin 4, ∑ j : Fin 4,
      (if i < j then α (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ^ 2 else 0) ≤ 1}

/-- The norm of `e₁ ∧ e₂ + e₃ ∧ e₄` dual to the Euclidean coefficient norm on 2-forms: the
supremum of `|α(e₁, e₂) + α(e₃, e₄)|` over `coefficientForms`. By
`coefficientNormTwoSquares_eq` it is `√2`, the Euclidean length of `e₁ ∧ e₂ + e₃ ∧ e₄`. -/
noncomputable def coefficientNormTwoSquares : ℝ :=
  sSup ((fun α : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) =>
      |α (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        α (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1)|) '' coefficientForms)

/-- The Kähler form takes the value `1` on `e₁ ∧ e₂` and on `e₃ ∧ e₄`. -/
lemma kahlerBilin_single :
    kahlerBilin (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1 ∧
      kahlerBilin (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1) = 1 := by
  constructor <;> simp [kahlerBilin_apply]

/-- **The sum of two squares has mass two** (`#dual`): the mass of `e₁ ∧ e₂ + e₃ ∧ e₄` is
`2`. Upper bound: for admissible `α`, `|α(e₁, e₂)| ≤ ‖e₁‖ ‖e₂‖ = 1` and likewise for
`(e₃, e₄)`. Lower bound: the Kähler form is admissible (`kahlerBilin_mem`) and takes the
value `1 + 1 = 2`. -/
theorem massTwoSquares_eq : massTwoSquares = 2 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨kahlerBilin, kahlerBilin_mem, ?_⟩, ?_⟩
  · simp only [kahlerBilin_single.1, kahlerBilin_single.2]
    norm_num
  · rintro _ ⟨α, ⟨_, h⟩, rfl⟩
    have h01 := h (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    have h23 := h (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at h01 h23
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add h01 h23
      _ = 2 := by norm_num

/-- **The Euclidean convention gives `√2`** (`#different`): with forms normalized by the
Euclidean length of their coefficients, the dual norm of `e₁ ∧ e₂ + e₃ ∧ e₄` is `√2`, not `2`.
Upper bound: with `a = α(e₁, e₂)` and `b = α(e₃, e₄)`, the constraint gives `a² + b² ≤ 1`,
and `(a + b)² ≤ 2 (a² + b²) ≤ 2`. It is attained by `ω / √2`, whose only nonzero
coefficients are `a = b = 1 / √2`. -/
theorem coefficientNormTwoSquares_eq : coefficientNormTwoSquares = √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply IsGreatest.csSup_eq
  refine ⟨⟨(√2)⁻¹ • kahlerBilin, ⟨fun v => ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [LinearMap.smul_apply, kahlerBilin_mem.1 v, smul_zero]
  · simp only [Fin.sum_univ_four, LinearMap.smul_apply, smul_eq_mul, kahlerBilin_apply,
      PiLp.single_apply]
    norm_num
  · simp only [LinearMap.smul_apply, smul_eq_mul, kahlerBilin_single.1, kahlerBilin_single.2]
    rw [abs_of_nonneg (by positivity)]
    field_simp
    rw [hsq]
    norm_num
  · rintro _ ⟨α, ⟨_, h⟩, rfl⟩
    simp only [Fin.sum_univ_four] at h
    norm_num at h
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (α (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) -
        α (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1)),
      sq_nonneg (α (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)),
      sq_nonneg (α (EuclideanSpace.single 0 1) (EuclideanSpace.single 3 1)),
      sq_nonneg (α (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)),
      sq_nonneg (α (EuclideanSpace.single 1 1) (EuclideanSpace.single 3 1))]

end Four

end RicciFlow.MeasureTheory.MassNorm
