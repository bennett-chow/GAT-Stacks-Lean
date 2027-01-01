/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Area formula for a map that is a linear injection after a near-isometry

This file proves the first, linear-algebra piece of the area formula of geometric measure theory
(DG Stacks, GMT, `area-formula.html#theorem`).

Let `E` and `F` be real inner product spaces, with `E` of finite dimension `m`. Write `μHE[m]`
for the `m`-dimensional Hausdorff measure normalised so that it equals Lebesgue measure
(`volume`) on an `m`-dimensional inner product space. For a linear map `A : E → F`, the
*Jacobian* `J A = normDet A = √(det (Aᵀ A))` is the factor by which `A` scales `m`-dimensional
volume: Mathlib's `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume` states
`μHE[m] (A '' s) = J A · volume s` for every set `s ⊆ E`. (`J A = 0` exactly when `A` is not
injective; then both sides vanish.)

**Theorem.** Let `ε ≥ 0`, `s ⊆ E`, and suppose that on `s` the map `f : E → F` factors as
`f = A ∘ g`, where `g : E → E` is `(1 + ε)`-bi-Lipschitz on `s`:
`(1 + ε)⁻¹ |x - y| ≤ |g x - g y| ≤ (1 + ε) |x - y|` for `x, y ∈ s`. Then
`(1 + ε)^(-m) · J A · volume s ≤ μHE[m] (f '' s) ≤ (1 + ε)^m · J A · volume s`.

*Proof.* We have `f '' s = A '' (g '' s)`, so `μHE[m] (f '' s) = J A · μHE[m] (g '' s)`.
A `K`-Lipschitz map multiplies `μHE[m]` by at most `K^m`. Applied to `g` on `s` this gives
`μHE[m] (g '' s) ≤ (1 + ε)^m μHE[m] s`. The lower Lipschitz bound makes `g` injective on `s`,
and its inverse on `g '' s` is `(1 + ε)`-Lipschitz; this gives
`μHE[m] s ≤ (1 + ε)^m μHE[m] (g '' s)`. Finally `μHE[m] = volume` on `E`.

**Second form.** The same two bounds hold when instead `f = φ ∘ A` on `s`, with `φ : F → F`
`(1 + ε)`-bi-Lipschitz on the flat piece `A '' s`; the proof applies the Lipschitz estimates to
`φ` on `A '' s` and then the linear formula. This is the form a `C¹` map close to its
differential takes on a small piece when `dim F > dim E`, since `f` need not take values in the
range of `A`.

No measurability of `s` is needed, since Hausdorff measure is an outer measure, and
injectivity of `A` is not assumed: if `A` is not injective, `J A = 0`.
-/

open MeasureTheory Module

namespace RicciFlow.MeasureTheory.AreaFormulaInjective

section Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A map that is `(1 + ε)`-Lipschitz on `t` increases the `d`-dimensional Euclidean
Hausdorff measure `μHE[d]` by at most the factor `(1 + ε)^d`. The Lipschitz hypothesis
enters through Mathlib's `LipschitzOnWith.hausdorffMeasure_image_le`; the normalising constant
of `μHE[d]` is a common factor of both sides. -/
theorem euclideanHausdorffMeasure_image_le_of_dist_le (d : ℕ) (h : X → X) (t : Set X) (ε : ℝ)
    (hh : ∀ x ∈ t, ∀ y ∈ t, dist (h x) (h y) ≤ (1 + ε) * dist x y) :
    Measure.euclideanHausdorffMeasure d (h '' t) ≤
      ENNReal.ofReal (1 + ε) ^ d * Measure.euclideanHausdorffMeasure d t := by
  have hL := (LipschitzOnWith.of_dist_le' hh).hausdorffMeasure_image_le
    (d := (d : ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at hL
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  grw [hL]
  exact le_of_eq (by rw [ENNReal.ofReal]; ring)

/-- If `|x - y| ≤ (1 + ε) |h x - h y|` on `t`, then `h` is injective on `t` and its inverse on
`h '' t` is `(1 + ε)`-Lipschitz, so `μHE[d] t ≤ (1 + ε)^d μHE[d] (h '' t)`. -/
theorem euclideanHausdorffMeasure_le_image_of_dist_le (d : ℕ) (h : X → X) (t : Set X) (ε : ℝ)
    (hh : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ (1 + ε) * dist (h x) (h y)) :
    Measure.euclideanHausdorffMeasure d t ≤
      ENNReal.ofReal (1 + ε) ^ d * Measure.euclideanHausdorffMeasure d (h '' t) := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  have : Nonempty X := ⟨x₀⟩
  have hinj : Set.InjOn h t := fun x hx y hy hxy => by
    have := hh x hx y hy
    rw [hxy, dist_self, mul_zero] at this
    exact dist_le_zero.mp this
  have hleft := hinj.leftInvOn_invFunOn
  conv_lhs => rw [← hleft.image_image]
  refine euclideanHausdorffMeasure_image_le_of_dist_le d _ _ ε ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hleft hx, hleft hy]
  exact hh x hx y hy

/-- Two-sided form: if `h` is `(1 + ε)`-bi-Lipschitz on `t` with `ε ≥ 0`, then
`(1 + ε)^(-d) μHE[d] t ≤ μHE[d] (h '' t) ≤ (1 + ε)^d μHE[d] t`. The hypothesis `ε ≥ 0` makes
`1 + ε` positive, so that `(1 + ε)^(-d)` cancels `(1 + ε)^d`. -/
theorem euclideanHausdorffMeasure_image_bounds_of_biLipschitz (d : ℕ) (h : X → X) (t : Set X)
    (ε : ℝ) (hε : 0 ≤ ε) (hup : ∀ x ∈ t, ∀ y ∈ t, dist (h x) (h y) ≤ (1 + ε) * dist x y)
    (hlo : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ (1 + ε) * dist (h x) (h y)) :
    (ENNReal.ofReal (1 + ε))⁻¹ ^ d * Measure.euclideanHausdorffMeasure d t ≤
        Measure.euclideanHausdorffMeasure d (h '' t) ∧
      Measure.euclideanHausdorffMeasure d (h '' t) ≤
        ENNReal.ofReal (1 + ε) ^ d * Measure.euclideanHausdorffMeasure d t := by
  refine ⟨?_, euclideanHausdorffMeasure_image_le_of_dist_le d h t ε hup⟩
  set a := ENNReal.ofReal (1 + ε)
  have ha0 : a ≠ 0 := by simp [a]; linarith
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  calc a⁻¹ ^ d * Measure.euclideanHausdorffMeasure d t
      ≤ a⁻¹ ^ d * (a ^ d * Measure.euclideanHausdorffMeasure d (h '' t)) := by
        gcongr; exact euclideanHausdorffMeasure_le_image_of_dist_le d h t ε hlo
    _ = (a⁻¹ * a) ^ d * Measure.euclideanHausdorffMeasure d (h '' t) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel ha0 hatop, one_pow, one_mul]

end Metric

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- Arithmetic shared by both area bounds: rewrite `ofReal (c^m · J)` as `ofReal c ^ m · ofReal J`
for `c = 1 + ε` and `c = (1 + ε)⁻¹`. -/
private lemma ofReal_bounds (A : E →L[ℝ] F) (ε : ℝ) (hε : 0 ≤ ε) :
    ENNReal.ofReal ((1 + ε)⁻¹ ^ finrank ℝ E * (A : E →ₗ[ℝ] F).normDet) =
        ENNReal.ofReal (A : E →ₗ[ℝ] F).normDet * (ENNReal.ofReal (1 + ε))⁻¹ ^ finrank ℝ E ∧
      ENNReal.ofReal ((1 + ε) ^ finrank ℝ E * (A : E →ₗ[ℝ] F).normDet) =
        ENNReal.ofReal (A : E →ₗ[ℝ] F).normDet * ENNReal.ofReal (1 + ε) ^ finrank ℝ E := by
  have h1 : 0 < 1 + ε := by linarith
  constructor
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos h1, mul_comm]
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h1.le, mul_comm]

/-- **Area bounds, linear injection after a near-isometry of the domain.** Let `E`, `F` be real
inner product spaces with `m = dim E` finite, `A : E →L[ℝ] F` linear with Jacobian
`J A = normDet A = √(det (Aᵀ A))`, and `ε ≥ 0`. If on a set `s ⊆ E` the map `f` equals
`A ∘ g`, where `g : E → E` is `(1 + ε)`-bi-Lipschitz on `s`, then
`(1 + ε)^(-m) J A · volume s ≤ μHE[m] (f '' s) ≤ (1 + ε)^m J A · volume s`.

Here `μHE[m]` is `m`-dimensional Hausdorff measure normalised to agree with Lebesgue measure
in dimension `m`. The upper Lipschitz bound on `g` gives the upper estimate, the lower one
(`|x - y| ≤ (1 + ε) |g x - g y|`) gives the lower estimate, and `ε ≥ 0` keeps `1 + ε > 0`.
The set `s` need not be measurable and `A` need not be injective (`J A = 0` otherwise). -/
theorem euclideanHausdorffMeasure_image_bounds_linear_comp (A : E →L[ℝ] F) (g : E → E)
    (f : E → F) (s : Set E) (ε : ℝ) (hε : 0 ≤ ε) (hf : Set.EqOn f (fun x => A (g x)) s)
    (hup : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ (1 + ε) * dist x y)
    (hlo : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (1 + ε) * dist (g x) (g y)) :
    ENNReal.ofReal ((1 + ε)⁻¹ ^ finrank ℝ E * (A : E →ₗ[ℝ] F).normDet) * volume s ≤
        Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s) ∧
      Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s) ≤
        ENNReal.ofReal ((1 + ε) ^ finrank ℝ E * (A : E →ₗ[ℝ] F).normDet) * volume s := by
  have himg : f '' s = (A : E →ₗ[ℝ] F) '' (g '' s) := by
    rw [hf.image_eq, Set.image_image]; rfl
  obtain ⟨hl, hu⟩ := euclideanHausdorffMeasure_image_bounds_of_biLipschitz _ g s ε hε hup hlo
  obtain ⟨cl, cu⟩ := ofReal_bounds A ε hε
  rw [himg, LinearMap.euclideanHausdorffMeasure_image, cl, cu, mul_assoc, mul_assoc,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact ⟨by gcongr, by gcongr⟩

/-- **Area bounds, linear injection followed by a near-isometry of the target.** Same setting,
but now `f = φ ∘ A` on `s`, where `φ : F → F` is `(1 + ε)`-bi-Lipschitz on the flat piece
`A '' s`. Then again
`(1 + ε)^(-m) J A · volume s ≤ μHE[m] (f '' s) ≤ (1 + ε)^m J A · volume s`.

This is the form used for a `C¹` map `f` close to its differential `A` on a small piece: `f`
need not take values in the range of `A`, but `A x ↦ f x` is bi-Lipschitz on `A '' s` when `A`
is injective. The upper (lower) Lipschitz bound of `φ` gives the upper (lower) estimate. -/
theorem euclideanHausdorffMeasure_image_bounds_comp_linear (A : E →L[ℝ] F) (φ : F → F)
    (f : E → F) (s : Set E) (ε : ℝ) (hε : 0 ≤ ε) (hf : Set.EqOn f (fun x => φ (A x)) s)
    (hup : ∀ u ∈ A '' s, ∀ v ∈ A '' s, dist (φ u) (φ v) ≤ (1 + ε) * dist u v)
    (hlo : ∀ u ∈ A '' s, ∀ v ∈ A '' s, dist u v ≤ (1 + ε) * dist (φ u) (φ v)) :
    ENNReal.ofReal ((1 + ε)⁻¹ ^ finrank ℝ E * (A : E →ₗ[ℝ] F).normDet) * volume s ≤
        Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s) ∧
      Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s) ≤
        ENNReal.ofReal ((1 + ε) ^ finrank ℝ E * (A : E →ₗ[ℝ] F).normDet) * volume s := by
  have himg : f '' s = φ '' ((A : E →ₗ[ℝ] F) '' s) := by
    rw [hf.image_eq, Set.image_image]; rfl
  obtain ⟨hl, hu⟩ :=
    euclideanHausdorffMeasure_image_bounds_of_biLipschitz (finrank ℝ E) φ (A '' s) ε hε hup hlo
  obtain ⟨cl, cu⟩ := ofReal_bounds A ε hε
  have hA : Measure.euclideanHausdorffMeasure (finrank ℝ E) ((A : E →ₗ[ℝ] F) '' s) =
      ENNReal.ofReal (A : E →ₗ[ℝ] F).normDet * volume s :=
    LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume _ s
  rw [himg, cl, cu]
  change _ ≤ Measure.euclideanHausdorffMeasure _ (φ '' (A '' s)) ∧
    Measure.euclideanHausdorffMeasure _ (φ '' (A '' s)) ≤ _
  change Measure.euclideanHausdorffMeasure (finrank ℝ E) (A '' s) = _ at hA
  rw [hA] at hl hu
  constructor
  · calc _ = (ENNReal.ofReal (1 + ε))⁻¹ ^ finrank ℝ E *
          (ENNReal.ofReal (A : E →ₗ[ℝ] F).normDet * volume s) := by ring
      _ ≤ _ := hl
  · calc _ ≤ _ := hu
      _ = _ := by ring

end RicciFlow.MeasureTheory.AreaFormulaInjective
