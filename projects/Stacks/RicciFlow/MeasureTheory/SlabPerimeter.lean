/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The perimeter of a thin slab, and the elementary steps around it

Source: Differential Geometry Stacks Project, *Geometric measure theory*, page
`geometric-measure-theory/perimeter.html` (sections `#test`, `#zero`, `#lower`, `#proof`,
`#local-flux`, `#dust`).

The perimeter of a measurable set `E` in an open set `U ⊆ ℝⁿ` is
`P(E; U) = sup { ∫_E div X : X ∈ C¹_c(U; ℝⁿ), |X| ≤ 1 }`.
The page tests this definition on the slab `E_h = { |z| < h }` of half-gap `h`, whose two
faces have total area `2` inside a unit window, and shows that the perimeter jumps from `2`
to `0` when the slab disappears. This file checks the explicit calculations behind that test.

* `profile` is the `C¹` vertical profile `f(s) = sin(π s / 2)` on `[-1, 1]`, clamped to
  `±1` outside. It is odd, `|f| ≤ 1`, and its derivative `(π/2) cos(π s / 2)` vanishes at
  `s = ±1`, so the clamped function is `C¹` (`hasDerivAt_profile`). The clamped *linear*
  profile has a corner at `±1` and would not be admissible (a remark, not proved here).
* For the field `X₃(x, z) = η(x) ζ(z) f(z / a)` the flux through the two faces is
  `X₃(x, h) - X₃(x, -h) = 2 f(h/a) η(x)` (`slab_flux`). With the fixed scale `a = 1` this is
  `2 η(x) sin(π h / 2)`; with `a = h` it is `2 η(x)`, and the vertical derivative at the centre
  is `η(x) π / (2h)` (since `ζ = 1` near `0`). Both vanish where `η = 0`. The readings below
  (`slab_flux_readings`) are per unit of `∫_Q η`, equivalently the values where `η(x) = 1`:
  `2 sin(π h / 2)`, equal to `1` at `h = 1/3` and tending to `0` as `h ↓ 0`, and `2` with
  slope `π / (2h)`. The perimeter `2` follows by taking cutoffs with `∫_Q η → 1`.
* Forced steepness: a flux at least `1` through a region of volume at most `2h`, from a field
  with `|div X| ≤ M` there, forces `M ≥ 1 / (2h)` (`steep_of_flux`).
* For a graph `z = b(y)` with gradient `p = ∇b`, the Gram matrix of `y ↦ (y, b(y))` is
  `1 + p pᵀ` and its determinant is `1 + |p|²`, the square of the area factor
  (`graph_gram_det`).
* Rational dust: every integral over a countable set in `ℝⁿ`, `n ≥ 1`, vanishes
  (`setIntegral_countable_eq_zero`); applied to `div X`, this is why the perimeter of the
  rational points of a ball is `0` (that conclusion itself is not stated here).
* The estimate in the lower semicontinuity proof:
  `|∫_K (χ_{E_j} - χ_E) div X| ≤ ‖div X‖_∞ ∫_K |χ_{E_j} - χ_E|` (`abs_setIntegral_mul_le`).

Not proved here: the identification of the supremum over all fields with the face area, the
divergence theorem on a slab or a graph, the moving-endpoint formula, and the passage from the
estimate to `P(E; U) ≤ liminf P(E_j; U)`.
-/

open MeasureTheory Matrix

namespace RicciFlow.MeasureTheory.SlabPerimeter

/-- The vertical profile `f(s) = sin(π s / 2)` for `|s| ≤ 1`, clamped to `-1` for `s ≤ -1`
and to `1` for `s ≥ 1`. It is written as `sin(π c(s) / 2)` with the clamp
`c(s) = max (-1) (min 1 s)`; at `s = ±1` the two descriptions agree. -/
noncomputable def profile (s : ℝ) : ℝ := Real.sin (Real.pi * max (-1) (min 1 s) / 2)

/-- The derivative of `profile`: `(π/2) cos(π c(s) / 2)` with the clamp `c(s)`. It equals
`(π/2) cos(π s / 2)` on `[-1, 1]` and `0` outside, because `cos(± π/2) = 0`. -/
noncomputable def profileDeriv (s : ℝ) : ℝ :=
  Real.pi / 2 * Real.cos (Real.pi * max (-1) (min 1 s) / 2)

/-- The clamp `c(s) = max (-1) (min 1 s)` is odd. -/
theorem clamp_neg (s : ℝ) : max (-1) (min 1 (-s)) = -max (-1) (min 1 s) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Basic properties of the profile: it is odd, bounded by `1` in absolute value (the
constraint `|X| ≤ 1` on admissible fields), equal to `sin(π s / 2)` on `[-1, 1]`, and equal to
`1` for `s ≥ 1`. -/
theorem profile_spec (s : ℝ) : profile (-s) = -profile s ∧ |profile s| ≤ 1 ∧
    (|s| ≤ 1 → profile s = Real.sin (Real.pi * s / 2)) ∧ (1 ≤ s → profile s = 1) := by
  refine ⟨?_, Real.abs_sin_le_one _, fun hs => ?_, fun hs => ?_⟩
  · rw [profile, profile, clamp_neg, ← Real.sin_neg]
    congr 1
    ring
  · obtain ⟨h1, h2⟩ := abs_le.mp hs
    rw [profile, min_eq_right h2, max_eq_right h1]
  · rw [profile, min_eq_left hs, max_eq_right (by norm_num), mul_one, Real.sin_pi_div_two]

/-- The derivative of `s ↦ sin(π s / 2)` is `(π/2) cos(π s / 2)`. -/
theorem hasDerivAt_sin_half (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / 2))
      (Real.pi / 2 * Real.cos (Real.pi * s / 2)) s := by
  have := (((hasDerivAt_id s).const_mul Real.pi).div_const 2).sin
  simp only [id_eq, mul_one] at this
  convert this using 1
  ring

/-- A function with the same one-sided derivative from the left and from the right at `x`
is differentiable at `x`. -/
theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ} (hl : HasDerivWithinAt f f' (Set.Iic x) x)
    (hr : HasDerivWithinAt f f' (Set.Ici x) x) : HasDerivAt f f' x := by
  have := hl.union hr
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- The values of `profileDeriv`: `(π/2) cos(π s / 2)` on `[-1, 1]` and `0` for `|s| ≥ 1`. -/
theorem profileDeriv_spec :
    (∀ s : ℝ, |s| ≤ 1 → profileDeriv s = Real.pi / 2 * Real.cos (Real.pi * s / 2)) ∧
      ∀ s : ℝ, 1 ≤ |s| → profileDeriv s = 0 := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp hs
    rw [profileDeriv, min_eq_right h2, max_eq_right h1]
  · rcases le_abs'.mp hs with h | h
    · rw [profileDeriv, min_eq_right (by linarith), max_eq_left (by linarith),
        show Real.pi * -1 / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two,
        mul_zero]
    · rw [profileDeriv, min_eq_left h, max_eq_right (by norm_num), mul_one,
        Real.cos_pi_div_two, mul_zero]

/-- **The profile is `C¹`.** It has derivative `profileDeriv s` at every `s`, the derivative is
continuous, `profileDeriv s = (π/2) cos(π s / 2)` on `[-1, 1]`, and `profileDeriv s = 0` for
`|s| ≥ 1`. At `s = ±1` the derivative from the middle, `(π/2) cos(± π/2)`, vanishes and
matches the zero derivative of the constant outside: this is where the choice of the sine
profile, rather than a clamped linear one, is used. -/
theorem hasDerivAt_profile :
    (∀ s : ℝ, HasDerivAt profile (profileDeriv s) s) ∧ ContDiff ℝ 1 profile ∧
      (∀ s : ℝ, |s| ≤ 1 → profileDeriv s = Real.pi / 2 * Real.cos (Real.pi * s / 2)) ∧
      ∀ s : ℝ, 1 ≤ |s| → profileDeriv s = 0 := by
  obtain ⟨hin, hout⟩ := profileDeriv_spec
  -- `profile` agrees with `sin(π s / 2)` on `[-1, 1]`
  have hmid : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → profile s = Real.sin (Real.pi * s / 2) :=
    fun s h1 h2 => (profile_spec s).2.2.1 (abs_le.mpr ⟨h1, h2⟩)
  have hright : ∀ s : ℝ, 1 ≤ s → profile s = 1 := fun s hs => (profile_spec s).2.2.2 hs
  have hleft : ∀ s : ℝ, s ≤ -1 → profile s = -1 := fun s hs => by
    have := (profile_spec (-s)).2.2.2 (by linarith)
    rw [← neg_neg s, (profile_spec (-s)).1, this]
  have hd : ∀ s : ℝ, HasDerivAt profile (profileDeriv s) s := by
    intro s
    rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · rcases lt_trichotomy s (-1) with hs2 | rfl | hs2
      · -- constant `-1` to the left of `-1`
        rw [hout s (by rw [abs_of_neg (by linarith)]; linarith)]
        refine (hasDerivAt_const s (-1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hs2] with t ht using hleft t (le_of_lt ht)
      · -- the corner at `-1`
        rw [hout (-1) (by norm_num)]
        refine hasDerivAt_of_Iic_Ici ?_ ?_
        · refine (hasDerivAt_const (-1 : ℝ) (-1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
            ?_ (hleft (-1) le_rfl)
          filter_upwards [self_mem_nhdsWithin] with t ht using hleft t ht
        · have h0 := (hasDerivAt_sin_half (-1)).hasDerivWithinAt (s := Set.Ici (-1))
          rw [← hin (-1) (by norm_num), hout (-1) (by norm_num)] at h0
          refine h0.congr_of_eventuallyEq ?_ (hmid (-1) le_rfl (by norm_num))
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (-1 : ℝ) < 1 by norm_num))]
            with t ht1 ht2 using hmid t ht1 (le_of_lt ht2)
      · -- the open middle interval
        rw [hin s (abs_le.mpr ⟨le_of_lt hs2, le_of_lt hs1⟩)]
        refine (hasDerivAt_sin_half s).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs2 hs1] with t ht using hmid t (le_of_lt ht.1)
          (le_of_lt ht.2)
    · -- the corner at `1`
      rw [hout 1 (by norm_num)]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have h0 := (hasDerivAt_sin_half 1).hasDerivWithinAt (s := Set.Iic 1)
        rw [← hin 1 (by norm_num), hout 1 (by norm_num)] at h0
        refine h0.congr_of_eventuallyEq ?_ (hmid 1 (by norm_num) le_rfl)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num))]
          with t ht1 ht2 using hmid t (le_of_lt ht2) ht1
      · refine (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
          ?_ (hright 1 le_rfl)
        filter_upwards [self_mem_nhdsWithin] with t ht using hright t ht
    · -- constant `1` to the right of `1`
      rw [hout s (by rw [abs_of_pos (by linarith)]; linarith)]
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with t ht using hright t (le_of_lt ht)
  refine ⟨hd, ?_, hin, hout⟩
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (hd s).differentiableAt, ?_⟩
  rw [show deriv profile = profileDeriv from funext fun s => (hd s).deriv]
  unfold profileDeriv
  fun_prop

/-- **Flux of the slab field through the two faces.** Let `X₃(x, z) = η(x) ζ(z) f(z / a)` be
the vertical component of a test field, where `η` is a horizontal cutoff, `ζ = 1` on
`[-1, 1]` is a vertical cutoff, `f = profile` and `a` is the vertical scale. For the slab of
half-gap `h` with `0 ≤ h ≤ 1` (so both faces `z = ± h` lie where `ζ = 1`), the integrand of
the boundary flux is
`X₃(x, h) - X₃(x, -h) = 2 f(h / a) η(x)`, by the oddness of `f`. -/
theorem slab_flux (η ζ : ℝ → ℝ) (a h x : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hζ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ζ z = 1) :
    η x * ζ h * profile (h / a) - η x * ζ (-h) * profile (-h / a) =
      2 * profile (h / a) * η x := by
  rw [hζ h ⟨by linarith, h1⟩, hζ (-h) ⟨by linarith, by linarith⟩, neg_div,
    (profile_spec _).1]
  ring

/-- **Readings of the slab flux.** These are the values of the face flux and slope divided by
the horizontal cutoff `η(x)`, i.e. per unit of `∫_Q η`, or the values where `η(x) = 1` (the
actual face difference is `2 η(x) f(h/a)`, and it vanishes where `η = 0`). With the fixed scale
`a = 1`, the face flux density `2 f(h)` equals `1` at the half-gap `h = 1/3` and tends to `0` as
`h ↓ 0`: a fixed field cannot see the faces of a disappearing slab. With the adjusted scale
`a = h > 0` the density is `2 f(1) = 2`, the full face area per unit of `∫_Q η`, but the
vertical slope of `z ↦ f(z / h)` at the centre `z = 0` is `π / (2h)` (times `η(x)` for the
field), which blows up as `h ↓ 0`. -/
theorem slab_flux_readings :
    2 * profile (1 / 3) = 1 ∧ (∀ h : ℝ, 0 < h → 2 * profile (h / h) = 2) ∧
      Filter.Tendsto (fun h : ℝ => 2 * profile h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ h : ℝ, 0 < h → HasDerivAt (fun z : ℝ => profile (z / h)) (Real.pi / (2 * h)) 0 := by
  obtain ⟨hd, -, -, -⟩ := hasDerivAt_profile
  refine ⟨?_, fun h hh => ?_, ?_, fun h hh => ?_⟩
  · rw [(profile_spec _).2.2.1 (by rw [abs_of_pos (by norm_num)]; norm_num),
      show Real.pi * (1 / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
    norm_num
  · rw [div_self hh.ne', (profile_spec 1).2.2.2 le_rfl]
    norm_num
  · have hc : Continuous profile := by
      unfold profile
      fun_prop
    have h0 : profile 0 = 0 := by norm_num [profile]
    have := (hc.tendsto 0).const_mul 2
    rw [h0, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have := (hd (id (0 : ℝ) / h)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const h)
    refine this.congr_deriv ?_
    have hp : profileDeriv (id (0 : ℝ) / h) = Real.pi / 2 := by norm_num [profileDeriv]
    rw [hp]
    field_simp

/-- **Forced steepness.** Let `S` be a set of finite measure at most `2h` (the slab of
half-gap `h` in a unit window), and let `f` (the divergence of a test field) satisfy
`|f| ≤ M` on `S`. If the flux `∫_S f` is at least `1`, then `M ≥ 1 / (2h)`. The finiteness of
`μ S` is needed: on a set of infinite measure `μ.real S = 0`, and a unit flux from `|f| ≤ 1`
on a subset of measure `1` would violate the conclusion for small `h` (not proved here). -/
theorem steep_of_flux {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (f : α → ℝ) (h M : ℝ) (hh : 0 < h) (hS : μ S < ⊤) (hvol : μ.real S ≤ 2 * h)
    (hf : ∀ x ∈ S, |f x| ≤ M) (hflux : 1 ≤ ∫ x in S, f x ∂μ) : 1 / (2 * h) ≤ M := by
  have h1 := norm_setIntegral_le_of_norm_le_const (C := M) hS
    (fun x hx => by rw [Real.norm_eq_abs]; exact hf x hx)
  rw [Real.norm_eq_abs] at h1
  have h2 : 1 ≤ M * μ.real S := hflux.trans ((le_abs_self _).trans h1)
  have hμ : 0 ≤ μ.real S := measureReal_nonneg
  have hM : 0 ≤ M := by
    by_contra hM
    nlinarith [not_le.mp hM]
  have h3 : 1 ≤ M * (2 * h) := h2.trans (mul_le_mul_of_nonneg_left hvol hM)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Gram matrix of a graph.** For the graph map `y ↦ (y, b(y))` with gradient `p = ∇b(y)`,
the Jacobian is the `(m + 1) × m` matrix `J` with rows `1` (the identity) and `pᵀ`. Its Gram
matrix is `Jᵀ J = 1 + p pᵀ`, and `det (1 + p pᵀ) = 1 + |p|²` (the matrix determinant lemma),
so the area factor of the graph is `√(1 + |∇b|²)`. -/
theorem graph_gram_det (m : ℕ) (p : Fin m → ℝ) :
    (fromRows (1 : Matrix (Fin m) (Fin m) ℝ) (replicateRow (Fin 1) p))ᵀ *
        fromRows (1 : Matrix (Fin m) (Fin m) ℝ) (replicateRow (Fin 1) p) = 1 + vecMulVec p p ∧
      det (1 + vecMulVec p p) = 1 + ∑ i, p i ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [transpose_fromRows, fromCols_mul_fromRows, transpose_one, Matrix.one_mul,
      transpose_replicateRow, vecMulVec_eq (Fin 1)]
    rfl
  · rw [vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, sq]

/-- **Rational dust.** In `ℝⁿ` with `n ≥ 1`, Lebesgue measure has no atoms, so the integral of
any function over a countable set vanishes. Applied to `F = div X`, every flux of the rational
points of a ball is `0`; the consequences that their perimeter is `0` while their topological
boundary is the whole closed ball are not stated here. The hypothesis `n ≠ 0` is needed: `ℝ⁰` is
a single point of measure `1` (not proved here). -/
theorem setIntegral_countable_eq_zero (n : ℕ) (hn : n ≠ 0) (E : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (hE : E.Countable) : ∫ x in E, F x = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact setIntegral_measure_zero F (hE.measure_zero volume)

/-- **The estimate in the lower semicontinuity proof.** If `u` is integrable on `K` (for
instance `u = χ_{E_j} - χ_E` on a compact `K`) and `|g| ≤ M` everywhere (for instance
`g = div X` and `M = ‖div X‖_∞`), then `|∫_K u g| ≤ M ∫_K |u|`. This is the step that makes
`∫_{E_j} div X` converge to `∫_E div X` when `χ_{E_j} → χ_E` in `L¹(K)`; that limit and the
lower semicontinuity itself are not proved here. -/
theorem abs_setIntegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (K : Set α)
    (u g : α → ℝ) (M : ℝ) (hu : IntegrableOn u K μ) (hg : ∀ x, |g x| ≤ M) :
    |∫ x in K, u x * g x ∂μ| ≤ M * ∫ x in K, |u x| ∂μ := by
  have hb : Integrable (fun x => M * |u x|) (μ.restrict K) := hu.abs.const_mul M
  have := norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _))
  rwa [Real.norm_eq_abs, integral_const_mul] at this

end RicciFlow.MeasureTheory.SlabPerimeter
