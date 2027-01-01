/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Horizontal disks sliding in the unit ball: the free-boundary first variation

Let `B ⊂ ℝ³` be the closed unit ball and `S = ∂B` the unit sphere (the *wall*). For a height
`h` with `|h| < 1` let `D_h = B ∩ {z = h}` be the horizontal disk at height `h`. Its rim is the
circle of radius `ρ(h) = √(1 - h²)` on `S`, and its area is `A(h) = π ρ(h)² = π (1 - h²)`.

Moving the disk up keeps its rim on the wall. In the meridian half-plane with coordinates
`(r, z)` the rim point is `p = (ρ, h)`, and its velocity is `V = (ρ'(h), 1) = (-h/ρ, 1)`. This
velocity is tangent to the wall (`V · p = 0`), and its component along the outward conormal of
the disk, `ν = e_r = (1, 0)`, is `-h/ρ`. Every `D_h` is flat, so the interior term of the
first variation vanishes and only the boundary term remains:
`A'(h) = ∫_{∂D_h} V · ν ds = 2πρ · (-h/ρ) = -2πh`.

What this file proves.

* `hasDerivAt_rimRadius`: `ρ'(h) = -h/ρ(h)` for `|h| < 1`.
* `latitude_firstVariation`: `A'(h) = 2πρ(h) · (-h/ρ(h)) = -2πh`, and `V · p = 0`.
* `latitude_stationary_unstable`: `A'(h) = 0` only at the equator `h = 0`; `A''(0) = -2π < 0`;
  `A(h) → 0` as `h → 1⁻`; and `A(h) > 0` for `|h| < 1`. So the equatorial disk is stationary
  among these disks but neither stable nor a minimizer: their areas have infimum `0`.
* `inner_wallField`: the field `X(p) = e_z - p_z p` on `ℝ³` satisfies
  `⟨p, X(p)⟩ = p_z (1 - |p|²)`, so it is tangent to the unit sphere along the sphere.
* `hasDerivAt_flowHeight_flowRadius`, `hasDerivAt_wallFlow`, `wallFlow_initial`: the flow of
  `X` from the rim of `D_h`. With `s = t + artanh h`, the height is `z(t) = tanh s`, the radius
  is `r(t) = sech s`, and a horizontal vector `u₀` is carried to `(r(t)/r(0)) u₀ + z(t) e_z`.
  At `t = 0` the height moves at speed `1 - h²`, and after dividing by it the rim moves
  horizontally at speed `-h ρ / (1 - h²) = -h/ρ`, the conormal speed above.
* `inner_horizontalConormal`, `horizontalConormal_eq_self`: for a rim point `p` on the sphere,
  the disk's outward conormal `ν` (the unit horizontal radial vector) satisfies
  `⟨ν, p⟩ = ρ(p_z)`; at the equator `ν = p`, the wall's normal. (That `ρ(p_z) < 1` away from
  the equator is elementary and not stated separately here.) The identity holds algebraically
  for every unit `p`, but `ν` is a unit conormal, and `⟨ν, p⟩` an angle cosine, only for
  `|p_z| < 1`: at the poles `p = ±e_z` the horizontal section collapses to a point and
  `horizontalConormal p = 0`.
* `inner_starProjection_self`: pointwise step of the orthogonality criterion. If `K` is the
  wall's tangent plane and `P` the orthogonal projection onto `K`, then
  `⟨Pν, ν⟩ = |Pν|²`, which vanishes exactly when `ν ⊥ K`.
* `eq_zero_of_intervalIntegral_eq_zero`: the integrated step. A continuous function that is
  nonnegative on `[0, L]`, `L > 0`, with zero integral, vanishes on `[0, L]`.

Not proved here: the general first-variation formula for surfaces with boundary on a wall, and
the identification of `A'(h)` with an integral over the rim. The file checks the explicit
quantities that enter that formula for the disks `D_h`.

Source: Differential Geometry Stacks Project, geometric measure theory,
`threetheorems/geometric-measure-theory/sliding-rim.html` (`#family`, `#conormal`, `#edge-rate`,
`#field`, `#equator`, `#criterion`, `#angle`).
-/

namespace RicciFlow.MeasureTheory.SlidingRim

noncomputable section

/-- Euclidean three-space `ℝ³`, with coordinates indexed by `Fin 3`; index `2` is the vertical
coordinate `z`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The radius `ρ(h) = √(1 - h²)` of the rim circle of the horizontal disk at height `h` in the
unit ball. It is positive for `|h| < 1`. -/
def rimRadius (h : ℝ) : ℝ := Real.sqrt (1 - h ^ 2)

/-- The area `A(h) = π (1 - h²) = π ρ(h)²` of the horizontal disk at height `h` in the unit
ball (meaningful for `|h| ≤ 1`). -/
def latitudeArea (h : ℝ) : ℝ := Real.pi * (1 - h ^ 2)

/-- The upward unit vector `e_z`, the last standard basis vector of `ℝ³`. -/
def ez : E3 := EuclideanSpace.single 2 1

/-- The wall-tangent field `X(p) = e_z - p_z p`. Along the unit sphere it is the tangential part
of `e_z`: `⟨p, X(p)⟩ = p_z (1 - |p|²)` (`inner_wallField`). -/
def wallField (p : E3) : E3 := ez - p 2 • p

/-- The height `z(t) = tanh (t + artanh h)` of the rim under the flow of `X`, started at
height `h` (for `|h| < 1`, `z(0) = h`). -/
def flowHeight (h t : ℝ) : ℝ := Real.tanh (t + Real.artanh h)

/-- The rim radius `r(t) = 1 / cosh (t + artanh h) = sech (t + artanh h)` under the flow of `X`
(for `|h| < 1`, `r(0) = ρ(h)` and `z(t)² + r(t)² = 1`). -/
def flowRadius (h t : ℝ) : ℝ := 1 / Real.cosh (t + Real.artanh h)

/-- The flow line of `X` through the rim point `u₀ + h e_z`, where `u₀` is horizontal:
`γ(t) = (r(t)/r(0)) u₀ + z(t) e_z`. The horizontal part keeps its direction. -/
def wallFlow (h : ℝ) (u₀ : E3) (t : ℝ) : E3 :=
  (flowRadius h t / flowRadius h 0) • u₀ + flowHeight h t • ez

/-- The outward conormal, at a rim point `p`, of the horizontal disk through `p`: the unit
vector in the direction of the horizontal part `p - p_z e_z` (it is `0` if that part is `0`). -/
def horizontalConormal (p : E3) : E3 := ‖p - p 2 • ez‖⁻¹ • (p - p 2 • ez)

lemma one_sub_sq_pos {h : ℝ} (hh : |h| < 1) : 0 < 1 - h ^ 2 := by
  have := (sq_lt_one_iff_abs_lt_one h).mpr hh
  linarith

lemma rimRadius_pos {h : ℝ} (hh : |h| < 1) : 0 < rimRadius h :=
  Real.sqrt_pos.mpr (one_sub_sq_pos hh)

lemma hasDerivAt_one_sub_sq (h : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * h)) h := by
  have := (hasDerivAt_pow 2 h).const_sub 1
  convert this using 1
  norm_num

/-- **The rim radius moves at rate `-h/ρ`.** For `|h| < 1`, the radius `ρ(h) = √(1 - h²)` of
the rim of the disk at height `h` has derivative `ρ'(h) = -h/ρ(h)`. The hypothesis `|h| < 1`
gives `1 - h² > 0`, which is needed for the square root to be differentiable. -/
theorem hasDerivAt_rimRadius {h : ℝ} (hh : |h| < 1) :
    HasDerivAt rimRadius (-h / rimRadius h) h := by
  have h2 := (hasDerivAt_one_sub_sq h).sqrt (one_sub_sq_pos hh).ne'
  refine h2.congr_deriv ?_
  rw [rimRadius]
  ring

/-- **First variation of the sliding disks.** For `|h| < 1`:
the area `A(h) = π(1 - h²)` has derivative equal to the boundary term
`(length of the rim) × (conormal speed) = 2πρ(h) · (-h/ρ(h))`; this equals `-2πh`; and the
meridian velocity `V = (-h/ρ, 1)` of the rim point `p = (ρ, h)` is tangent to the wall,
`V · p = 0`. The hypothesis `|h| < 1` gives `ρ(h) ≠ 0`, used to cancel `ρ`. -/
theorem latitude_firstVariation {h : ℝ} (hh : |h| < 1) :
    HasDerivAt latitudeArea (2 * Real.pi * rimRadius h * (-h / rimRadius h)) h ∧
      2 * Real.pi * rimRadius h * (-h / rimRadius h) = -2 * Real.pi * h ∧
      -h / rimRadius h * rimRadius h + 1 * h = 0 := by
  have hρ : rimRadius h ≠ 0 := (rimRadius_pos hh).ne'
  have hval : 2 * Real.pi * rimRadius h * (-h / rimRadius h) = -2 * Real.pi * h := by
    rw [mul_assoc, mul_div_assoc', mul_comm (rimRadius h) (-h), mul_div_assoc, div_self hρ]
    ring
  refine ⟨?_, hval, ?_⟩
  · rw [hval]
    exact ((hasDerivAt_one_sub_sq h).const_mul Real.pi).congr_deriv (by ring)
  · rw [div_mul_cancel₀ _ hρ]
    ring

lemma hasDerivAt_latitudeArea (x : ℝ) : HasDerivAt latitudeArea (-2 * Real.pi * x) x :=
  ((hasDerivAt_one_sub_sq x).const_mul Real.pi).congr_deriv (by ring)

lemma deriv_latitudeArea : deriv latitudeArea = fun x => -2 * Real.pi * x :=
  funext fun x => (hasDerivAt_latitudeArea x).deriv

/-- **The equator is the only stationary disk, and it is unstable.**
(1) `A'(h) = -2πh` vanishes exactly at `h = 0`. (2) `A''(0) = -2π`, which is negative. (3) As
`h → 1⁻` the area `A(h) → 0`. (4) `A(h) > 0` for `|h| < 1`. So among the disks `D_h` the
equatorial disk is stationary but not stable, and not a minimizer: the infimum of the areas is
`0` and is not attained. -/
theorem latitude_stationary_unstable :
    (∀ h : ℝ, deriv latitudeArea h = 0 ↔ h = 0) ∧
      deriv (deriv latitudeArea) 0 = -2 * Real.pi ∧ deriv (deriv latitudeArea) 0 < 0 ∧
      Filter.Tendsto latitudeArea (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
      ∀ h : ℝ, |h| < 1 → 0 < latitudeArea h := by
  have h2 : deriv (deriv latitudeArea) 0 = -2 * Real.pi := by
    rw [deriv_latitudeArea]
    exact ((hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi)).deriv.trans (mul_one _)
  refine ⟨fun h => ?_, h2, ?_, ?_, fun h hh => mul_pos Real.pi_pos (one_sub_sq_pos hh)⟩
  · rw [deriv_latitudeArea]
    constructor
    · intro hx
      rcases mul_eq_zero.mp hx with h0 | h0
      · have := Real.pi_pos
        linarith
      · exact h0
    · rintro rfl
      exact mul_zero _
  · rw [h2]
    have := Real.pi_pos
    linarith
  · have hc : Continuous latitudeArea := by
      unfold latitudeArea
      fun_prop
    have h0 : latitudeArea 1 = 0 := by
      rw [latitudeArea]
      ring
    rw [← h0]
    exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds

lemma inner_ez_left (p : E3) : inner ℝ ez p = p 2 := by
  rw [ez, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

lemma inner_ez_right (p : E3) : inner ℝ p ez = p 2 := by
  rw [ez, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

lemma ez_two : ez 2 = 1 := by
  simp [ez]

/-- **The wall field is tangent to the sphere.** For every `p ∈ ℝ³`,
`⟨p, X(p)⟩ = p_z (1 - |p|²)` where `X(p) = e_z - p_z p`. In particular `⟨p, X(p)⟩ = 0` when
`|p| = 1`, so `X` is tangent to the unit sphere there and its flow keeps rim points on the
wall. (By contrast `⟨p, e_z⟩ = p_z`, so the vertical field alone is not tangent.) -/
theorem inner_wallField (p : E3) : inner ℝ p (wallField p) = p 2 * (1 - ‖p‖ ^ 2) := by
  rw [wallField, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_ez_right]
  ring

/-- **The scalar flow of the wall field.** With `s = t + artanh h`, the height `z(t) = tanh s`
and the radius `r(t) = sech s` satisfy `z' = 1 - z²` and `r' = -z r`; these are the vertical
and (radial) horizontal components of `X(p) = e_z - p_z p`. No hypothesis on `h` is needed
(`artanh` is defined everywhere, with junk values outside `(-1, 1)`). -/
theorem hasDerivAt_flowHeight_flowRadius (h t : ℝ) :
    HasDerivAt (flowHeight h) (1 - flowHeight h t ^ 2) t ∧
      HasDerivAt (flowRadius h) (-flowHeight h t * flowRadius h t) t := by
  have hs : HasDerivAt (fun y : ℝ => y + Real.artanh h) 1 t := (hasDerivAt_id' t).add_const _
  have hc : Real.cosh (t + Real.artanh h) ≠ 0 := (Real.cosh_pos _).ne'
  have hc2 : Real.cosh (t + Real.artanh h) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hsinh := hs.sinh
  have hcosh := hs.cosh
  constructor
  · have hz : flowHeight h = fun y => Real.sinh (y + Real.artanh h) /
        Real.cosh (y + Real.artanh h) := by
      funext y
      rw [flowHeight, Real.tanh_eq_sinh_div_cosh]
    rw [hz]
    refine (hsinh.div hcosh hc).congr_deriv ?_
    beta_reduce
    rw [div_eq_iff hc2, sub_mul, div_pow, div_mul_cancel₀ _ hc2]
    ring
  · refine ((hasDerivAt_const t (1 : ℝ)).div hcosh hc).congr_deriv ?_
    rw [flowHeight, flowRadius, Real.tanh_eq_sinh_div_cosh, div_eq_iff hc2]
    field_simp
    ring

/-- **The flow line of the wall field.** For a horizontal vector `u₀` (`u₀_z = 0`), the curve
`γ(t) = (r(t)/r(0)) u₀ + z(t) e_z` solves `γ' = X(γ)`. The hypothesis `u₀_z = 0` is used to
compute `γ(t)_z = z(t)`. -/
theorem hasDerivAt_wallFlow (h : ℝ) {u₀ : E3} (hu : u₀ 2 = 0) (t : ℝ) :
    HasDerivAt (wallFlow h u₀) (wallField (wallFlow h u₀ t)) t := by
  obtain ⟨hz, hr⟩ := hasDerivAt_flowHeight_flowRadius h t
  have hd := ((hr.div_const (flowRadius h 0)).smul_const u₀).add (hz.smul_const ez)
  have h2 : wallFlow h u₀ t 2 = flowHeight h t := by
    simp [wallFlow, hu, ez_two]
  refine hd.congr_deriv ?_
  rw [wallField, h2, wallFlow]
  module

/-- **Starting the flow at the rim of `D_h`.** For `|h| < 1`: the flow starts at height
`z(0) = h` with radius `r(0) = ρ(h)`; the flow line through `u₀ + h e_z` starts there; the flow
stays on the unit sphere's meridian circle, `z(t)² + r(t)² = 1`; and the ratio of the
horizontal speed `r'(0) = -z(0) r(0)` to the height speed `z'(0) = 1 - z(0)²` is `-h/ρ(h)`,
the conormal speed of `hasDerivAt_rimRadius`. The hypothesis `|h| < 1` is used for
`tanh (artanh h) = h`, `cosh (artanh h) = 1/ρ(h)` and `ρ(h) ≠ 0`. -/
theorem wallFlow_initial {h : ℝ} (hh : |h| < 1) :
    flowHeight h 0 = h ∧ flowRadius h 0 = rimRadius h ∧
      (∀ u₀ : E3, wallFlow h u₀ 0 = u₀ + h • ez) ∧
      (∀ t : ℝ, flowHeight h t ^ 2 + flowRadius h t ^ 2 = 1) ∧
      -(flowHeight h 0 * flowRadius h 0) / (1 - flowHeight h 0 ^ 2) = -h / rimRadius h := by
  have hmem : h ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hh
  have hρ : rimRadius h ≠ 0 := (rimRadius_pos hh).ne'
  have hz0 : flowHeight h 0 = h := by
    rw [flowHeight, zero_add, Real.tanh_artanh hmem]
  have hr0 : flowRadius h 0 = rimRadius h := by
    rw [flowRadius, zero_add, Real.cosh_artanh hmem, one_div_one_div, rimRadius]
  refine ⟨hz0, hr0, fun u₀ => ?_, fun t => ?_, ?_⟩
  · rw [wallFlow, div_self (hr0 ▸ hρ), one_smul, hz0]
  · have hc2 : Real.cosh (t + Real.artanh h) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
    rw [flowHeight, flowRadius, Real.tanh_eq_sinh_div_cosh, div_pow, div_pow, ← add_div,
      one_pow, ← Real.cosh_sq, div_self hc2]
  · rw [hz0, hr0, show 1 - h ^ 2 = rimRadius h ^ 2 from
      (Real.sq_sqrt (one_sub_sq_pos hh).le).symm, div_eq_div_iff (pow_ne_zero 2 hρ) hρ]
    ring

lemma inv_mul_sq (a : ℝ) : a⁻¹ * a ^ 2 = a := by
  rcases eq_or_ne a 0 with ha | ha
  · rw [ha]
    ring
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- **Contact angle of the disk with the wall.** For a point `p` of the unit sphere, the outward
conormal `ν` of the horizontal disk through `p` satisfies `⟨ν, p⟩ = ρ(p_z) = √(1 - p_z²)`.
For `|p_z| < 1`, `ν` is a unit vector and `p` is the unit normal of the wall at `p`, so this is
the cosine of the angle between `ν` and the wall's normal. At the poles `p = ±e_z` the
horizontal section is a point, `ν = 0`, and the identity `0 = 0` has no angle interpretation;
the identity itself holds for every unit `p`. At the equator it is `1`
(`horizontalConormal_eq_self`); that it is less than `1` elsewhere is elementary and not stated
separately here.
The hypothesis `|p| = 1` is used for `|p - p_z e_z|² = 1 - p_z²`. -/
theorem inner_horizontalConormal {p : E3} (hp : ‖p‖ = 1) :
    inner ℝ (horizontalConormal p) p = rimRadius (p 2) := by
  obtain ⟨q, hq⟩ : ∃ q : E3, q = p - p 2 • ez := ⟨_, rfl⟩
  have hezz : inner ℝ ez ez = 1 := by
    rw [inner_ez_left, ez_two]
  have hqp : inner ℝ q p = ‖p‖ ^ 2 - p 2 ^ 2 := by
    rw [hq, inner_sub_left, real_inner_smul_left, inner_ez_left, real_inner_self_eq_norm_sq]
    ring
  have hqez : inner ℝ q ez = 0 := by
    rw [hq, inner_sub_left, real_inner_smul_left, inner_ez_right, hezz]
    ring
  have hqq : ‖q‖ ^ 2 = inner ℝ q p := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hq]
    rw [inner_sub_right, real_inner_smul_right, hqez]
    ring
  have hnq : ‖q‖ = rimRadius (p 2) := by
    rw [← Real.sqrt_sq (norm_nonneg q), hqq, hqp, hp, one_pow, rimRadius]
  rw [horizontalConormal, ← hq, real_inner_smul_left, ← hqq, inv_mul_sq, hnq]

/-- **At the equator the conormal is the wall's normal.** If `|p| = 1` and `p_z = 0`, the
outward conormal of the equatorial disk at `p` is `p` itself, the unit normal of the sphere.
Hence `⟨Y, ν⟩ = 0` for every `Y` tangent to the wall at `p` (immediate; not stated
separately). -/
theorem horizontalConormal_eq_self {p : E3} (hp : ‖p‖ = 1) (hp2 : p 2 = 0) :
    horizontalConormal p = p := by
  rw [horizontalConormal, hp2, zero_smul, sub_zero, hp, inv_one, one_smul]

/-- **Pointwise step of the orthogonality criterion.** Let `K` be a closed subspace (the wall's
tangent plane) with orthogonal projection `P = K.starProjection`, and `ν` a vector (the
conormal). Then `⟨Pν, ν⟩ = |Pν|² ≥ 0`, and it vanishes exactly when `ν ∈ Kᗮ`, i.e. when
`ν` is normal to the wall. This is the pointwise step in showing that a surface stationary for
every wall-tangent variation meets the wall orthogonally; the integration step is
`eq_zero_of_intervalIntegral_eq_zero`, and the first-variation formula itself is not proved
here. -/
theorem inner_starProjection_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : Submodule ℝ F) [K.HasOrthogonalProjection] (ν : F) :
    inner ℝ (K.starProjection ν) ν = ‖K.starProjection ν‖ ^ 2 ∧
      (inner ℝ (K.starProjection ν) ν = 0 ↔ ν ∈ Kᗮ) := by
  have h0 := Submodule.starProjection_inner_eq_zero ν _ (K.starProjection_apply_mem ν)
  rw [inner_sub_left, sub_eq_zero] at h0
  have h1 : inner ℝ (K.starProjection ν) ν = ‖K.starProjection ν‖ ^ 2 := by
    rw [real_inner_comm, h0, real_inner_self_eq_norm_sq]
  refine ⟨h1, ?_⟩
  rw [h1, pow_eq_zero_iff two_ne_zero, norm_eq_zero, Submodule.starProjection_apply_eq_zero_iff]

/-- **Integrated step of the orthogonality criterion.** Let `g` be continuous, nonnegative on
`[0, L]` with `L > 0`, and `∫₀ᴸ g = 0`. Then `g = 0` on `[0, L]`. (Applied to
`g = |Pν|²` along the rim, parametrized by arclength.) Both hypotheses matter: `L > 0` excludes
the one-point interval, and nonnegativity excludes `g = cos` on `[0, 2π]`. Proof: if
`g(s) > 0`, then `g > 0` on a nonempty open subset of `(0, L)`, which has positive length. -/
theorem eq_zero_of_intervalIntegral_eq_zero {g : ℝ → ℝ} {L : ℝ} (hg : Continuous g)
    (hL : 0 < L) (hnonneg : ∀ s ∈ Set.Icc 0 L, 0 ≤ g s) (hint : ∫ s in (0)..L, g s = 0) :
    ∀ s ∈ Set.Icc 0 L, g s = 0 := by
  intro s hs
  by_contra hne
  have hpos : 0 < g s := lt_of_le_of_ne (hnonneg s hs) (Ne.symm hne)
  have hopen : IsOpen {x | 0 < g x} := isOpen_lt continuous_const hg
  have hUo : IsOpen ({x | 0 < g x} ∩ Set.Ioo 0 L) := hopen.inter isOpen_Ioo
  have hUne : ({x | 0 < g x} ∩ Set.Ioo 0 L).Nonempty := by
    have hcl : s ∈ closure (Set.Ioo 0 L) := by
      rw [closure_Ioo hL.ne]
      exact hs
    exact mem_closure_iff.mp hcl _ hopen hpos
  have hμ : 0 < MeasureTheory.volume ({x | 0 < g x} ∩ Set.Ioo 0 L) := hUo.measure_pos _ hUne
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 L)] g := by
    rw [Set.uIoc_of_le hL.le, Filter.EventuallyLE,
      MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx => hnonneg x (Set.Ioc_subset_Icc_self hx)
  have hsub : {x | 0 < g x} ∩ Set.Ioo 0 L ⊆ Function.support g ∩ Set.Ioc 0 L :=
    fun x hx => ⟨hx.1.ne', Set.Ioo_subset_Ioc_self hx.2⟩
  have hgt := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn
    (hg.intervalIntegrable 0 L)).mpr ⟨hL, hμ.trans_le (MeasureTheory.measure_mono hsub)⟩
  rw [hint] at hgt
  exact lt_irrefl _ hgt

end

end RicciFlow.MeasureTheory.SlidingRim
