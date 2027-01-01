/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import RicciFlow.Geometry.Surface.TwoDiskPerimeter

/-!
# One-sided slopes of the two-disk perimeter at the collision radius

Source: the Cohn–Vossen lesson, collision events and the `throughEvents` step
(`threetheorems/riemannian-geometry/foundations/gauss-bonnet/cohn-vossen.html#events`, also
`#lean-throughEvents` and `#polar`), request #49.

Two closed disks of radius `s` have centres `D > 0` apart. Write
`L(s) = 4s(π − α(s))` for the exposed perimeter of their union and
`B(s) = 2πs² − 2s²α(s) + (D/2)√(4s² − D²)` for its area, where `α(s) = arccos (D/(2s))` is the
half-angle (see `RicciFlow.Geometry.Surface.TwoDiskPerimeter`). The closed disks first touch
at the collision radius `s₀ = D/2`, where they share the midpoint of the centres. For
`0 < s ≤ s₀` their interiors are disjoint, `α = 0`, `L = 4πs` and `B = 2πs²`. Above contact the
argument `D/(2s)` of `arccos` lies in `(0, 1)`. For `s > s₀`, `L′(s) = L(s)/s − 4D/√(4s² − D²)`.

We prove:
* **Left slope** (`hasDerivWithinAt_perimeter_Iic`): `L` has derivative `4π` at `s₀` within
  `(−∞, s₀]`, because `L = 4πs` on `(0, s₀]`.
* **Rate of the right slope** (`tendsto_sqrt_mul_deriv_perimeter`):
  `√h · L′(s₀ + h) → −2√D` as `h ↓ 0`. At `s = s₀ + h` we have `4s² − D² = 4h(D + h)`, so the
  corner term is `√h · 4D/√(4h(D + h)) = 2D/√(D + h) → 2√D`, while `√h · L(s)/s → 0` because
  `L(s)/s → 4π` stays bounded. So the right slope blows up like `−2√D/√h`. (Equivalently,
  `t ↦ L(s₀ + t²)` has right derivative `−4√D` at `0`: for `t > 0` its derivative is
  `2t L′(s₀ + t²) → −4√D`; with `h = t²` this is the square-root expansion below.)
* **Upper slope bound off the event** (`deriv_perimeter_le`): `L′(s) ≤ 4π` for `s > 0`,
  `s ≠ s₀`. Below `s₀`, `L′ = 4π`. Above `s₀`, `L(s)/s = 4(π − α) ≤ 4π` since `α ≥ 0`, and the
  corner term `4D/√(4s² − D²)` is positive.
* **Mean-value form** (`perimeter_sub_le`): `L(b) − L(a) ≤ 4π(b − a)` for `0 < a ≤ b`, the
  form used by `throughEvents` (continuity plus an upper derivative bound off a finite set).
  On `[s₀, b]` we use the mean value inequality (`L` is continuous there and differentiable
  inside); on `(0, s₀]` we have equality.
* **The area is differentiable through the collision** (`hasDerivAt_area_collision`,
  `hasDerivAt_area_of_pos`): `B′(s₀) = 2πD = L(s₀)`, so `B′ = L` at every `s > 0`. The left
  derivative comes from `B = 2πs²`; the right one from the continuity of `B` at `s₀` and
  `B′ = L → L(s₀)` as `s ↓ s₀`.

Remarks: no finite lower bound on `L′` survives near `s₀` (the model checks prove this), since
`L(s₀ + h) − L(s₀) ≈ −4√D √h`. Off contact, `B″` tends to `4π` from the left and to `−∞` from
the right of `s₀`, so `B` is `C¹` there but not twice differentiable; this last statement is
not proved here.
-/

namespace RicciFlow.Geometry.Surface.TwoDiskPerimeter

open Real Filter Topology

/-- The perimeter `L(t) = 4t(π − arccos (D/(2t)))` is continuous at every `t ≠ 0`. -/
lemma continuousAt_perimeter {D t : ℝ} (ht : t ≠ 0) : ContinuousAt (perimeter D) t := by
  have hd : ContinuousAt (fun u : ℝ => D / (2 * u)) t :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero two_ne_zero ht)
  have ha : ContinuousAt (fun u => arccos (D / (2 * u))) t :=
    Real.continuous_arccos.continuousAt.comp hd
  exact (continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub ha)

/-- The area `B(t) = 2πt² − 2t² arccos (D/(2t)) + (D/2)√(4t² − D²)` is continuous at every
`t ≠ 0`. -/
lemma continuousAt_area {D t : ℝ} (ht : t ≠ 0) : ContinuousAt (area D) t := by
  have hd : ContinuousAt (fun u : ℝ => D / (2 * u)) t :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero two_ne_zero ht)
  have ha : ContinuousAt (fun u => arccos (D / (2 * u))) t :=
    Real.continuous_arccos.continuousAt.comp hd
  have hq : ContinuousAt (fun u : ℝ => √(4 * u ^ 2 - D ^ 2)) t :=
    (by fun_prop : Continuous fun u : ℝ => √(4 * u ^ 2 - D ^ 2)).continuousAt
  have hp : ContinuousAt (fun u : ℝ => u ^ 2) t := continuousAt_id.pow 2
  exact ((continuousAt_const.mul hp).sub ((continuousAt_const.mul hp).mul ha)).add
    (continuousAt_const.mul hq)

/-- Below the collision radius, `0 < s < D/2`, the perimeter is `4πt` near `s`, so
`L′(s) = 4π`. -/
lemma hasDerivAt_perimeter_of_lt {D s : ℝ} (hs : 0 < s) (h : s < D / 2) :
    HasDerivAt (perimeter D) (4 * π) s := by
  have h' : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * π)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs h] with t ht
  exact (perimeter_area_of_le ht.1 (by linarith [ht.2])).1

/-- Below the collision radius, `0 < s < D/2`, the area is `2πt²` near `s`, so
`B′(s) = 4πs`. -/
lemma hasDerivAt_area_of_lt {D s : ℝ} (hs : 0 < s) (h : s < D / 2) :
    HasDerivAt (area D) (4 * π * s) s := by
  have h' : HasDerivAt (fun t : ℝ => 2 * π * t ^ 2) (4 * π * s) s := by
    convert (hasDerivAt_pow 2 s).const_mul (2 * π) using 1
    push_cast
    ring
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs h] with t ht
  exact (perimeter_area_of_le ht.1 (by linarith [ht.2])).2

/-- **Left slope at the collision.** For `D > 0`, the perimeter `L` has derivative `4π` at
`s₀ = D/2` within `(−∞, s₀]`. Only points of `(0, s₀]` matter, where `L(s) = 4πs` by
`perimeter_area_of_le`; the hypothesis `0 < D` makes `(0, s₀]` a left neighbourhood of `s₀`. -/
theorem hasDerivWithinAt_perimeter_Iic {D : ℝ} (hD : 0 < D) :
    HasDerivWithinAt (perimeter D) (4 * π) (Set.Iic (D / 2)) (D / 2) := by
  have h : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) (D / 2) := by
    simpa using (hasDerivAt_id (D / 2)).const_mul (4 * π)
  refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioc_mem_nhdsLE (by linarith : (0 : ℝ) < D / 2)] with t ht
    exact (perimeter_area_of_le ht.1 (by linarith [ht.2])).1
  · exact (perimeter_area_of_le (by linarith) (by linarith)).1

/-- **Rate of the right slope at the collision.** For `D > 0`,
`√h · L′(D/2 + h) → −2√D` as `h ↓ 0`. For `h > 0`, `4(D/2 + h)² − D² = 4h(D + h)`, so
`√h · L′(D/2 + h) = √h · L(s)/s − 2D/√(D + h)` with `s = D/2 + h`. The first term tends to `0`
because `L` is continuous at `D/2 ≠ 0`, and the second to `2D/√D = 2√D`. -/
theorem tendsto_sqrt_mul_deriv_perimeter {D : ℝ} (hD : 0 < D) :
    Tendsto (fun h => √h * deriv (perimeter D) (D / 2 + h)) (𝓝[>] 0) (𝓝 (-2 * √D)) := by
  have hev : (fun h => √h * deriv (perimeter D) (D / 2 + h)) =ᶠ[𝓝[>] 0]
      fun h => √h * (perimeter D (D / 2 + h) / (D / 2 + h)) - 2 * D / √(D + h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    rw [(hasDerivAt_perimeter hD (by linarith)).deriv]
    have hsq : √(4 * (D / 2 + h) ^ 2 - D ^ 2) = 2 * √h * √(D + h) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * √h * √(D + h))]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hh'.le, Real.sq_sqrt (by linarith)]
      ring
    have h1 : 0 < √h := Real.sqrt_pos.2 hh'
    have h2 : 0 < √(D + h) := Real.sqrt_pos.2 (by linarith)
    rw [hsq]
    field_simp
    ring
  have hc : ContinuousAt
      (fun h => √h * (perimeter D (D / 2 + h) / (D / 2 + h)) - 2 * D / √(D + h)) 0 := by
    have hs : ContinuousAt (fun h : ℝ => D / 2 + h) 0 := continuousAt_const.add continuousAt_id
    have hL : ContinuousAt (fun h => perimeter D (D / 2 + h)) 0 :=
      (continuousAt_perimeter (by linarith : D / 2 ≠ 0)).comp_of_eq hs (by simp)
    have hr : ContinuousAt (fun h : ℝ => √(D + h)) 0 :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
    refine (Real.continuous_sqrt.continuousAt.mul (hL.div hs ?_)).sub
      (continuousAt_const.div hr ?_)
    · simp only [add_zero]
      linarith
    · simp only [add_zero]
      exact (Real.sqrt_pos.2 hD).ne'
  have h0 : √(0 : ℝ) * (perimeter D (D / 2 + 0) / (D / 2 + 0)) - 2 * D / √(D + 0) =
      -2 * √D := by
    rw [Real.sqrt_zero, zero_mul, zero_sub, add_zero, mul_div_assoc, Real.div_sqrt]
    ring
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0] at ht
  exact ht.congr' hev.symm

/-- **Upper slope bound off the collision.** For `D > 0`, `s > 0` and `s ≠ D/2`,
`L′(s) ≤ 4π`. For `s < D/2`, `L′(s) = 4π` (`hasDerivAt_perimeter_of_lt`). For `s > D/2`,
`L′(s) = L(s)/s − 4D/√(4s² − D²)` where `L(s)/s = 4(π − α) ≤ 4π` because `α = arccos (·) ≥ 0`,
and the corner term is nonnegative. -/
theorem deriv_perimeter_le {D s : ℝ} (hD : 0 < D) (hs : 0 < s) (hne : s ≠ D / 2) :
    deriv (perimeter D) s ≤ 4 * π := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [(hasDerivAt_perimeter_of_lt hs h).deriv]
  · rw [(hasDerivAt_perimeter hD (by linarith)).deriv]
    have h1 : perimeter D s / s = 4 * (π - halfAngle D s) := by
      unfold perimeter
      field_simp
    have h2 : 0 ≤ halfAngle D s := arccos_nonneg _
    have h3 : 0 ≤ 4 * D / √(4 * s ^ 2 - D ^ 2) := by positivity
    rw [h1]
    linarith

/-- **Mean-value form of the slope bound.** For `D > 0` and `0 < a ≤ b`,
`L(b) − L(a) ≤ 4π(b − a)`. On `[D/2, ∞)` the perimeter is continuous (`continuousAt_perimeter`)
and differentiable inside with `L′ ≤ 4π` (`deriv_perimeter_le`), so the mean value inequality
applies there; on `(0, D/2]`, `L(s) = 4πs` gives equality. When `a < D/2 < b` we add the two
pieces. -/
theorem perimeter_sub_le {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (hab : a ≤ b) :
    perimeter D b - perimeter D a ≤ 4 * π * (b - a) := by
  have hc : ContinuousOn (perimeter D) (Set.Ici (D / 2)) := fun t ht =>
    (continuousAt_perimeter (by linarith [Set.mem_Ici.1 ht] : t ≠ 0)).continuousWithinAt
  have hd : DifferentiableOn ℝ (perimeter D) (interior (Set.Ici (D / 2))) := by
    rw [interior_Ici]
    intro t ht
    exact (hasDerivAt_perimeter hD (by linarith [Set.mem_Ioi.1 ht])).differentiableAt
      |>.differentiableWithinAt
  have hle : ∀ x ∈ interior (Set.Ici (D / 2)), deriv (perimeter D) x ≤ 4 * π := by
    rw [interior_Ici]
    intro t ht
    exact deriv_perimeter_le hD (by linarith [Set.mem_Ioi.1 ht]) (Set.mem_Ioi.1 ht).ne'
  have hmv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici (D / 2)) hc hd hle
  have hL : ∀ t, 0 < t → t ≤ D / 2 → perimeter D t = 4 * π * t := fun t ht h =>
    (perimeter_area_of_le ht (by linarith)).1
  rcases le_total b (D / 2) with hb | hb
  · rw [hL b (by linarith) hb, hL a ha (hab.trans hb)]
    exact le_of_eq (by ring)
  rcases le_total (D / 2) a with ha' | ha'
  · exact hmv a ha' b hb hab
  · have h1 := hmv (D / 2) (Set.mem_Ici.2 le_rfl) b hb hb
    have h2 := hL a ha ha'
    have h3 := hL (D / 2) (by linarith) le_rfl
    linarith

/-- **The area is differentiable at the collision.** For `D > 0`, `B′(D/2) = 2πD`, which is
`L(D/2)`. From the left, `B(s) = 2πs²` on `(0, D/2]`, with derivative `4π · D/2 = 2πD`. From the
right, `B` is continuous at `D/2`, differentiable on `(D/2, ∞)` with `B′ = L`
(`hasDerivAt_area`), and `L(s) → L(D/2) = 2πD` (`collision`), so the one-sided derivative
extends. -/
theorem hasDerivAt_area_collision {D : ℝ} (hD : 0 < D) :
    HasDerivAt (area D) (2 * π * D) (D / 2) := by
  have hL : perimeter D (D / 2) = 2 * π * D := (collision hD).1
  have hleft : HasDerivWithinAt (area D) (2 * π * D) (Set.Iic (D / 2)) (D / 2) := by
    have h : HasDerivAt (fun t : ℝ => 2 * π * t ^ 2) (2 * π * D) (D / 2) := by
      convert (hasDerivAt_pow 2 (D / 2)).const_mul (2 * π) using 1
      push_cast
      ring
    refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioc_mem_nhdsLE (by linarith : (0 : ℝ) < D / 2)] with t ht
      exact (perimeter_area_of_le ht.1 (by linarith [ht.2])).2
    · exact (perimeter_area_of_le (by linarith) (by linarith)).2
  have hright : HasDerivWithinAt (area D) (2 * π * D) (Set.Ici (D / 2)) (D / 2) := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi (D / 2)) ?_ ?_
      self_mem_nhdsWithin ?_
    · intro t ht
      exact (hasDerivAt_area hD (by linarith [Set.mem_Ioi.1 ht])).differentiableAt
        |>.differentiableWithinAt
    · exact (continuousAt_area (by linarith : D / 2 ≠ 0)).continuousWithinAt
    · rw [← hL]
      have hev : deriv (area D) =ᶠ[𝓝[>] (D / 2)] perimeter D := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hasDerivAt_area hD (by linarith [Set.mem_Ioi.1 ht])).deriv
      exact (tendsto_congr' hev).2 ((collision hD).2.1.tendsto.mono_left nhdsWithin_le_nhds)
  have h := hleft.union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h

/-- **`B′ = L` at every positive radius.** For `D > 0` and `s > 0`, the area of the union of two
disks of radius `s` with centres `D` apart has derivative `L(s)`: for `s < D/2` both are those
of two disjoint disks (`B′ = 4πs = L`), for `s > D/2` this is `hasDerivAt_area`, and at
`s = D/2` it is `hasDerivAt_area_collision` with `L(D/2) = 2πD`. -/
theorem hasDerivAt_area_of_pos {D s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    HasDerivAt (area D) (perimeter D s) s := by
  rcases lt_trichotomy s (D / 2) with h | rfl | h
  · rw [(perimeter_area_of_le hs (by linarith)).1]
    exact hasDerivAt_area_of_lt hs h
  · rw [(collision hD).1]
    exact hasDerivAt_area_collision hD
  · exact hasDerivAt_area hD (by linarith)

end RicciFlow.Geometry.Surface.TwoDiskPerimeter
