/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Area and perimeter of the union of two equal disks

Source: the Cohn–Vossen lesson, polar argument and collision events
(`threetheorems/riemannian-geometry/foundations/gauss-bonnet/cohn-vossen.html#polar`),
request #49. This is the flat model check of the regular-radius formula
`L′ = ∫ k_g dℓ − Σ 2 tan(β/2)`.

Two closed disks of radius `s` in the Euclidean plane have centres at distance `D > 0`.
They overlap when `D < 2s`. The two boundary circles then cross at two points. Seen from a
centre, the segment to a crossing point makes the angle
`α(s) = arccos (D / (2s)) ∈ (0, π/2)` with the segment joining the centres.
Each circle loses an arc of angle `2α` inside the other disk, so the exposed perimeter is
`L(s) = 2 · s (2π − 2α) = 4s(π − α)`.
The overlap (a lens) has area `2s²α − (D/2)√(4s² − D²)`: two circular segments, each a
sector `s²α` minus a triangle whose base is the full common chord `c = √(4s² − D²)` and whose
height is `D/2`, of area `(1/2) c (D/2) = Dc/4`. So the union has area
`B(s) = 2πs² − 2s²α + (D/2)√(4s² − D²)`.

We prove, for `0 < D < 2s`:
* `B′(s) = L(s)` (`hasDerivAt_area`). The two `α′` terms cancel:
  `α′ = D / (s √(4s² − D²))`, so `−2s²α′ = −2sD/√(4s² − D²)`, while the square-root term
  contributes `+2sD/√(4s² − D²)`.
* `L′(s) = L(s)/s − 4D/√(4s² − D²)` (`hasDerivAt_perimeter`).
* The corner form (`hasDerivAt_perimeter_corners`). The boundary of the union is two circular
  arcs of geodesic curvature `k_g = 1/s` (curving towards the union), with two corners. At a
  corner the boundary turns by `−β`, where `β = π − 2α ∈ (0, π)`; the interior angle is
  `π + β`. Gauss–Bonnet for the union reads `(1/s) L − 2β = 2π`. Moreover
  `tan(β/2) = cot α = D/√(4s² − D²)`, so `L′ = ∫ k_g dℓ − Σ_{2 corners} 2 tan(β/2)`.
* For `0 < s ≤ D/2` the disks have disjoint interiors (they are disjoint for `s < D/2` and
  share the midpoint at `s = D/2`), and the same formulas give
  `L = 4πs`, `B = 2πs²` (`perimeter_area_of_le`), because `arccos x = 0` for `x ≥ 1` and the
  real square root of a negative number is `0` in Mathlib.
* At the collision radius `s = D/2`, `L` is continuous with value `2πD`, but not differentiable
  (`collision`), and `L′(s) → −∞` as `s ↓ D/2` (`tendsto_deriv_perimeter`). Since `L = 4πs`
  for `2s ≤ D`, the left derivative is `4π`; this one-sided derivative is not stated here. On
  the right, write `s = D/2 + h` with `h > 0`; then `sin²(α/2) = h/(D + 2h)`, so
  `α/√h → 2/√D` and `α/h → +∞`. The theorem about `L′(s)` for `s > D/2` is distinct from a
  statement about difference quotients at contact.
-/

namespace RicciFlow.Geometry.Surface.TwoDiskPerimeter

open Real Filter Topology

/-- The half-angle `α = arccos (D / (2s))` subtended at a centre by the segment from that
centre to a crossing point of the two circles, measured from the line of centres. For
`0 < D < 2s` it lies in `(0, π/2)`; for `0 < 2s ≤ D` it is `0`. -/
noncomputable def halfAngle (D s : ℝ) : ℝ := arccos (D / (2 * s))

/-- The exposed perimeter `L(s) = 4s(π − α)` of the union of two disks of radius `s` with
centres `D` apart. -/
noncomputable def perimeter (D s : ℝ) : ℝ := 4 * s * (π - halfAngle D s)

/-- The area `B(s) = 2πs² − 2s²α + (D/2)√(4s² − D²)` of the union of two disks of radius `s`
with centres `D` apart: twice a disk, minus the lens `2s²α − (D/2)√(4s² − D²)`. -/
noncomputable def area (D s : ℝ) : ℝ :=
  2 * π * s ^ 2 - 2 * s ^ 2 * halfAngle D s + D / 2 * √(4 * s ^ 2 - D ^ 2)

/-- The turning defect `β = π − 2α` at each of the two corners of the union. The boundary turns
by `−β` there, so the interior angle of the union is `π + β`. -/
noncomputable def cornerAngle (D s : ℝ) : ℝ := π - 2 * halfAngle D s

/-- For `s > 0`, `√(1 − (D/(2s))²) = √(4s² − D²)/(2s)`. -/
lemma sqrt_one_sub_div_sq {D s : ℝ} (hs : 0 < s) :
    √(1 - (D / (2 * s)) ^ 2) = √(4 * s ^ 2 - D ^ 2) / (2 * s) := by
  rw [show 1 - (D / (2 * s)) ^ 2 = (4 * s ^ 2 - D ^ 2) / (2 * s) ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]

/-- The derivative of the half-angle: `α′(s) = D / (s √(4s² − D²))` for `0 < D < 2s`. The
hypotheses `0 < D < 2s` put the argument `D/(2s)` of `arccos` in `(0, 1)`, where `arccos` is
differentiable. -/
lemma hasDerivAt_halfAngle {D s : ℝ} (hD : 0 < D) (hs : D < 2 * s) :
    HasDerivAt (halfAngle D) (D / (s * √(4 * s ^ 2 - D ^ 2))) s := by
  have hs0 : 0 < s := by linarith
  have hr : 0 < √(4 * s ^ 2 - D ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hu : HasDerivAt (fun t => D / (2 * t)) (-(D / (2 * s ^ 2))) s := by
    have := (hasDerivAt_const s D).div ((hasDerivAt_id' s).const_mul 2) (mul_pos two_pos hs0).ne'
    convert this using 1
    field_simp
    ring
  have h0 : 0 < D / (2 * s) := by positivity
  have h1 : D / (2 * s) ≠ -1 := by linarith
  have h2 : D / (2 * s) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by positivity)]
    linarith
  refine ((Real.hasDerivAt_arccos h1 h2).comp s hu).congr_deriv ?_
  rw [sqrt_one_sub_div_sq hs0]
  field_simp

/-- **Polar formula for two disks.** For `0 < D < 2s`, `B′(s) = L(s)`: the area of the union
grows at the rate of its exposed perimeter. -/
theorem hasDerivAt_area {D s : ℝ} (hD : 0 < D) (hs : D < 2 * s) :
    HasDerivAt (area D) (perimeter D s) s := by
  have hs0 : 0 < s := by linarith
  have hr2 : 0 < 4 * s ^ 2 - D ^ 2 := by nlinarith
  have hr : 0 < √(4 * s ^ 2 - D ^ 2) := Real.sqrt_pos.2 hr2
  have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hq : HasDerivAt (fun t => 4 * t ^ 2 - D ^ 2) (8 * s) s :=
    ((hp.const_mul 4).sub_const (D ^ 2)).congr_deriv (by ring)
  have h := ((hp.const_mul (2 * π)).sub ((hp.const_mul 2).mul (hasDerivAt_halfAngle hD hs))).add
    ((hq.sqrt hr2.ne').const_mul (D / 2))
  refine h.congr_deriv ?_
  simp only [perimeter]
  field_simp
  ring

/-- **Derivative of the perimeter.** For `0 < D < 2s`,
`L′(s) = L(s)/s − 4D/√(4s² − D²)`. -/
theorem hasDerivAt_perimeter {D s : ℝ} (hD : 0 < D) (hs : D < 2 * s) :
    HasDerivAt (perimeter D) (perimeter D s / s - 4 * D / √(4 * s ^ 2 - D ^ 2)) s := by
  have hs0 : 0 < s := by linarith
  have hr : 0 < √(4 * s ^ 2 - D ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h := ((hasDerivAt_id' s).const_mul 4).mul
    ((hasDerivAt_const s π).sub (hasDerivAt_halfAngle hD hs))
  refine h.congr_deriv ?_
  simp only [perimeter, Pi.sub_apply]
  field_simp
  ring

/-- **The corner form of `L′`.** For `0 < D < 2s` the corner defect `β = π − 2α` lies in
`(0, π)`; Gauss–Bonnet holds in the form `∫ k_g dℓ − 2β = 2π` with `k_g = 1/s`; and
`tan(β/2) = D/√(4s² − D²)`, so `L′ = ∫ k_g dℓ − Σ_{2 corners} 2 tan(β/2)`. -/
theorem hasDerivAt_perimeter_corners {D s : ℝ} (hD : 0 < D) (hs : D < 2 * s) :
    0 < cornerAngle D s ∧ cornerAngle D s < π ∧
    1 / s * perimeter D s - 2 * cornerAngle D s = 2 * π ∧
    tan (cornerAngle D s / 2) = D / √(4 * s ^ 2 - D ^ 2) ∧
    HasDerivAt (perimeter D)
      (1 / s * perimeter D s - 2 * (2 * tan (cornerAngle D s / 2))) s := by
  have hs0 : 0 < s := by linarith
  have hr : 0 < √(4 * s ^ 2 - D ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h0 : 0 < D / (2 * s) := by positivity
  have h1 : D / (2 * s) < 1 := by
    rw [div_lt_one (by positivity)]
    exact hs
  have hapos : 0 < halfAngle D s := arccos_pos.2 h1
  have halt : halfAngle D s < π / 2 := arccos_lt_pi_div_two.2 h0
  have htan : tan (cornerAngle D s / 2) = D / √(4 * s ^ 2 - D ^ 2) := by
    rw [show cornerAngle D s / 2 = π / 2 - halfAngle D s by unfold cornerAngle; ring,
      tan_pi_div_two_sub, halfAngle, tan_arccos, sqrt_one_sub_div_sq hs0]
    field_simp
  refine ⟨by unfold cornerAngle; linarith, by unfold cornerAngle; linarith, ?_, htan, ?_⟩
  · unfold cornerAngle perimeter
    field_simp
    ring
  · rw [htan]
    exact (hasDerivAt_perimeter hD hs).congr_deriv (by ring)

/-- **Disjoint interiors.** For `0 < s` and `2s ≤ D` the closed disks have disjoint interiors
(they are disjoint when `2s < D` and share the midpoint when `2s = D`), and the formulas give
`L(s) = 4πs` and `B(s) = 2πs²`. -/
theorem perimeter_area_of_le {D s : ℝ} (hs : 0 < s) (h : 2 * s ≤ D) :
    perimeter D s = 4 * π * s ∧ area D s = 2 * π * s ^ 2 := by
  have h1 : 1 ≤ D / (2 * s) := (one_le_div (by positivity)).2 h
  have h2 : √(4 * s ^ 2 - D ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  simp only [perimeter, area, halfAngle, arccos_of_one_le h1, h2]
  constructor <;> ring

/-- **The collision radius.** At `s = D/2` the two closed disks touch at the midpoint of the
centres; their interiors are disjoint. The perimeter `L` equals
`2πD` there and is continuous, but it is not differentiable. (Informally: `L = 4πs` to the
left, while `α = arccos (D/(2s))` has an infinite right derivative; neither one-sided
statement is proved as a separate theorem here.) -/
theorem collision {D : ℝ} (hD : 0 < D) :
    perimeter D (D / 2) = 2 * π * D ∧ ContinuousAt (perimeter D) (D / 2) ∧
    ¬ DifferentiableAt ℝ (perimeter D) (D / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [perimeter, halfAngle]
    rw [show D / (2 * (D / 2)) = 1 by field_simp, arccos_one]
    ring
  · have hd : ContinuousAt (fun t : ℝ => D / (2 * t)) (D / 2) :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simp [hD.ne'])
    have ha : ContinuousAt (fun t => arccos (D / (2 * t))) (D / 2) :=
      Real.continuous_arccos.continuousAt.comp hd
    exact (continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub ha)
  · intro h
    have hg : DifferentiableAt ℝ (fun u : ℝ => D / (2 * u)) 1 :=
      (differentiableAt_const _).div (by fun_prop) (by norm_num)
    have hc : DifferentiableAt ℝ (fun u => perimeter D (D / (2 * u))) 1 := by
      have h' : DifferentiableAt ℝ (perimeter D) (D / (2 * 1)) := by
        rwa [mul_one]
      exact h'.comp 1 hg
    have hq : DifferentiableAt ℝ
        (fun u => π - perimeter D (D / (2 * u)) / (4 * (D / (2 * u)))) 1 :=
      (differentiableAt_const _).sub
        (hc.div ((differentiableAt_const _).mul hg) (by simp [hD.ne']))
    have heq : (fun u => π - perimeter D (D / (2 * u)) / (4 * (D / (2 * u)))) =ᶠ[𝓝 1]
        arccos := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with u hu
      have hDu : D / (2 * (D / (2 * u))) = u := by
        field_simp
      have hne : D / (2 * u) ≠ 0 := div_ne_zero hD.ne' (mul_ne_zero two_ne_zero hu)
      simp only [perimeter, halfAngle, hDu]
      field_simp
      ring
    have harc : DifferentiableAt ℝ arccos 1 := hq.congr_of_eventuallyEq heq.symm
    exact (differentiableAt_arccos.1 harc).2 rfl

/-- **`L′ → −∞` at the collision.** As `s ↓ D/2`, `L′(s) = L(s)/s − 4D/√(4s² − D²)`: the
first term tends to `4π` and the second to `+∞`. -/
theorem tendsto_deriv_perimeter {D : ℝ} (hD : 0 < D) :
    Tendsto (deriv (perimeter D)) (𝓝[>] (D / 2)) atBot := by
  have hev : deriv (perimeter D) =ᶠ[𝓝[>] (D / 2)]
      fun s => perimeter D s / s - 4 * D / √(4 * s ^ 2 - D ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : D / 2 < s := hs
    exact (hasDerivAt_perimeter hD (by linarith)).deriv
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun s => perimeter D s / s) (𝓝[>] (D / 2))
      (𝓝 (perimeter D (D / 2) / (D / 2))) :=
    (((collision hD).2.1.div continuousAt_id (by simp [hD.ne'])).tendsto).mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun s => √(4 * s ^ 2 - D ^ 2)) (𝓝[>] (D / 2)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun s : ℝ => √(4 * s ^ 2 - D ^ 2)) := by fun_prop
      have h0 : √(4 * (D / 2) ^ 2 - D ^ 2) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (le_of_eq (by ring))
      have := (hc.tendsto (D / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (D / 2)))
      rwa [h0] at this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : D / 2 < s := hs
      exact Set.mem_Ioi.2 (Real.sqrt_pos.2
        (by nlinarith [mul_pos (by linarith : 0 < 2 * s - D) (by linarith : 0 < 2 * s + D)]))
  have h3 : Tendsto (fun s => 4 * D / √(4 * s ^ 2 - D ^ 2)) (𝓝[>] (D / 2)) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop (by positivity : (0 : ℝ) < 4 * D)
    exact this.congr fun s => (div_eq_mul_inv _ _).symm
  have := h1.add_atBot (tendsto_neg_atTop_atBot.comp h3)
  exact this.congr fun s => (sub_eq_add_neg _ _).symm

end RicciFlow.Geometry.Surface.TwoDiskPerimeter
