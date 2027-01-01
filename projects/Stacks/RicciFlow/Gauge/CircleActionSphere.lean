/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The comparison sphere for a circle action, and the averaging step

Source page: `gauge-theory/donaldson/boundary.html` ("One endpoint too many"), the items
`#obstruction` (the comparison sphere), `#two-poles` and `#radius` (the orbit figure), and the
averaging step at the start of `#proof`.

The page proves that the circle cannot act on a closed `2k`-manifold freely except at one fixed
point with tangent action `v ↦ uv`. For comparison it takes the sphere `|z|² + h² = 1` in
`ℂᵏ ⊕ ℝ` with `u · (z, h) = (uz, h)` for `|u| = 1`. Here `ℂᵏ` is `EuclideanSpace ℂ (Fin k)`.

* The action preserves the sphere (`smul_mem_sphere`).
* If `z ≠ 0`, then `uz = z` only for `u = 1` (`smul_eq_self_iff`): the action is free there. A
  point is fixed by the whole circle exactly when `z = 0` (`fixed_iff`), and on the sphere that
  means `h = ±1` (`fixed_iff_pole`). So the sphere has two fixed points, the poles: one too many.
* On the band `|h| < 1`, `|z| = √(1 - h²)`, so the orbit is a circle of that radius in each
  complex line, and dividing `z` by `√(1 - h²)` gives a unit vector (`band_unit`); this is the
  identification of the band with `S^{2k-1} × I`. The figure's numbers: at height `0.6` the orbit
  radius is `0.8`, and the band `|h| ≤ 0.8` ends at circles of radius `0.6` (`band_radii`).
* Averaging: the page sets `g₀ = (1/2π) ∫₀^{2π} R_θ^* g dθ` and gets `R_φ^* g₀ = g₀` by a shift of
  the integration variable. The scalar core is that for a `2π`-periodic `F`,
  `∫₀^{2π} F(θ + φ) dθ = ∫₀^{2π} F(θ) dθ` (`average_shift_invariant`); applied to
  `F(θ) = (R_θ^* g)(v, w)` with `R_θ R_φ = R_{θ+φ}`, it gives the invariance (that application is
  not formalized here).

Not proved here: the nonexistence theorem itself, the quotient `ℂℙ^{k-1} × I`, the smoothness and
positivity of `g₀`, the equivariant exponential map, and the endpoint count.
-/

namespace RicciFlow.Gauge.CircleActionSphere

/-- The circle action `u · (z, h) = (uz, h)`, `|u| = 1`, preserves the sphere
`|z|² + h² = 1`, since `|uz| = |u| |z| = |z|`. -/
theorem smul_mem_sphere : ∀ (k : ℕ) (u : ℂ) (z : EuclideanSpace ℂ (Fin k)) (h : ℝ),
    ‖u‖ = 1 → ‖z‖ ^ 2 + h ^ 2 = 1 → ‖u • z‖ ^ 2 + h ^ 2 = 1 := by
  intro k u z h hu hz
  rw [norm_smul, hu, one_mul]
  exact hz

/-- **Free off the axis.** For `z ≠ 0`, `uz = z` exactly when `u = 1`, since
`(u - 1) z = 0`. -/
theorem smul_eq_self_iff : ∀ (k : ℕ) (u : ℂ) (z : EuclideanSpace ℂ (Fin k)),
    z ≠ 0 → (u • z = z ↔ u = 1) := by
  intro k u z hz
  constructor
  · intro h
    have : (u - 1) • z = 0 := by rw [sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp this with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 hz
  · rintro rfl
    exact one_smul ℂ z

/-- **Fixed points.** `z` is fixed by every unit `u` exactly when `z = 0`; for `z ≠ 0` the unit
`u = -1` moves it. -/
theorem fixed_iff : ∀ (k : ℕ) (z : EuclideanSpace ℂ (Fin k)),
    (∀ u : ℂ, ‖u‖ = 1 → u • z = z) ↔ z = 0 := by
  intro k z
  constructor
  · intro h
    by_contra hz
    have h1 := (smul_eq_self_iff k (-1) z hz).mp (h (-1) (by simp))
    norm_num at h1
  · rintro rfl u _
    exact smul_zero u

/-- **Two poles.** On the sphere `|z|² + h² = 1`, `z = 0` exactly when `h = 1` or `h = -1`. -/
theorem fixed_iff_pole : ∀ (k : ℕ) (z : EuclideanSpace ℂ (Fin k)) (h : ℝ),
    ‖z‖ ^ 2 + h ^ 2 = 1 → (z = 0 ↔ h = 1 ∨ h = -1) := by
  intro k z h hzh
  constructor
  · rintro rfl
    have : h ^ 2 = 1 := by simpa using hzh
    have h2 : (h - 1) * (h + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left; linarith
    · right; linarith
  · intro hh
    have : ‖z‖ ^ 2 = 0 := by rcases hh with rfl | rfl <;> linarith
    simpa using this

/-- **The band.** On the sphere with `|h| < 1`, `|z| = √(1 - h²) > 0`, and dividing `z` by
`√(1 - h²)` gives a unit vector. -/
theorem band_unit : ∀ (k : ℕ) (z : EuclideanSpace ℂ (Fin k)) (h : ℝ),
    ‖z‖ ^ 2 + h ^ 2 = 1 → |h| < 1 → ‖z‖ = Real.sqrt (1 - h ^ 2) ∧
      ‖((Real.sqrt (1 - h ^ 2))⁻¹ : ℂ) • z‖ = 1 := by
  intro k z h hzh hh
  have hpos : 0 < 1 - h ^ 2 := by
    have : h ^ 2 < 1 := by
      have := sq_abs h
      nlinarith [abs_nonneg h]
    linarith
  have hn : ‖z‖ = Real.sqrt (1 - h ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    congr 1
    linarith
  refine ⟨hn, ?_⟩
  rw [norm_smul, ← hn]
  have hz0 : 0 < ‖z‖ := by rw [hn]; exact Real.sqrt_pos.mpr hpos
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
  exact inv_mul_cancel₀ hz0.ne'

/-- The figure's numbers: `√(1 - 0.6²) = 0.8` and `√(1 - 0.8²) = 0.6`. -/
theorem band_radii :
    Real.sqrt (1 - (0.6 : ℝ) ^ 2) = 0.8 ∧ Real.sqrt (1 - (0.8 : ℝ) ^ 2) = 0.6 := by
  constructor
  · rw [show (1 : ℝ) - 0.6 ^ 2 = 0.8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show (1 : ℝ) - 0.8 ^ 2 = 0.6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Averaging over the circle is shift invariant.** For a `2π`-periodic `F : ℝ → ℝ`,
`∫₀^{2π} F(θ + φ) dθ = ∫₀^{2π} F(θ) dθ`: substitute `θ + φ` and use periodicity
(`Function.Periodic.intervalIntegral_add_eq`). No integrability hypothesis is needed. -/
theorem average_shift_invariant : ∀ (F : ℝ → ℝ), Function.Periodic F (2 * Real.pi) →
    ∀ φ : ℝ, (∫ θ in (0 : ℝ)..2 * Real.pi, F (θ + φ)) = ∫ θ in (0 : ℝ)..2 * Real.pi, F θ := by
  intro F hF φ
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) φ]
  have := hF.intervalIntegral_add_eq φ 0
  rw [zero_add] at this
  exact this

end RicciFlow.Gauge.CircleActionSphere
