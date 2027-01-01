import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Lint

/-!
# Surfaces of revolution

Profile velocities u = ρ', v = z' in arclength, with N = v eᵣ - u e_z.
In the geodesic calculation r is the radius along the trajectory, w is
angular velocity. For the torus R is the major radius, a the minor radius.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Filter Set Real
open scoped Topology

namespace SurfaceOfRevolution

section Profile

variable {u v : ℝ → ℝ} {s A B : ℝ}

theorem perpendicular (hu : HasDerivAt u A s) (hv : HasDerivAt v B s)
    (hs : ∀ᶠ t in 𝓝 s, u t ^ 2 + v t ^ 2 = 1) : u s * A + v s * B = 0 := by
  have h : HasDerivAt (fun t => u t * u t + v t * v t) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (by
      simp only [sq] at hs
      exact hs)
  have e := ((hu.mul hu).add (hv.mul hv)).unique h
  linarith only [e]

/-- Signed meridional curvature, using radial and vertical velocity and acceleration. -/
def turn (x y a b : ℝ) : ℝ := x * b - y * a

theorem components {x y a b : ℝ} (h : x^2 + y^2 = 1) (d : x*a + y*b = 0) :
    b = turn x y a b * x ∧ -a = turn x y a b * y := by
  unfold turn
  constructor
  · linear_combination -b * h + y * d
  · linear_combination a * h - x * d

theorem normal_derivative (hu : HasDerivAt u A s) (hv : HasDerivAt v B s)
    (hs : ∀ᶠ t in 𝓝 s, u t ^ 2 + v t ^ 2 = 1) :
    B = turn (u s) (v s) A B * u s ∧ -A = turn (u s) (v s) A B * v s :=
  components hs.self_of_nhds (perpendicular hu hv hs)

theorem product (hu : HasDerivAt u A s) (hv : HasDerivAt v B s)
    (hs : ∀ᶠ t in 𝓝 s, u t ^ 2 + v t ^ 2 = 1) (ρ : ℝ) :
    turn (u s) (v s) A B * (v s / ρ) = -A / ρ := by
  rw [← mul_div_assoc, ← (normal_derivative hu hv hs).2]

theorem parallel {x y : ℝ} (hs : x^2 + y^2 = 1) : x = 0 ↔ y^2 = 1 := by
  constructor
  · rintro rfl
    simpa using hs
  · intro h
    exact sq_eq_zero_iff.mp (by linarith)

end Profile

section Conservation

variable {r w : ℝ → ℝ} {t a b : ℝ}

theorem momentum_derivative (hr : HasDerivAt r a t) (hw : HasDerivAt w b t)
    (he : r t * b + 2 * a * w t = 0) :
    HasDerivAt (fun x => r x * r x * w x) 0 t := by
  refine ((hr.mul hr).mul hw).congr_deriv ?_
  change ((a * r t + r t * a) * w t + r t * r t * b) = 0
  linear_combination r t * he

theorem clairaut {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    (hr : ∀ t ∈ I, DifferentiableAt ℝ r t) (hw : ∀ t ∈ I, DifferentiableAt ℝ w t)
    (he : ∀ t ∈ I, r t * deriv w t + 2 * deriv r t * w t = 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    r x * r x * w x = r y * r y * w y := by
  have h : ∀ t ∈ I, HasDerivAt (fun u => r u * r u * w u) 0 t :=
    fun t ht => momentum_derivative (hr t ht).hasDerivAt (hw t ht).hasDerivAt (he t ht)
  exact ho.is_const_of_deriv_eq_zero hc
    (f := fun t => r t * r t * w t)
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (h _ ht).deriv) hx hy

theorem radial_energy {ρ u ω : ℝ} (h : u^2 + (ρ * ω)^2 = 1) :
    ρ^2 - (ρ * ρ * ω)^2 = (ρ * u)^2 := by
  linear_combination -ρ^2 * h

theorem barrier {ρ u ω : ℝ} (hr : 0 < ρ) (h : u^2 + (ρ * ω)^2 = 1) :
    |ρ * ρ * ω| ≤ ρ := by
  have hsq : (ρ * ρ * ω)^2 ≤ ρ^2 := by
    rw [← sub_nonneg, radial_energy h]
    exact sq_nonneg _
  simpa only [abs_of_pos hr] using (sq_le_sq.mp hsq)

theorem turning {ρ u ω : ℝ} (hr : 0 < ρ) (h : u^2 + (ρ * ω)^2 = 1) :
    (ρ * ρ * ω)^2 = ρ^2 ↔ u = 0 := by
  rw [eq_comm, ← sub_eq_zero, radial_energy h, sq_eq_zero_iff, mul_eq_zero]
  simp [hr.ne']

end Conservation

section RingTorus

/-- Distance from the axis at meridian angle t. -/
def radius (R a t : ℝ) : ℝ := R + a * cos t

/-- The signed Gauss curvature formula for a circular torus with 0 < a < R. -/
def curvature (R a t : ℝ) : ℝ := cos t / (a * radius R a t)

variable {R a : ℝ}

theorem positive (ha : 0 < a) (hR : a < R) (t : ℝ) : 0 < radius R a t := by
  unfold radius
  linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos t) ha.le]

theorem signs (ha : 0 < a) (hR : a < R) (t : ℝ) :
    (0 < curvature R a t ↔ 0 < cos t) ∧ (curvature R a t < 0 ↔ cos t < 0) := by
  have h := mul_pos ha (positive ha hR t)
  unfold curvature
  rw [lt_div_iff₀ h, div_lt_iff₀ h, zero_mul]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem equators (R a : ℝ) :
    curvature R a 0 = 1 / (a * (R+a)) ∧ curvature R a π = -1 / (a * (R-a)) := by
  simp [curvature, radius, sub_eq_add_neg]

theorem density (ha : 0 < a) (hR : a < R) (t : ℝ) :
    curvature R a t * (a * radius R a t) = cos t :=
  div_mul_cancel₀ _ (mul_pos ha (positive ha hR t)).ne'

theorem band (ha : 0 < a) (hR : a < R) (u v : ℝ) :
    2 * π * (∫ t in u..v, curvature R a t * (a * radius R a t)) =
      2 * π * (sin v - sin u) := by
  simp_rw [density ha hR, integral_cos]

theorem outside (ha : 0 < a) (hR : a < R) :
    2 * π * (∫ t in -(π/2)..π/2, curvature R a t * (a * radius R a t)) = 4 * π := by
  rw [band ha hR, sin_neg, sin_pi_div_two]
  ring

theorem inside (ha : 0 < a) (hR : a < R) :
    2 * π * (∫ t in π/2..(π + π/2), curvature R a t * (a * radius R a t)) = -(4 * π) := by
  rw [band ha hR, sin_add, sin_pi, cos_pi, sin_pi_div_two]
  ring

theorem total (ha : 0 < a) (hR : a < R) :
    2 * π * (∫ t in 0..(2 * π), curvature R a t * (a * radius R a t)) = 0 := by
  rw [band ha hR, sin_two_pi, sin_zero, sub_zero, mul_zero]

end RingTorus

end SurfaceOfRevolution
