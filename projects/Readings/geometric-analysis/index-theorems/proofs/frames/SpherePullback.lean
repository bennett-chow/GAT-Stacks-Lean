import AngularFlux
import PolarFrame

/-! The separate angular terms in moving-frame coordinates.
For one-forms α, β, γ written in the ambient dy coordinates, the scalar
on S³ multiplying outward area in α ∧ β ∧ γ is det(y,α,β,γ).
All component indices in this file start at zero. -/

noncomputable section
open MeasureTheory Metric Real Filter Topology
open scoped Real ContDiff
namespace IndexTheory.AngularLimit
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
local notation "σ" => Measure.toSphere (volume : Measure V)
local notation "Row" => Fin 4 → ℝ

private def minor3 (a b c d e f g i j : ℝ) :=
  a * (e*j - f*i) - b * (d*j - f*g) + c * (d*i - e*g)

/-- Laplace expansion in the first row of the four by four determinant. -/
def sphereWedge (y : S) (a b c : Row) : ℝ :=
  y.val 0 * minor3 (a 1) (a 2) (a 3) (b 1) (b 2) (b 3) (c 1) (c 2) (c 3) -
  y.val 1 * minor3 (a 0) (a 2) (a 3) (b 0) (b 2) (b 3) (c 0) (c 2) (c 3) +
  y.val 2 * minor3 (a 0) (a 1) (a 3) (b 0) (b 1) (b 3) (c 0) (c 1) (c 3) -
  y.val 3 * minor3 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2)

/-- Components of the covariant differential at fixed r. The first three
entries are dc. In the fourth, dc⁴ = 0 and ω₄₃ = -ω₃₄. -/
def thetaRow (r : ℝ) (y : S) (i : Fin 4) : Row :=
  let t := r * y.val 1
  let h := y.val 0 / r^3
  let w := omega (r * y.val 2) (r * y.val 3)
  if i = 3 then ![0, 0, -height t * w.1 * r, -height t * w.2 * r]
  else ![deriv (fun a => direction t a i) h * (1/r^3),
    deriv (fun u => direction u h i) t * r, 0, 0]

/-- Expansion of Φ₀ in the c slot, using c⁴ = 0. -/
def alternatingZero (r : ℝ) (y : S) : ℝ :=
  let c := direction (r * y.val 1) (y.val 0 / r^3)
  let θ := thetaRow r y
  6 * (c 0 * sphereWedge y (θ 1) (θ 2) (θ 3) -
    c 1 * sphereWedge y (θ 0) (θ 2) (θ 3) +
    c 2 * sphereWedge y (θ 0) (θ 1) (θ 3))

/-- Both orders of the unique curvature pair contribute. In the convention
of the claims the curvature form is -dω₃₄. -/
def alternatingOne (r : ℝ) (y : S) : ℝ :=
  let c := direction (r * y.val 1) (y.val 0 / r^3)
  let θ := thetaRow r y
  (-2) * exterior omega (r * y.val 2) (r * y.val 3) *
    (c 0 * sphereWedge y (θ 1) ![0,0,r,0] ![0,0,0,r] -
      c 1 * sphereWedge y (θ 0) ![0,0,r,0] ![0,0,0,r])

theorem reduce_zero (r : ℝ) (y : S) :
    alternatingZero r y = phiZero r y := by
  have hc (u v : ℝ) : direction u v 2 = height u := rfl
  simp [alternatingZero, phiZero, thetaRow, omega, sphereWedge, minor3,
    triple, turnRate, hc]
  ring

theorem reduce_one (r : ℝ) (y : S) :
    alternatingOne r y = phiOne r y := by
  have hf (s t : ℝ) : exterior omega s t = 1 := (cartan_equations s t).2.2
  simp [alternatingOne, phiOne, thetaRow, sphereWedge, minor3, turnRate, hf, direction, deriv_mul_const_field]
  ring

/-- The counterexample in a normal coordinate ball. A smooth field with
one zero has nullhomotopic directions, yet both alternating terms have
nonzero integrals. Their prescribed combination vanishes at every radius. -/
theorem coordinate_counterexample :
    ContDiffOn ℝ ∞ field (ball 0 1) ∧
    (∀ x ∈ ball (0 : V) 1, field x = 0 ↔ x = 0) ∧
    ∀ r : ℝ, 0 < r → r < 1 →
    (∃ H : Set.Icc (0 : ℝ) 1 × S → Row, Continuous H ∧
      (∀ p, ∑ i, (H p i)^2 = 1) ∧
      (∀ y : S, field (r • y.val) = expNegInvGlue (r^4) • H (1,y)) ∧
      (∀ y : S, H (0,y) = direction 0 0)) ∧
    (∫ y, alternatingZero r y ∂σ) = 3 * π^2 / 8 ∧
    (∫ y, alternatingOne r y ∂σ) = π^2 / 4 ∧
    (∫ y, alternatingZero r y ∂σ) - 3/2 * (∫ y, alternatingOne r y ∂σ) = 0 := by
  refine ⟨smooth_field, fun _ hx => zero_set hx, fun r hr hs => ⟨contracts_on_sphere hr hs, ?_⟩⟩
  simp_rw [reduce_zero, reduce_one, integral_phiZero hr hs, integral_phiOne hr hs]
  norm_num
  ring

theorem failure_of_separate_limits :
    ¬ Tendsto (fun r => ∫ y, alternatingOne r y ∂σ) (𝓝[>] 0) (𝓝 0) ∧
    ¬ Tendsto (fun r => ∫ y, alternatingZero r y ∂σ) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [reduce_zero, reduce_one]
  exact ⟨separate_limits.1, separate_limits.2.1⟩

end IndexTheory.AngularLimit
