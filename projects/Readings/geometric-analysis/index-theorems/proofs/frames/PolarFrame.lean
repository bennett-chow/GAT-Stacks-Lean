import TurningField

/-! A regular orthonormal coframe on the curved factor of a product.
The other two coframe entries are constant. The coordinates s,t are x₃,x₄. -/
noncomputable section
open Metric Real
namespace IndexTheory.AngularLimit

def omega (s t : ℝ) : ℝ × ℝ := (-t/2, s/2)
def third (s t : ℝ) : ℝ × ℝ := (1-t^2/6, s*t/6)
def fourth (s t : ℝ) : ℝ × ℝ := (s*t/6, 1-s^2/6)

def wedge (u v : ℝ × ℝ) := u.1 * v.2 - u.2 * v.1

def exterior (α : ℝ → ℝ → ℝ × ℝ) (s t : ℝ) :=
  deriv (fun u => (α u t).2) s - deriv (fun v => (α s v).1) t

/-- The coframe is positive on the unit disk. -/
theorem coframe_positive {s t : ℝ} (h : s^2 + t^2 < 1) :
    (third s t).1 * (fourth s t).2 - (third s t).2 * (fourth s t).1 > 0 := by
  simp only [third, fourth]
  nlinarith

/-- The squared length is the radial square plus the angular square with
angular scale 1 - ρ²/6. Thus radial distance agrees with coordinate radius. -/
theorem polar_metric (s t a b : ℝ) :
    (s^2 + t^2) * (((third s t).1 * a + (third s t).2 * b)^2 +
      ((fourth s t).1 * a + (fourth s t).2 * b)^2) =
    (s*a+t*b)^2 + (1-(s^2+t^2)/6)^2 * (s*b-t*a)^2 := by
  simp only [third, fourth]
  ring

/-- Both torsion equations and the single curvature coefficient in the 3,4 plane. -/
theorem cartan_equations (s t : ℝ) :
    exterior third s t + wedge (omega s t) (fourth s t) = 0 ∧
    exterior fourth s t - wedge (omega s t) (third s t) = 0 ∧
    exterior omega s t = 1 := by
  have h₁ := (((hasDerivAt_id' s).mul_const t).div_const 6).deriv
  have h₂ := ((((hasDerivAt_id' t).pow 2).div_const 6).const_sub 1).deriv
  have h₃ := ((((hasDerivAt_id' s).pow 2).div_const 6).const_sub 1).deriv
  have h₄ := (((hasDerivAt_id' t).const_mul s).div_const 6).deriv
  have h₅ := ((hasDerivAt_id' s).div_const 2).deriv
  have h₆ := (((hasDerivAt_id' t).neg).div_const 2).deriv
  unfold exterior wedge third fourth omega
  dsimp only
  simp only [Pi.pow_apply] at h₂ h₃
  simp only [Pi.neg_apply] at h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  constructor
  · ring
  constructor <;> ring

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1

/-- A homotopy to a constant unit vector on every fixed small sphere. -/
theorem contracts_on_sphere {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    ∃ H : Set.Icc (0 : ℝ) 1 × S → Fin 4 → ℝ, Continuous H ∧
      (∀ p, ∑ i, (H p i)^2 = 1) ∧
      (∀ y : S, field (r • y.val) = expNegInvGlue (r^4) • H (1,y)) ∧
      (∀ y : S, H (0,y) = direction 0 0) := by
  let H := fun p : Set.Icc (0 : ℝ) 1 × S =>
    direction (p.1.val * (r * p.2.val 1)) (p.1.val * (p.2.val 0 / r^3))
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [H, direction, amplitude, height] <;> fun_prop
  · intro p
    apply direction_unit
    rw [abs_mul, abs_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) p.1.property.2).trans_lt (latitude hr hs p.2)
  · intro y
    simpa [H] using on_sphere hr y
  · intro y
    simp [H]

end IndexTheory.AngularLimit
