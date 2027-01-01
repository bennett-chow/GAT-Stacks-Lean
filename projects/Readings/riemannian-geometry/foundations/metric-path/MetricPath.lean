import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linter.Lint

/-!
# A path of metrics of positive Gauss curvature

A scalar counterexample uses the height Laplacian on the unit sphere.
The second part works with curvature densities relative to one measure.
The conformal curvature law, Gauss–Bonnet and existence and regularity
for the Poisson equation are geometric and analytic inputs.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology unitInterval

namespace WeylPath

/-- In the example, x = 3 + √8 z where z is height on the unit sphere. -/
def lap (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (8 - (x - 3)^2) * deriv (deriv f) x - 2 * (x - 3) * deriv f x

/-- The Gauss curvature for the conformal exponent f in this example. -/
def curveK (f : ℝ → ℝ) (x : ℝ) : ℝ := (1 - lap f x) / Real.exp (2 * f x)

/-- Exponent for the second metric. -/
def u (x : ℝ) := -Real.log x

/-- Exponent for the arithmetic interpolation of the two metrics. -/
def v (t x : ℝ) := Real.log ((1 - t) * x^2 + t) / 2 - Real.log x

theorem height_range {z : ℝ} (h : -1 ≤ z) : 0 < 3 + Real.sqrt 8 * z := by
  have hs := Real.sqrt_nonneg 8
  have hb : Real.sqrt 8 < 3 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)]
  nlinarith

theorem marked_height : ∃ z ∈ Icc (-1:ℝ) 1, 3 + Real.sqrt 8 * z = 1 := by
  refine ⟨-(Real.sqrt 8) / 4, ?_, ?_⟩
  · constructor <;> nlinarith [Real.sqrt_nonneg 8, Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)]
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)]

theorem lap_u {x : ℝ} (hx : 0 < x) : lap u x = 1 - 1 / x^2 := by
  have h : deriv u =ᶠ[𝓝 x] fun y => -(1 / y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ((hasDerivAt_id' y).log (ne_of_gt hy)).neg.deriv
  have g := ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne').neg
  unfold lap
  erw [h.deriv_eq, h.eq_of_nhds, g.deriv]
  field_simp
  ring

theorem unit_curvature {x : ℝ} (hx : 0 < x) : curveK u x = 1 := by
  unfold curveK
  rw [lap_u hx]
  unfold u
  rw [two_mul, Real.exp_add, Real.exp_neg, Real.exp_log hx]
  field_simp
  ring

theorem arithmetic_factor {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 < x) :
    Real.exp (2 * v t x) = 1 - t + t / x^2 := by
  have ha : 0 < (1 - t) * x ^ 2 + t := by
    rcases ht.1.eq_or_lt with rfl|h
    · simpa using pow_pos hx 2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg x)) h
  unfold v
  rw [show 2*(Real.log ((1-t)*x^2+t)/2-Real.log x) =
      Real.log ((1-t)*x^2+t) - (Real.log x + Real.log x) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hx, Real.exp_log ha]
  field_simp

theorem first_derivative {t x : ℝ} (hx : x ≠ 0) (h : (1-t)*x^2+t ≠ 0) :
    deriv (v t) x = ((1-t)*x) / ((1-t)*x^2+t) - 1/x := by
  have a := (((hasDerivAt_id' x).fun_pow 2).const_mul (1-t)).add_const t
  refine (((a.log h).div_const 2).sub ((hasDerivAt_id' x).log hx)).deriv.trans ?_
  push_cast
  ring

theorem lap_v (t : ℝ) : lap (v t) 1 = 8*t*(1-t) := by
  have a : (1-t)*1^2+t ≠ 0 := by ring_nf; norm_num
  have b := (((hasDerivAt_id' (1:ℝ)).fun_pow 2).const_mul (1-t)).add_const t
  have h : deriv (v t) =ᶠ[𝓝 1] fun y => ((1-t)*y) / ((1-t)*y^2+t) - 1/y := by
    filter_upwards [b.continuousAt.eventually_ne a,
      (hasDerivAt_id' (1:ℝ)).continuousAt.eventually_ne one_ne_zero] with x hx hx'
    exact first_derivative hx' hx
  have g := (((hasDerivAt_id' (1:ℝ)).const_mul (1-t)).div b a).sub
    ((hasDerivAt_const (1:ℝ) (1:ℝ)).div (hasDerivAt_id' 1) one_ne_zero)
  unfold lap
  erw [h.deriv_eq, h.eq_of_nhds, g.deriv]
  norm_num
  ring

theorem latitude_curvature (t : ℝ) : curveK (v t) 1 = 1 - 8*t*(1-t) := by
  unfold curveK
  rw [lap_v]
  have hv : v t 1 = 0 := by simp [v]
  simp [hv]

theorem negative_midpoint : curveK (v (1/2)) 1 = -1 := by
  rw [latitude_curvature]
  norm_num


/-- Interpolate densities using the same reference measure at both ends. -/
def mix (t a b : ℝ) := (1 - t) * a + t * b

theorem positive_mix {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < mix t a b := by
  rcases ht.1.eq_or_lt with rfl|h
  · simpa [mix] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

theorem corrected_factor {x : ℝ} (hx : 0 < x) (t : ℝ) :
    1 - lap (fun y => t * u y) x = mix t 1 (1 / x^2) := by
  have h : deriv (fun y => t * u y) =ᶠ[𝓝 x] fun y => t * deriv u y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ((((hasDerivAt_id' y).log (ne_of_gt hy)).neg.const_mul t).deriv.trans
      (congrArg (t * ·) ((hasDerivAt_id' y).log (ne_of_gt hy)).neg.deriv.symm))
  have k : deriv u =ᶠ[𝓝 x] fun y => -(1/y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ((hasDerivAt_id' y).log (ne_of_gt hy)).neg.deriv
  have g : DifferentiableAt ℝ (deriv u) x :=
    (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne').neg.differentiableAt).congr_of_eventuallyEq k
  have e := lap_u hx
  unfold lap at *
  rw [h.deriv_eq, h.eq_of_nhds, (g.hasDerivAt.const_mul t).deriv]
  unfold mix
  rw [show 1 / x ^ 2 = 1 - ((8 - (x - 3)^2) * deriv (deriv u) x - 2 * (x - 3) * deriv u x) from
    by rw [e]; ring]
  ring

theorem corrected_positive {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < curveK (fun y => t * u y) x := by
  unfold curveK
  rw [corrected_factor hx]
  exact div_pos (positive_mix one_pos (one_div_pos.mpr (pow_pos hx 2)) ht) (Real.exp_pos _)

theorem compatibility {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {a b c : M → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (h₀ : ∫ p, a p ∂μ = ∫ p, c p ∂μ) (h₁ : ∫ p, b p ∂μ = ∫ p, c p ∂μ) (t : ℝ) :
    ∫ p, c p - mix t (a p) (b p) ∂μ = 0 := by
  unfold mix
  have i := ha.const_mul (1-t)
  have j := hb.const_mul t
  erw [integral_sub hc (i.add j), integral_add i j, integral_const_mul,
    integral_const_mul, h₀, h₁]
  ring

theorem positive_curvature {t a b k d ρ u₀ : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ)
    (poisson : d = k - mix t a b / ρ) :
    0 < (k - d) / Real.exp (2 * u₀) := by
  rw [poisson, sub_sub_cancel]
  exact div_pos (div_pos (positive_mix ha hb ht) hρ) (Real.exp_pos _)

theorem continuity_method (T : Set unitInterval) (start : 0 ∈ T)
    (openness : IsOpen T) (closedness : IsClosed T) : 1 ∈ T := by
  have both : IsClopen T := ⟨closedness, openness⟩
  rw [both.eq_univ ⟨0,start⟩]
  exact mem_univ _

end WeylPath
