/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The flux obstruction to arbitrarily high steady peaks

We use a finite measure representing volume restricted to the chosen
ball. The radial velocity, scalar curvature and cutoff depend on the
peak. The domain of useful directions is specified by a measurable
set of endpoints. Volume comparison, a directional gain estimate and
the integration by parts identity enter as hypotheses.
-/

open Set Real Filter Topology MeasureTheory

namespace RicciFlow.Geometry.PeakFlux

-- BEGIN READER lower_angle
theorem lower_angle {y l r v w : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hs : l ≤ r / 10) (hc : r - y ≤ l / 10)
    (hinge : y ^ 2 ≤ r ^ 2 + l ^ 2 + 2 * r * l * v)
    (hangle : v - w ≤ 1 / 10) : -(1 / 2 : ℝ) < w := by
  by_contra! h
  have hv : v ≤ -(2 / 5 : ℝ) := by linarith
  nlinarith only [hinge, sq_nonneg (y - r), mul_le_mul_of_nonneg_left hc hr.le,
    mul_le_mul_of_nonneg_right hs hl.le, mul_pos hr hl,
    mul_le_mul_of_nonneg_left hv (mul_pos hr hl).le]
-- END READER lower_angle

-- BEGIN READER upper_angle
theorem upper_angle {a x : ℝ} (ha : a ≤ 1 / 4) (hb : x ≤ exp a - 1) :
    x < 1 / 2 := by
  have hh := add_one_le_exp (-a)
  have h : 3 / 4 ≤ exp (-a) := by linarith
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos a)] at h
  norm_num at h
  linarith
-- END READER upper_angle

-- BEGIN READER gain
theorem gain {v d r : ℝ} (hv : |v| ≤ 1 / 2)
    (hr : (1 - v ^ 2) / 2 ≤ r + 1 / 8) (hd : r - d ≤ 1 / 8) :
    1 / 8 ≤ d := by
  obtain ⟨h, h'⟩ := abs_le.mp hv
  nlinarith
-- END READER gain

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- BEGIN READER many_endpoints
theorem many_endpoints [IsFiniteMeasure μ] {B : Set X} (hB : MeasurableSet B)
    {v : X → ℝ} {b c e : ℝ} (hc : 0 ≤ c) (hi : Integrable v μ)
    (hv : ∀ᵐ x ∂μ, -e + B.indicator (fun _ => c) x ≤ v x)
    (hvol : b * μ.real univ ≤ μ.real B) :
    (c * b - e) * μ.real univ ≤ ∫ x, v x ∂μ := by
  have hi' : Integrable (fun x => -e + B.indicator (fun _ => c) x) μ :=
    (integrable_const _).add ((integrable_const _).indicator hB)
  apply le_trans _ (integral_mono_ae hi' hi hv)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
    integral_const, integral_indicator hB, setIntegral_const, smul_eq_mul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hvol hc]
-- END READER many_endpoints

-- BEGIN READER cutoff
theorem cutoff {v R χ : X → ℝ} {l t A : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hr : ∀ᵐ x ∂μ, 0 ≤ R x) (hc : ∀ᵐ x ∂μ, χ x ≤ 2 * t)
    (hi : Integrable R μ) (hi' : Integrable (fun x => χ x * R x) μ)
    (hcap : (∫ x, R x ∂μ) ≤ A)
    (hdiv : (∫ x, v x ∂μ) = l * ∫ x, χ x * R x ∂μ) :
    (∫ x, v x ∂μ) ≤ l * (2 * t * A) := by
  rw [hdiv]
  apply mul_le_mul_of_nonneg_left _ hl
  apply le_trans _ (mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ 2 * t))
  rw [← integral_const_mul]
  apply integral_mono_ae hi' (hi.const_mul _)
  filter_upwards [hr, hc] with x hx hv
  exact mul_le_mul_of_nonneg_right hv hx
-- END READER cutoff

-- BEGIN READER pay_for_gain
theorem pay_for_gain {α V h t l b c e C : ℝ} (hα : 0 < α)
    (hh : 0 < h) (ht : 0 < t) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (hv : α * h * t ≤ V) (hf : (c * b - e) * V ≤ l * (2 * t * (C * h))) :
    α * (c * b - e) ≤ 2 * C * l := by
  rcases le_total (c * b - e) 0 with h₀ | h₀
  · exact (mul_nonpos_of_nonneg_of_nonpos hα.le h₀).trans (by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos hh ht)
  linarith only [mul_le_mul_of_nonneg_left hv h₀, hf]
-- END READER pay_for_gain

/-- At the given curvature scale l, v is l times the outward velocity.
The quantities b, c, α and C are uniform for the sequence of peaks. -/
structure Data (X : Type*) [MeasurableSpace X] (b c α C l e : ℝ) where
  μ : Measure X
  finite : IsFiniteMeasure μ
  h : ℝ
  t : ℝ
  B : Set X
  v : X → ℝ
  R : X → ℝ
  χ : X → ℝ
  height : 0 < h
  radius : 0 < t
  scale : 0 < l
  measured : MeasurableSet B
  volume : α * h * t ≤ μ.real univ
  fraction : b * μ.real univ ≤ μ.real B
  directional : ∀ᵐ x ∂μ, -e + B.indicator (fun _ => c) x ≤ v x
  sign : ∀ᵐ x ∂μ, 0 ≤ R x
  test : ∀ᵐ x ∂μ, χ x ≤ 2 * t
  velocity : Integrable v μ
  scalar : Integrable R μ
  product : Integrable (fun x => χ x * R x) μ
  mass : (∫ x, R x ∂μ) ≤ C * h
  divergence : (∫ x, v x ∂μ) = l * ∫ x, χ x * R x ∂μ

-- BEGIN READER single_peak
theorem single_peak {b c α C l e : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hc : 0 ≤ c) (p : Data X b c α C l e) : α * (c * b - e) ≤ 2 * C * l := by
  let := p.finite
  have h₁ := many_endpoints p.measured hc p.velocity p.directional p.fraction
  have h₂ := cutoff p.scale.le p.radius.le p.sign p.test p.scalar p.product p.mass p.divergence
  exact pay_for_gain hα p.height p.radius p.scale.le hC p.volume (h₁.trans h₂)
-- END READER single_peak

-- BEGIN READER exclude_peaks
theorem exclude_peaks {b c α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hb : 0 < b) (hc : 0 < c)
    {l e : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (P : ∀ j, Data X b c α C (l j) (e j)) : False := by
  have hw := (tendsto_const_nhds (x := c * b) |>.sub he).const_mul α
  have hu := hl.const_mul (2 * C)
  have h := le_of_tendsto_of_tendsto hw hu
    (Eventually.of_forall fun j => single_peak hα hC hc.le (P j))
  rw [sub_zero, mul_zero] at h
  exact (mul_pos hα (mul_pos hc hb)).not_ge h
-- END READER exclude_peaks

end RicciFlow.Geometry.PeakFlux
