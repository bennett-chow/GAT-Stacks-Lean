/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Reference
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! # Distance-coordinate data of the normalized four-dimensional Bryant model

For the round metric `dr² + b(r)² gₛ₃`, with increasing soliton potential `f`,
the radial soliton equation reads `f″ = -3 b″/b`. The tangential equation is
`f′ b b′ = 2(1-b′²)-b b″`. The trace identity and Hamilton normalization give
`1-f′² = f″ + 3 f′ b′/b`. The tail bounds are those of Chow et al.,
*The Ricci Flow: Techniques and Applications*, Part I, Chapter 1, §4,
Theorem 1.35, Remark 1.36, equations (1.57)–(1.58) and Lemma 1.37. The book uses
`Ric + Hess F = 0`. Its orbit dimension `n = 3` and the sign `f = const − F` give
the conventions here.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

/-- A distance-coordinate expression of the published radial growth bounds. -/
def RadialBounds (b : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ r in atTop, c * √r ≤ b r ∧ b r ≤ C * √r ∧
    |deriv b r| ≤ C / √r ∧ |deriv (deriv b) r| ≤ C / (r * √r)

/-- Radial functions of a normalized positive Bryant model. Smoothness refers to the usual
smooth extensions across the tip in signed distance. The curvature and soliton equations
are imposed only at strictly positive distance. -/
structure RadialModel (b f : ℝ → ℝ) : Prop where
  smooth_warp : ContDiff ℝ ∞ b
  smooth_potential : ContDiff ℝ ∞ f
  warp_tip : b 0 = 0
  warp_slope_tip : deriv b 0 = 1
  potential_tip : f 0 = 0
  potential_slope_tip : deriv f 0 = 0
  warp_pos : ∀ r > 0, 0 < b r
  warp_slope_pos : ∀ r > 0, 0 < deriv b r
  warp_concave : ∀ r > 0, deriv (deriv b) r < 0
  radial : ∀ r > 0, deriv (deriv f) r = -3 * deriv (deriv b) r / b r
  tangential : ∀ r > 0, deriv f r * b r * deriv b r =
    2 * (1 - deriv b r ^ 2) - b r * deriv (deriv b) r
  hamilton : ∀ r > 0, 1 - deriv f r ^ 2 =
    deriv (deriv f) r + 3 * deriv f r * deriv b r / b r
  tail : RadialBounds b

/-- A real derivative limit gives the leading linear growth of its primitive. -/
theorem tendsto_div_argument_of_derivative {u v : ℝ → ℝ} {L : ℝ}
    (hder : ∀ᶠ r in atTop, HasDerivAt u (v r) r) (hv : Tendsto v atTop (𝓝 L)) :
    Tendsto (fun r => u r / r) atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let e := ε / 2
  have he : 0 < e := half_pos hε
  have hsmall := (Metric.tendsto_atTop.mp hv) e he
  obtain ⟨S, hS⟩ := hsmall
  obtain ⟨U, hU⟩ := eventually_atTop.mp hder
  let T := max 1 (max S U)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left ..)
  have hT₁ : S ≤ T := (le_max_left ..).trans (le_max_right 1 _)
  have hT₂ : U ≤ T := (le_max_right ..).trans (le_max_right 1 _)
  let w := fun x : ℝ => u x - L * x
  have hd (x : ℝ) (hx : T ≤ x) : HasDerivAt w (v x - L) x := by
    simpa [w, Pi.sub_def] using (hU x (hT₂.trans hx)).sub ((hasDerivAt_id x).const_mul L)
  have hbound (x : ℝ) (hx : T ≤ x) : |w x - w T| ≤ e * (x - T) := by
    have hh := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => ((hS t (hT₁.trans ht))).le) (x := T) (show T ≤ T from le_rfl) (y := x) hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx)] using hh
  let R := max T (|w T| / e + 1)
  refine ⟨R, fun r hr => ?_⟩
  have hrT : T ≤ r := (le_max_left ..).trans hr
  have hrpos : 0 < r := hT.trans_le hrT
  have hfix : |w T| < e * r := by
    rw [← div_lt_iff₀' he]
    linarith [(le_max_right T (|w T| / e + 1)).trans hr]
  have hx := (abs_add_le (w r - w T) (w T)).trans
    (add_le_add_left (hbound r hrT) _)
  rw [sub_add_cancel] at hx
  rw [Real.dist_eq, div_sub' (ne_of_gt hrpos), abs_div, abs_of_pos hrpos, div_lt_iff₀ hrpos]
  rw [mul_comm r L]
  change |u r - L * r| ≤ _ at hx
  dsimp [e] at *
  nlinarith [mul_pos he hT]

namespace RadialModel
variable {b f : ℝ → ℝ} (h : RadialModel b f)

include h

/-- Strict convexity of the radial potential away from the tip. -/
theorem potential_convex {r : ℝ} (hr : 0 < r) : 0 < deriv (deriv f) r := by
  rw [h.radial r hr]
  exact div_pos (mul_pos_of_neg_of_neg (by norm_num) (h.warp_concave r hr)) (h.warp_pos _ hr)

/-- The normalized potential is strictly increasing away from its tip. -/
theorem potential_slope_pos {r : ℝ} (hr : 0 < r) : 0 < deriv f r := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((h.smooth_potential.deriv' (n := ∞)).continuous.continuousOn)
    (fun x hx => h.potential_convex (by simpa using hx))
  simpa only [h.potential_slope_tip] using hm (show 0 ≤ (0 : ℝ) from le_rfl) hr.le hr

/-- Hamilton's identity and the positive radial trace bound the potential slope by one. -/
theorem potential_slope_lt_one {r : ℝ} (hr : 0 < r) : deriv f r < 1 := by
  have ht := h.hamilton r hr
  have hpos := h.potential_convex hr
  have hother : 0 < 3 * deriv f r * deriv b r / b r :=
    div_pos (mul_pos (mul_pos (by norm_num) (h.potential_slope_pos hr)) (h.warp_slope_pos _ hr))
      (h.warp_pos _ hr)
  nlinarith [sq_nonneg (deriv f r - 1)]

/-- Distance-coordinate scalar obtained directly from Hamilton normalization. -/
def radialScalar (f : ℝ → ℝ) : ℝ → ℝ := fun r => 1 - deriv f r ^ 2

/-- Positive scalar curvature on every positive-distance sphere. -/
theorem scalar_range {r : ℝ} (hr : 0 < r) : radialScalar f r ∈ Ioo 0 1 := by
  have hp := h.potential_slope_pos hr
  have hq := h.potential_slope_lt_one hr
  constructor
  · dsimp [radialScalar]
    nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + deriv f r by linarith)]
  · dsimp [radialScalar]
    nlinarith [sq_pos_of_pos hp]

end RadialModel
end BryantBlueprint
