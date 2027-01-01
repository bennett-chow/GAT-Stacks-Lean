/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.IntrinsicEnd
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Quantitative convergence from the normal-flow metric evolution

Zhao and Zhu, *Rigidity of the Bryant Ricci soliton*, §2.2, integrate the equation
for the normalized level metric after controlling the tangential Ricci defect.
The integration below retains the decay exponent and the pointwise constants.
-/

noncomputable section
open Manifold Filter Set
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

/-- Integrating a power-law derivative bound using its known limit at infinity. -/
theorem abs_sub_limit_le_rpow_of_derivative {F V : ℝ → ℝ} {L q s D : ℝ}
    (hq : 0 < q) (hs : 0 < s) (hlim : Tendsto F atTop (𝓝 L))
    (hd : ∀ t, s ≤ t → HasDerivAt F (V t) t)
    (hb : ∀ t, s ≤ t → |V t| ≤ D * t ^ (-q - 1)) :
    |F s - L| ≤ (D / q) * s ^ (-q) := by
  let P (t : ℝ) := D / q * t ^ (-q)
  have hP (t : ℝ) (ht : s ≤ t) : HasDerivAt P (-(D * t ^ (-q - 1))) t := by
    have h := (Real.hasDerivAt_rpow_const (p := -q) (Or.inl (hs.trans_le ht).ne')).const_mul (D / q)
    convert h using 1
    field_simp [hq.ne']
  have hp₀ : Tendsto P atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := D / q)).mul (tendsto_rpow_neg_atTop hq)
  have hplus := fun t ht => (hd t ht).add (hP t ht)
  have hminus := fun t ht => (hd t ht).sub (hP t ht)
  have hbu (t : ℝ) (ht : s ≤ t) : V t + -(D * t ^ (-q - 1)) ≤ 0 := by
    linarith only [(abs_le.mp (hb t ht)).2]
  have hbl (t : ℝ) (ht : s ≤ t) : 0 ≤ V t - -(D * t ^ (-q - 1)) := by
    linarith only [(abs_le.mp (hb t ht)).1]
  have hu : AntitoneOn (F + P) (Ici s) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s)
    (fun t ht => (hplus t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hplus t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hbu t (interior_subset ht))
  have hl : MonotoneOn (F - P) (Ici s) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
    (fun t ht => (hminus t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hminus t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hbl t (interior_subset ht))
  have hu' : L ≤ (F + P) s := le_of_tendsto
    (by simpa only [Pi.add_apply, add_zero] using hlim.add hp₀)
    ((eventually_ge_atTop s).mono (fun t ht => hu (le_refl s) ht ht))
  have hl' : (F - P) s ≤ L := ge_of_tendsto
    (by simpa only [Pi.sub_apply, sub_zero] using hlim.sub hp₀)
    ((eventually_ge_atTop s).mono (fun t ht => hl (le_refl s) ht ht))
  change L ≤ F s + P s at hu'
  change F s - P s ≤ L at hl'
  exact abs_le.mpr ⟨by linarith only [hu'], by linarith only [hl']⟩

namespace NormalEndChart
local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The tangential Ricci term left after subtracting homothetic expansion in the
actual potential-level coordinate identification. -/
def angularEvolutionDefect (t : ℝ) (θ v w : E) : ℝ :=
  2 * (1 - metricScalarAt g (C.chart (t • θ)))⁻¹ * C.angularRicciForm t θ v w -
    C.angularForm t θ v w / t

/-- The exact derivative of the normalized metric in the fixed normal gauge. -/
theorem hasDerivAt_normalized_angularForm (hs : PositiveSolitonChart g f) {t : ℝ}
    (ht : C.start < t) {θ : E} (hθ : ‖θ‖ = 1) (v w : E)
    (hR : metricScalarAt g (C.chart (t • θ)) < 1) :
    HasDerivAt (fun a => C.angularForm a θ v w / (4 * a))
      (C.angularEvolutionDefect t θ v w / (4 * t)) t := by
  have hp := C.start_pos.trans ht
  have hd := (C.hasDerivAt_angularForm hs ht hθ v w hR).div
    ((hasDerivAt_id t).const_mul 4) (by positivity : 4 * t ≠ 0)
  convert hd using 1
  · rfl
  · unfold angularEvolutionDefect
    simp only [id_eq]
    field_simp [hp.ne']

/-- A power-law bound on the tangential Ricci defect gives the same power-law rate
to the prescribed round limit, uniformly whenever the input bound is uniform. -/
theorem angularForm_rate_of_Ricci_defect (hs : PositiveSolitonChart g f) (hr : C.RoundLimit)
    {q s D : ℝ} (hq : 0 < q) (hs₀ : C.start < s) {θ : E} (hθ : ‖θ‖ = 1) (v w : E)
    (hR : ∀ t, s ≤ t → metricScalarAt g (C.chart (t • θ)) < 1)
    (hD : ∀ t, s ≤ t → |C.angularEvolutionDefect t θ v w| ≤ D * t ^ (-q)) :
    |C.angularForm s θ v w / (4 * s) - ⟪angularPart θ v, angularPart θ w⟫_ℝ| ≤
      (D / 4 / q) * s ^ (-q) := by
  apply abs_sub_limit_le_rpow_of_derivative hq (C.start_pos.trans hs₀) (hr θ hθ v w)
    (fun t ht => C.hasDerivAt_normalized_angularForm hs (hs₀.trans_le ht) hθ v w (hR t ht))
  intro t ht
  have hp := C.start_pos.trans (hs₀.trans_le ht)
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * t), Real.rpow_sub hp, Real.rpow_one]
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 4 * t)).2 (hD t ht) |>.trans_eq
  field_simp [hp.ne']

end NormalEndChart
end BryantBlueprint
