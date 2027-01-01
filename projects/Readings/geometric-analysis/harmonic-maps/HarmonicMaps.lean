/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.DeTurck.HarmonicMapTension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four steps in harmonic map heat flow

The circle calculations use a real lift. The kernel comparison starts after
the parabolic inequality, and the convergence argument after local contraction.
-/

open MeasureTheory Filter Topology Real
namespace RicciFlow.HarmonicMaps

/-- A linear function plus one decaying Fourier mode. -/
noncomputable def angle (k a t x : ℝ) : ℝ := k * x + a * exp (-t) * sin x

/-- The lifted angle satisfies the scalar heat equation. -/
theorem angle_heat (k a t x : ℝ) :
    HasDerivAt (fun s => angle k a s x) (deriv (deriv (angle k a t)) x) t := by
  have hx (y : ℝ) : HasDerivAt (angle k a t) (k + a * exp (-t) * cos y) y := by
    unfold angle
    simpa only [Pi.add_def, mul_one] using (((hasDerivAt_id' y).const_mul k).add
      ((hasDerivAt_sin y).const_mul (a * exp (-t))))
  have hxx := ((hasDerivAt_cos x).const_mul (a * exp (-t))).const_add k
  rw [show deriv (angle k a t) = _ from funext (fun y => (hx y).deriv), hxx.deriv]
  unfold angle
  apply (((((hasDerivAt_id' t).neg.exp).const_mul a).mul_const (sin x)).const_add
    (k * x)).congr_deriv
  simp only [Pi.neg_apply]
  ring

/-- A lift with prescribed displacement costs at least the linear lift's energy. -/
theorem lift_energy {u v : ℝ → ℝ} {L k : ℝ} (hL : 0 ≤ L) (hv : Continuous v)
    (hd : ∀ x ∈ Set.uIcc 0 L, HasDerivAt u (v x) x) (hu : u L - u 0 = L * k) :
    L * k ^ 2 / 2 ≤ (∫ x in (0 : ℝ)..L, v x ^ 2) / 2 := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => 2 * k * v x - k ^ 2)
    (g := fun x => v x ^ 2) hL
    (((hv.const_mul _).sub continuous_const).intervalIntegrable _ _)
    ((hv.pow 2).intervalIntegrable _ _) (fun x _ => by nlinarith [sq_nonneg (v x - k)])
  rw [intervalIntegral.integral_sub ((hv.const_mul _).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hv.intervalIntegrable _ _), hu] at hm
  linarith

/-- Compare with a fixed-time kernel, then use only the earlier total energy. -/
theorem kernel_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p e : X → ℝ} {K A E z : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hp : ∀ y, p y ≤ K) (he : ∀ y, 0 ≤ e y)
    (hi : Integrable e μ) (hj : Integrable (fun y => p y * e y) μ)
    (hE : ∫ y, e y ∂μ ≤ E) (hz : z ≤ A * ∫ y, p y * e y ∂μ) :
    z ≤ A * (K * E) := by
  apply hz.trans
  apply mul_le_mul_of_nonneg_left _ hA
  have h := integral_mono hj (hi.const_mul K)
    (fun y => mul_le_mul_of_nonneg_right (hp y) (he y))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hE hK)

/-- Once sufficiently close, the distance to the limit cannot increase.
An unbounded sequence of close times therefore gives convergence. -/
theorem trapped_limit {d : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ t ≥ 0, 0 ≤ d t)
    (hnear : ∀ ε > 0, ∀ T : ℝ, ∃ s ≥ T, d s < ε)
    (hstay : ∀ s ≥ 0, d s < r → ∀ t ≥ s, d t ≤ d s) :
    Tendsto d atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact eventually_atTop.2 ⟨0, fun t ht => hb.trans_le (hd t ht)⟩
  · obtain ⟨s, hs, h⟩ := hnear (min r b) (lt_min hr hb) 0
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
    exact eventually_atTop.2 ⟨s, fun t ht => (hstay s hs h₁ t ht).trans_lt h₂⟩

end RicciFlow.HarmonicMaps

#check @RicciFlow.HarmonicMaps.angle_heat
#print axioms RicciFlow.HarmonicMaps.angle_heat
#check @RicciFlow.HarmonicMaps.lift_energy
#print axioms RicciFlow.HarmonicMaps.lift_energy
#check @RicciFlow.HarmonicMaps.kernel_bound
#print axioms RicciFlow.HarmonicMaps.kernel_bound
#check @RicciFlow.HarmonicMaps.trapped_limit
#print axioms RicciFlow.HarmonicMaps.trapped_limit
#check @DifferentialGeometry.PDE.RicciFlow.Pullback.idTension_eq
#print axioms DifferentialGeometry.PDE.RicciFlow.Pullback.idTension_eq
