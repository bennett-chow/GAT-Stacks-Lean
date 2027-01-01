/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogSum
import OriginalDiscPowerBoundSources

/-! # The positive Levi term of the inverse rows -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Near a point choose just one nonzero model component.
The other rows may vanish or change their nonzero loci. The
logarithmic sum dominates the Levi form of the model potential. -/
def nativeDiscRowDirectionContract : Prop :=
  ∀ {E ι L : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [Fintype L]
    (w : ι → E → ℂ) (F : L → ι → E → ℂ) (x : E) (k : ι),
    (∀ j, ContDiffAt ℂ 2 (w j) x) → (∀ r, ContDiffAt ℂ 2 (F r k) x) →
    w k x ≠ 0 → (∃ r j, F r j x ≠ 0) →
    (∀ᶠ y in 𝓝 x, ∀ r j, F r j y * w k y = F r k y * w j y) →
    let u := fun y => Real.log (∑ j, ‖w j y‖ ^ 2)
    let s := fun y => Real.log (∑ r, ∑ j, ‖F r j y‖ ^ 2)
    ContDiffAt ℝ 2 s x ∧ ∀ v, nativeDiscLevi u x v ≤ nativeDiscLevi s x v

/-- Use a single model component near the point, including
points where the nonzero rows change. -/
theorem native_disc_row_direction : nativeDiscRowDirectionContract := by
  intro E ι L _ _ _ _ w F x k hw hF hk hn he u s
  obtain ⟨r, j, hj⟩ := hn
  have hn' : F r k x ≠ 0 := by
    intro h
    exact (mul_ne_zero hj hk) ((he.self_of_nhds r j).trans (by rw [h, zero_mul]))
  let a := fun t y => F t k y / w k y
  have ha (t) : ContDiffAt ℂ 2 (a t) x := (hF t).div (hw k) hk
  let v := fun y => Real.log (∑ t, ‖a t y‖ ^ 2)
  have hr : a r x ≠ 0 := div_ne_zero hn' hk
  obtain ⟨hu, _⟩ := native_disc_log_sum w x hw ⟨k, hk⟩
  obtain ⟨hv, hp⟩ := native_disc_log_sum a x ha ⟨r, hr⟩
  let U := fun y => u y + 1 * v y + 0
  obtain ⟨hc, hd⟩ := native_disc_affine_levi u v x 1 0 hu hv
  have heq : s =ᶠ[𝓝 x] U := by
    filter_upwards [he, (hw k).continuousAt.eventually (eventually_ne_nhds hk),
      (ha r).continuousAt.eventually (eventually_ne_nhds hr)] with y hy hky hry
    have h (t i) : F t i y = a t y * w i y := by
      unfold a
      rw [div_mul_eq_mul_div, eq_div_iff hky, hy]
    have hwpos : 0 < ∑ i, ‖w i y‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ _, by positivity⟩
    have hapos : 0 < ∑ t, ‖a t y‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨r, Finset.mem_univ _, by positivity⟩
    have hm : (∑ t, ∑ i, ‖F t i y‖ ^ 2) =
        (∑ t, ‖a t y‖ ^ 2) * (∑ i, ‖w i y‖ ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      simp only [h, norm_mul, mul_pow]
    unfold s U u v
    rw [hm, Real.log_mul hapos.ne' hwpos.ne', one_mul, add_zero, add_comm]
  refine ⟨hc.congr_of_eventuallyEq heq, ?_⟩
  intro ξ
  have hx : nativeDiscLevi s x ξ = nativeDiscLevi U x ξ := by
    unfold nativeDiscLevi
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [hx, hd ξ, one_mul]
  exact le_add_of_nonneg_right (hp ξ)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_row_direction))

end DifferentialGeometry.PDE.RicciFlow
end
