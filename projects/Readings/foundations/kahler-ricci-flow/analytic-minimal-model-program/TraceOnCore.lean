/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TensorTrace
import RicciFlow.Analysis.Elliptic.PoleContact

/-! # From a trace contact to bounds on regular compact sets

At each smoothing the trace is bounded on the resolution, with a
possibly very large bound. Only attainment uses that bound. The
estimate on a compact set depends on the lower bounds for its two
logarithmic functions.
-/

open Filter
open scoped Topology

namespace Real

variable {X : Type*} [TopologicalSpace X] {P ℓ u : X → ℝ}
  {K U V D F : ℝ}

/-- The upper bound for the corrected logarithm does not use a
lower bound for the divisor potential. -/
theorem correction_pole (hK : 0 < K) (pole : Tendsto ℓ (cocompact X) atBot)
    (upper : ∀ x, P x ≤ V) (bound : ∀ x, |u x| ≤ U) :
    Tendsto (fun x => P x + K * (ℓ x - u x)) (cocompact X) atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [pole.eventually (eventually_le_atBot ((b - V) / K - U))] with x hx
  have h : ℓ x - u x ≤ (b - V) / K := by linarith [(abs_le.mp (bound x)).1]
  linarith [(le_div_iff₀ hK).mp h, upper x]

omit [TopologicalSpace X] in
/-- Evaluate the penalized quantity at x and at a point y of maximum.
Only x needs lower bounds for the two potentials. -/
theorem trace_from_contact {T M : ℝ} {x y : X} {S : X → ℝ}
    (pos : ∀ z, 0 < S z) (hK : 0 < K) (nonpos : ℓ y ≤ 0)
    (upper : P y ≤ V) (bound : ∀ z, |u z| ≤ U)
    (lp : -D ≤ P x) (ll : -F ≤ ℓ x)
    (contact : S y ≤ T) (cost : V + D + K * (F + 2 * U) ≤ M)
    (maximal : log (S x) + (P x + K * (ℓ x - u x)) ≤
      log (S y) + (P y + K * (ℓ y - u y))) :
    S x ≤ T * exp M := by
  have dif : ℓ y - u y - (ℓ x - u x) ≤ F + 2 * U := by
    linarith [(abs_le.mp (bound y)).1, (abs_le.mp (bound x)).2]
  have le : log (S x) ≤ log (S y) + M := by
    linarith [mul_le_mul_of_nonneg_left dif hK.le]
  have h := exp_le_exp.mpr le
  rw [exp_add, exp_log (pos x), exp_log (pos y)] at h
  exact h.trans (mul_le_mul_of_nonneg_right contact (exp_pos _).le)

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
  {w : X → H} {L C B c N : ℝ}

/-- Common constants on a compact core. A point of the core provides
nonemptiness, even when the regular locus itself is noncompact. -/
theorem trace_on_core (hK : 0 < K) (margin : C + B + 1 ≤ K * c)
    (hw : ∀ y, w y ≠ 0) (hs : Continuous (fun y => ‖w y‖ ^ 2))
    (finite : BddAbove (Set.range fun y => ‖w y‖ ^ 2))
    (cp : Continuous P) (cl : Continuous ℓ) (cu : Continuous u)
    (pole : Tendsto ℓ (cocompact X) atBot)
    (upper : ∀ y, P y ≤ V) (nonpos : ∀ y, ℓ y ≤ 0) (bound : ∀ y, |u y| ≤ U)
    (frame : ∀ y, HasTraceFrame ι w (fun z => P z + K * (ℓ z - u z)) L C B K c N y)
    (x : X) (lp : -D ≤ P x) (ll : -F ≤ ℓ x) :
    ‖w x‖ ^ 2 ≤ (L + K * N) * exp (V + D + K * (F + 2 * U)) := by
  let : Nonempty X := ⟨x⟩
  have pos (y : X) := pow_pos (norm_pos_iff.mpr (hw y)) 2
  obtain ⟨y, peak⟩ := exists_log_pole_max hs pos finite
    (cp.add ((cl.sub cu).const_mul K)) (correction_pole hK pole upper bound) zero_lt_one
  simp only [one_mul] at peak
  have contact := (frame y).at_contact (hw y) margin peak
  exact trace_from_contact (S := fun z => ‖w z‖ ^ 2) pos hK (nonpos y) (upper y)
    bound lp ll contact le_rfl (peak x)

end Real
