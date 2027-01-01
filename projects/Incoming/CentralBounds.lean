/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the outgoing central comparison.
-/
import CentralGrid
import RicciFlow.Analysis.Elliptic.ClockSubsolution
import RicciFlow.Analysis.Elliptic.ImplicitGrid

/-! # Estimates for the actual exponential grid near the initial face

The lower bound uses only affine interpolation in the current class.
The upper bound uses the prescribed scalar equation in that same class.
-/

open Filter Set MeasureTheory Real
open scoped Topology

namespace MMPCheck

/-- For the initial comparison a linear cost suffices. This backward
support estimate also applies when the step sizes vary. -/
theorem central_time_input {F : ℝ → ℝ} {a t v d T : ℝ} (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hat : a < t) (ht : t < T)
    (hc : ConcaveOn ℝ (Ioo 0 T) (fun s => F s - d * s * log s))
    (hF : Tendsto F (𝓝[>] 0) (𝓝 (F 0))) (hv : HasDerivAt F v t) :
    F a + d * a ≤ F t - (t - a) * v + d * t := by
  have hs := central_support ha hat ht hc hF hv
  rcases ha.eq_or_lt with rfl | hpos
  · linarith only [hs]
  have hlog := mul_le_mul_of_nonneg_left (log_le_log hpos hat.le) (mul_nonneg hd hpos.le)
  linarith only [hs, hlog]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X}
    {n N : ℕ} {T b B C a : ℝ} {s : ℕ → ℝ} {u : ℕ → X → ℝ}

/-- An affine lower comparison and the prescribed flow supply both bounds.
The current mass is used at the new time in every step. -/
theorem central_grid_bounds {F v : ℝ → X → ℝ} {A : X → ℝ}
    (hb : T < b) (ha : 0 < a)
    (fixed : ∀ r ∈ Ioc 0 T, IsLocalFixedMass (P r) (m r))
    (h₀ : Measurable (F 0)) (hA : Measurable A)
    (cost : ∀ x, -B ≤ A x ∧ A x ≤ C + 2 * log a)
    (low : ∀ r ∈ Ioc 0 T, (fun x => F 0 x + r * A x) ∈ P r ∧
      μ.withDensity (fun _ => ENNReal.ofReal (a * r ^ n)) ≤ m r (fun x => F 0 x + r * A x))
    (hc : ∀ᵐ x ∂μ, ConcaveOn ℝ (Ioo 0 b) (fun t => F t x - 2 * n * t * log t))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (F 0 x)))
    (hv : ∀ r ∈ Ioc 0 T, ∀ᵐ x ∂μ, HasDerivAt (fun t => F t x) (v r x) r)
    (flow : ∀ r ∈ Ioc 0 T, F r ∈ P r ∧
      m r (F r) = μ.withDensity (fun x => ENNReal.ofReal (exp (v r x / 2))))
    (grid : IsImplicitGrid μ (F 0) T P m N s u) :
    ∀ j ≤ N, ∀ x, F 0 x - s j * B + lowerClock n C (s j) ≤ u j x ∧
      u j x ≤ F (s j) x + 2 * n * s j := by
  have time (j) (hj : j ≤ N) : 0 ≤ s j := by
    cases j with
    | zero => exact grid.start.ge
    | succ k => exact (grid.time hj).1.le
  have lower (j) (hj : j ≤ N) : ∀ x, F 0 x + s j * A x + lowerClock n C (s j) ≤ u j x := by
    induction j with
    | zero => simp [grid.start, grid.init, lowerClock_zero]
    | succ k ih =>
      have hk : k < N := hj
      have htime := grid.time hk
      exact (grid.solve k hk).lower_clock (fixed _ htime) (time k hk.le) (grid.inc k hk) ha
        h₀ hA (fun x => (cost x).2) (low _ htime).1 (low _ htime).2 (ih hk.le)
  have meas (k) (hk : k < N) : Measurable (u k) := by
    cases k with
    | zero => rwa [grid.init]
    | succ j =>
      exact ((fixed _ (grid.time (Nat.lt_of_succ_lt hk))).continuous _
        (grid.solve j (Nat.lt_of_succ_lt hk)).1).measurable
  have up (j) (hj : j ≤ N) : ∀ x, u j x ≤ F (s j) x + 2 * n * s j := by
    induction j with
    | zero => simp [grid.start, grid.init]
    | succ k ih =>
      have hk : k < N := hj
      have ts := grid.time hk
      have hh := sub_pos.mpr (grid.inc k hk)
      have sol := central_old_input hh (flow _ ts).1 (flow _ ts).2
      have rhs := sol.add_const (fixed _ ts) (2 * n * s (k + 1))
      apply (grid.solve k hk).mono rhs (fixed _ ts) hh (meas k hk)
      filter_upwards [hc, ht, hv _ ts] with x hcx htx hvx
      exact (ih hk.le x).trans (central_time_input (by positivity) (time k hk.le)
        (grid.inc k hk) (ts.2.trans_lt hb) hcx htx hvx)
  intro j hj x
  refine ⟨?_, up j hj x⟩
  linarith only [mul_le_mul_of_nonneg_left (cost x).1 (time j hj), lower j hj x]

end MMPCheck
