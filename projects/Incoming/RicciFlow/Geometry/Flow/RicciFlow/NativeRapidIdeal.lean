/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Algebra.MvPolynomial
import RicciFlow.Geometry.Flow.RicciFlow.NativeRootDisplacement

/-! # The ideal of polynomial residuals at all powers -/
noncomputable section
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow
open Filter Set

/-- The ideal depends on the given filter and the actual points. Each
individual polynomial is tested at all natural exponents. -/
def nativeRapidIdealContract : Prop :=
  ∀ {m : ℕ} {ι : Type*} (l : Filter ι) (r : ι → ℝ) (x : ι → Fin m → ℂ) (R : ℝ),
    Tendsto r l (𝓝[>] 0) → (∀ᶠ i in l, ‖x i‖ ≤ R) →
    ∃ I : Ideal (MvPolynomial (Fin m) ℂ), ∀ P, P ∈ I ↔
      ∀ n : ℕ, ∀ᶠ i in l, ‖MvPolynomial.eval (x i) P‖ ≤ r i ^ n

/-- Absorb a sum or a bounded polynomial multiplier using one more
power of the radius. No bound is needed uniformly over multipliers. -/
theorem native_rapid_ideal : nativeRapidIdealContract := by
  intro m ι l r x R hr hx
  obtain ⟨hr₀, hrpos⟩ := tendsto_nhdsWithin_iff.mp hr
  let S := {P : MvPolynomial (Fin m) ℂ |
    ∀ n : ℕ, ∀ᶠ i in l, ‖MvPolynomial.eval (x i) P‖ ≤ r i ^ n}
  have absorb (C : ℝ) (n : ℕ) : ∀ᶠ i in l, C * r i ^ (n + 1) ≤ r i ^ n := by
    have hc : Tendsto (fun i => C * r i) l (𝓝 0) := by simpa using hr₀.const_mul C
    filter_upwards [hrpos, hc.eventually (gt_mem_nhds zero_lt_one)] with i hi h
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hi) n) (le_of_lt h)
  refine ⟨{ carrier := S, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro P Q hP hQ n
    filter_upwards [hP (n + 1), hQ (n + 1), absorb 2 n] with i hp hq h
    rw [map_add]
    exact (norm_add_le _ _).trans ((add_le_add hp hq).trans (by rwa [two_mul] at h))
  · intro n
    filter_upwards [hrpos] with i hi
    rw [map_zero, norm_zero]
    exact pow_nonneg (le_of_lt hi) n
  · intro P Q hQ n
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin m → ℂ) R).exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval P).continuousOn
    filter_upwards [hx, hQ (n + 1), absorb C n] with i hi hq h
    have hb := hC (x i) (by rwa [Metric.mem_closedBall, dist_zero_right])
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_mul hb hq (norm_nonneg _) ((norm_nonneg _).trans hb)).trans h

end DifferentialGeometry.PDE.RicciFlow
end
