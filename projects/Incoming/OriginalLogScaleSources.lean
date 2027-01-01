/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogScale
import OriginalFiberTubeSources

/-! # Polynomial changes of scale near the fiber -/
noncomputable section
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open Filter Set

/-- At a fixed center use the very same finite average at both radii.
Its individual potential rises are controlled by a common vanishing error. -/
def nativeMarkingScaleContract : Prop :=
  ∀ {R : Type*} [MetricSpace R] (F N : Set R) (W : ℝ → R → ℝ)
    (H C : ℝ) (e : ℝ → ℝ), 0 < C → Tendsto e (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ N, ∀ p ∈ F, dist x p ≤ H * r ^ 2 →
      ∃ (n : ℕ) (w : Fin n → ℝ) (a : Fin n → ℝ → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ v ≤ Real.log (Real.sqrt r), W (Real.exp v) x = ∑ i, w i * a i v) ∧
        ∀ i, ∃ (b da db ddb : ℝ → ℝ) (B : ℝ),
          b (Real.log (Real.sqrt r)) - b (Real.log r) ≤ e r ∧
          ∀ v ≤ Real.log (Real.sqrt r), HasDerivAt (a i) (da v) v ∧ HasDerivAt b (db v) v ∧
            HasDerivAt db (ddb v) v ∧ b v ≤ B ∧ da v ^ 2 ≤ C * ddb v) →
    ∀ A : ℕ, 1 < A →
      let ε := fun r => Real.sqrt (C * (2 * (A - 1 : ℝ)) * e r)
      Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ N, ∀ p ∈ F, dist x p ≤ H * r ^ 2 →
        |W (r ^ A) x - W r x| ≤ ε r

/-- Fix A before passing to small radii. Average only after the common
estimate holds for every active chart at the given center. -/
theorem native_marking_scale : nativeMarkingScaleContract := by
  intro R _ F N W H C e hC he hall A hA ε
  have hA' : (1 : ℝ) < A := by exact_mod_cast hA
  have hcoef : 0 < C * (2 * (A - 1 : ℝ)) :=
    mul_pos hC (mul_pos zero_lt_two (sub_pos.mpr hA'))
  constructor
  · simpa [ε] using (he.const_mul (C * (2 * (A - 1 : ℝ)))).sqrt
  filter_upwards [hall, Ioo_mem_nhdsGT zero_lt_one] with r hr hr'
  intro x hx p hp hdist
  obtain ⟨n, w, a, hw, hsum, hrep, hpot⟩ := hr x hx p hp hdist
  have hlog := Real.log_neg hr'.1 hr'.2
  have hst : Real.log (r ^ A) < Real.log r := by
    rw [Real.log_pow]
    simpa using mul_lt_mul_of_neg_right hA' hlog
  have htu : Real.log r < Real.log (Real.sqrt r) := by
    rw [Real.log_sqrt hr'.1.le]
    linarith
  have hratio : Real.log r - Real.log (r ^ A) =
      2 * (A - 1 : ℝ) * (Real.log (Real.sqrt r) - Real.log r) := by
    rw [Real.log_pow, Real.log_sqrt hr'.1.le]
    ring
  have hbound (i) : |a i (Real.log (r ^ A)) - a i (Real.log r)| ≤ ε r := by
    obtain ⟨b, da, db, ddb, B, hgap, h⟩ := hpot i
    apply Real.abs_le_sqrt
    exact (native_log_scale (a i) b da db ddb _ _ _ B C _ hst htu hC hratio h).trans
      (mul_le_mul_of_nonneg_left hgap hcoef.le)
  have hleft := hrep _ (hst.trans htu).le
  have hright := hrep _ htu.le
  rw [Real.exp_log (pow_pos hr'.1 A)] at hleft
  rw [Real.exp_log hr'.1] at hright
  rw [hleft, hright, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * ε r := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hbound i) (hw i)
    _ = ε r := by rw [← Finset.sum_mul, hsum, one_mul]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_marking_scale))

end DifferentialGeometry.PDE.RicciFlow
end
