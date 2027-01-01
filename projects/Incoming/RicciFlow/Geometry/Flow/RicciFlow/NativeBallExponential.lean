/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Covering.Vitali
import RicciFlow.Geometry.Flow.RicciFlow.NativeDropCover

/-! # A common exponential bound on nested balls -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The base point can be anywhere in the closed ball. The
margin condition is preserved under each smaller-ball estimate. -/
def nativeBallExpBound {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (ρ : Measure E) (u : E → ℝ) (c : E) (b K S : ℝ) : Prop :=
  ∀ (x : E) (r : ℝ), 0 < r → dist x c + 2 * r ≤ 2 * b →
    ∀ z ∈ closedBall x r, (∫ w in ball x r, Real.exp ((u z - u w) / K) ∂ρ) ≤
      S * ρ.real (ball x r)

/-- An improvement applicable with a common K across all scales
removes the temporary bound obtained by compactness. -/
def nativeBallExponentialContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (u : E → ℝ) (c : E) (b K : ℝ), 0 < K → ContinuousOn u (closedBall c (2 * b)) →
    (∀ S : ℝ, 0 ≤ S → nativeBallExpBound ρ u c b K S →
      nativeBallExpBound ρ u c b K (Real.exp 2 + S / 2)) →
    nativeBallExpBound ρ u c b K (2 * Real.exp 2)

/-- Compactness provides some finite bound. The infimum of
all bounds is itself admissible by testing each integral. -/
theorem native_ball_exponential : nativeBallExponentialContract := by
  intro E _ _ _ _ _ ρ _ u c b K hK hc himp
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let A := {S : ℝ | 0 ≤ S ∧ nativeBallExpBound ρ u c b K S}
  have hb : BddBelow A := ⟨0, fun _ h => h.1⟩
  have hsub (x) (r : ℝ) (h : dist x c + 2 * r ≤ 2 * b) (hr : 0 < r) :
      closedBall x r ⊆ closedBall c (2 * b) := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    linarith only [h, hr, hz, dist_triangle z x c]
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  have ha : A.Nonempty := by
    refine ⟨Real.exp (2 * M / K), (Real.exp_pos _).le, ?_⟩
    intro x r hr hx z hz
    have hd := hsub x r hx hr
    have hi := Real.continuous_exp.comp_continuousOn
      (((continuousOn_const (c := u z)).sub (hc.mono hd)).div_const K)
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on
      ((hi.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      (integrableOn_const measure_ball_ne_top) measurableSet_ball ?_
    intro w hw
    have h₁ := (le_abs_self _).trans (hM z (hd hz))
    have h₂ := (neg_le_abs _).trans (hM w (hd (ball_subset_closedBall hw)))
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hK.le)
  have hi : nativeBallExpBound ρ u c b K (sInf A) := by
    intro x r hr hx z hz
    have hm : 0 < ρ.real (ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos ρ x hr).ne' measure_ball_ne_top
    apply (div_le_iff₀ hm).mp
    exact le_csInf ha (fun _ h => (div_le_iff₀ hm).mpr (h.2 x r hr hx z hz))
  have hn : 0 ≤ sInf A := le_csInf ha (fun _ h => h.1)
  have ht := csInf_le hb (show Real.exp 2 + sInf A / 2 ∈ A from
    ⟨by positivity, himp _ hn hi⟩)
  intro x r hr hx z hz
  exact (hi x r hr hx z hz).trans
    (mul_le_mul_of_nonneg_right (by linarith only [ht]) measureReal_nonneg)

end DifferentialGeometry.PDE.RicciFlow
end
