/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDropCover
import OriginalRadialBarrierSources

/-! # An improvement for exponential averages -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Bound the average on the parent from normalized bounds on the
smaller balls. Only the mean on twice the parent enters the cost. -/
def nativeExponentialCoverContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (f : E → ℝ) (x : E) (r K D S : ℝ), 0 < r → 0 < K → 0 ≤ D → 0 ≤ S →
    D * 8 ^ Module.finrank ℝ E < K →
    Real.exp 1 * 4 ^ Module.finrank ℝ E * D ≤ K / 2 →
    ContinuousOn f (closedBall x (2 * r)) → (∀ w ∈ ball x (2 * r), 0 ≤ f w) →
    (∫ w in ball x (2 * r), f w ∂ρ) ≤ D * ρ.real (ball x r) →
    (∀ y ∈ closedBall x r, ∀ s : ℝ, 0 < s → s ≤ r / 2 → ∀ z ∈ closedBall y s,
      (∫ w in ball y s, Real.exp ((f w - f z) / K) ∂ρ) ≤ S * ρ.real (ball y s)) →
    (∫ w in ball x r, Real.exp (f w / K) ∂ρ) ≤ (Real.exp 2 + S / 2) * ρ.real (ball x r)

private theorem finite_exponential_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (g : E → ℝ) (x : E) (r : ℝ) (I : Finset E) (W : E → Set E)
    (hi : IntegrableOn g (ball x r) ρ) (hn : ∀ w, 0 ≤ g w)
    (hm : ∀ y ∈ I, MeasurableSet (W y)) (hw : ∀ y ∈ I, IntegrableOn g (W y) ρ)
    (hb : ∀ w ∈ ball x r, g w ≤ Real.exp 2 ∨ ∃ y ∈ I, w ∈ W y) :
    (∫ w in ball x r, g w ∂ρ) ≤
      Real.exp 2 * ρ.real (ball x r) + ∑ y ∈ I, ∫ w in W y, g w ∂ρ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let Z := fun y => (W y).indicator g
  have hZ (y) (hy : y ∈ I) : Integrable (Z y) ρ :=
    (hw y hy).integrable_indicator (hm y hy)
  have hsum := integrable_finsetSum I (f := Z) hZ
  have ht (w) (y) : 0 ≤ Z y w := indicator_nonneg (fun p _ => hn p) _
  have hs (w) : 0 ≤ ∑ y ∈ I, Z y w := Finset.sum_nonneg (fun y _ => ht w y)
  have hc : IntegrableOn (fun _ => Real.exp 2) (ball x r) ρ :=
    integrableOn_const measure_ball_ne_top
  have hpoint (w) (h : w ∈ ball x r) : g w ≤ Real.exp 2 + ∑ y ∈ I, Z y w := by
    rcases hb w h with h' | ⟨y, hy, hwy⟩
    · exact h'.trans (le_add_of_nonneg_right (hs w))
    have hle := Finset.single_le_sum (f := fun p => Z p w) (fun p _ => ht w p) hy
    rw [show Z y w = g w from indicator_of_mem hwy g] at hle
    exact hle.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  refine (setIntegral_mono_on hi (hc.add hsum.integrableOn) measurableSet_ball hpoint).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hc hsum.integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
  refine add_le_add le_rfl ((setIntegral_le_integral hsum (ae_of_all _ hs)).trans_eq ?_)
  rw [integral_finsetSum I hZ]
  exact Finset.sum_congr rfl fun y hy => integral_indicator (hm y hy)

/-- The factor 8 ensures a nearby low point. Only 4 enters
the measure ratio for the final sum of the covering balls. -/
theorem native_exponential_cover : nativeExponentialCoverContract := by
  intro E _ _ _ _ _ ρ _ f x r K D S hr hk _ hS h₈ h₄ hc hn hm hbound
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  have he : ρ.real (ball x r) = 8 ^ d * ρ.real (ball x (r / 8)) := by
    convert native_real_ball_scale ρ x x (by norm_num : (0 : ℝ) < 8) (r / 8) using 3
    ring
  have hpos : 0 < ρ.real (ball x (r / 8)) := ENNReal.toReal_pos
    (measure_ball_pos ρ x (by positivity)).ne' measure_ball_ne_top
  have hsmall : D * ρ.real (ball x r) < K * ρ.real (ball x (r / 8)) := by
    rw [he, ← mul_assoc]
    exact mul_lt_mul_of_pos_right h₈ hpos
  obtain ⟨t, I, ht, hcov, hmass⟩ := native_drop_cover ρ f x r K hr hk hc hn (hm.trans_lt hsmall)
  let W := fun y => ball y (4 * t y)
  let g := fun w => Real.exp (f w / K)
  have hcont : ContinuousOn g (closedBall x (2 * r)) :=
    Real.continuous_exp.comp_continuousOn (hc.div_const K)
  have hi : IntegrableOn g (ball x (2 * r)) ρ :=
    (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hw (y) (hy : y ∈ I) : W y ⊆ ball x (2 * r) := by
    intro w hwy
    apply mem_ball.mpr
    linarith only [mem_ball.mp hwy, (ht y hy).2.2.1,
      mem_closedBall.mp (ht y hy).1, dist_triangle w y x, hr]
  have hle (y) (hy : y ∈ I) : (∫ w in W y, g w ∂ρ) ≤
      (Real.exp 1 * 4 ^ d * S) * ρ.real (ball y (t y)) := by
    obtain ⟨hy', ht', ht'', z, hz, hfz⟩ := ht y hy
    have hj := hbound y hy' (4 * t y) (by positivity) ht'' z hz
    have hgz : Real.exp (f z / K) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((div_le_one hk).mpr hfz)
    have hg : g = fun w => Real.exp (f z / K) * Real.exp ((f w - f z) / K) := by
      funext w
      rw [← Real.exp_add, show f z / K + (f w - f z) / K = f w / K by ring]
    rw [hg, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le).trans ?_
    rw [native_real_ball_scale ρ y y (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_right hgz
      (mul_nonneg hS (mul_nonneg (by positivity) measureReal_nonneg))).trans_eq (by
        unfold d; ring)
  have hcase (w) (hw' : w ∈ ball x r) : g w ≤ Real.exp 2 ∨ ∃ y ∈ I, w ∈ W y := by
    rcases le_total (f w) (2 * K) with h | h
    · exact Or.inl (Real.exp_le_exp.mpr ((div_le_iff₀ hk).mpr h))
    · exact Or.inr (hcov w (ball_subset_closedBall hw') h)
  refine (finite_exponential_sum ρ g x r I W (hi.mono_set
    (ball_subset_ball (by linarith))) (fun _ => (Real.exp_pos _).le)
    (fun _ _ => measurableSet_ball) (fun y hy => hi.mono_set (hw y hy)) hcase).trans ?_
  rw [add_mul]
  refine add_le_add le_rfl ((Finset.sum_le_sum hle).trans ?_)
  rw [← Finset.mul_sum]
  apply le_of_mul_le_mul_left _ hk
  have h₁ := mul_le_mul_of_nonneg_left (hmass.trans hm)
    (show 0 ≤ Real.exp 1 * 4 ^ d * S by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₄
    (mul_nonneg hS (show 0 ≤ ρ.real (ball x r) from measureReal_nonneg))
  unfold d at *
  linarith only [h₁, h₂]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_exponential_cover))

end DifferentialGeometry.PDE.RicciFlow
end
