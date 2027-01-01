/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Smooth radial approximation of open balls

Each profile is supported strictly inside the open ball. Squared-radius
profiles approach its indicator pointwise, including
zero at the boundary. Dominated convergence retains origin atoms and needs no
null-sphere hypothesis.
-/
open MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
namespace MeasureTheory
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- An open ball admits smooth squared-radius profiles, each compactly supported
inside the ball, with a common compact bound given by its closed ball and values
in [0,1]. The integral limit is the actual open-ball mass,
including for measures charging its center or boundary. -/
theorem exists_smooth_radial_ball_approximation {R : ℝ} (hR : 0 < R) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧
        HasCompactSupport (fun x : E => φ j (‖x‖ ^ 2)) ∧
        tsupport (fun x : E => φ j (‖x‖ ^ 2)) ⊆ ball 0 R ∧
        ∀ x : E, 0 ≤ φ j (‖x‖ ^ 2) ∧ φ j (‖x‖ ^ 2) ≤ 1) ∧
      (∀ x : E, Tendsto (fun j => φ j (‖x‖ ^ 2)) atTop
        (𝓝 ((ball (0 : E) R).indicator (fun _ => (1 : ℝ)) x))) ∧
      ∀ (μ : Measure E) [IsFiniteMeasureOnCompacts μ],
        Tendsto (fun j => ∫ x, φ j (‖x‖ ^ 2) ∂μ) atTop
          (𝓝 (μ.real (ball 0 R))) := by
  let φ (j : ℕ) (t : ℝ) := Real.smoothTransition (((j : ℝ) + 1) * (R ^ 2 - t) - 1)
  have hc (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ j) := by dsimp only [φ]; fun_prop
  have hz (j : ℕ) (x : E) (hx : R ≤ ‖x‖) : φ j (‖x‖ ^ 2) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hh : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR.le hx 2
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (j : ℝ) + 1 by positivity) (sub_nonpos.mpr hh)
    linarith
  have hs (j : ℕ) : tsupport (fun x : E => φ j (‖x‖ ^ 2)) ⊆ ball 0 R := by
    have hclosed : IsClosed {x : E | 1 ≤ ((j : ℝ) + 1) * (R ^ 2 - ‖x‖ ^ 2)} :=
      isClosed_le continuous_const (by fun_prop)
    have hsub : tsupport (fun x : E => φ j (‖x‖ ^ 2)) ⊆
        {x : E | 1 ≤ ((j : ℝ) + 1) * (R ^ 2 - ‖x‖ ^ 2)} := by
      apply closure_minimal _ hclosed
      intro x hx
      have hn : ¬ (((j : ℝ) + 1) * (R ^ 2 - ‖x‖ ^ 2) - 1 ≤ 0) := by
        intro hh
        exact hx (Real.smoothTransition.zero_of_nonpos hh)
      change 1 ≤ ((j : ℝ) + 1) * (R ^ 2 - ‖x‖ ^ 2)
      linarith
    intro x hx
    have hh := hsub hx
    change 1 ≤ ((j : ℝ) + 1) * (R ^ 2 - ‖x‖ ^ 2) at hh
    rw [mem_ball, dist_zero_right]
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (j : ℝ) + 1 by positivity)
      (sub_nonpos.mpr (pow_le_pow_left₀ hR.le (le_of_not_gt hn) 2))
    linarith
  have hb (j : ℕ) : HasCompactSupport (fun x : E => φ j (‖x‖ ^ 2)) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
      ((hs j).trans ball_subset_closedBall)
  have hl (x : E) : Tendsto (fun j => φ j (‖x‖ ^ 2)) atTop
      (𝓝 ((ball (0 : E) R).indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : x ∈ ball (0 : E) R
    · have hxR : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
      have hgap : 0 < R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (R ^ 2 - ‖x‖ ^ 2))
      have he : ∀ᶠ j : ℕ in atTop, φ j (‖x‖ ^ 2) = 1 := by
        filter_upwards [eventually_ge_atTop N] with j hj
        apply Real.smoothTransition.one_of_one_le
        have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
        have hinv : 2 / (R ^ 2 - ‖x‖ ^ 2) ≤ (j : ℝ) + 1 := by linarith
        have hm := mul_le_mul_of_nonneg_right hinv hgap.le
        rw [div_mul_cancel₀ 2 hgap.ne'] at hm
        linarith
      simpa only [indicator_of_mem hx] using tendsto_const_nhds.congr' (he.mono fun _ hh => hh.symm)
    · have hxR : R ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hx)
      simpa only [indicator_of_notMem hx] using
        (tendsto_const_nhds.congr fun j => (hz j x hxR).symm)
  refine ⟨φ, (fun j => ⟨hc j, hb j, hs j,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩), hl, ?_⟩
  intro μ hμ
  have hbound : Integrable ((closedBall (0 : E) R).indicator (fun _ => (1 : ℝ))) μ := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall (0 : E) R).measure_ne_top
  have hi := tendsto_integral_of_dominated_convergence
    ((closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)))
    (fun j => ((hc j).comp (contDiff_norm_sq ℝ)).continuous.aestronglyMeasurable)
    hbound
    (fun j => Eventually.of_forall fun x => by
      change ‖φ j (‖x‖ ^ 2)‖ ≤ (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) x
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ φ j (‖x‖ ^ 2) from
        Real.smoothTransition.nonneg _)]
      by_cases hx : x ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hx]; exact Real.smoothTransition.le_one _
      · rw [indicator_of_notMem hx]
        exact le_of_eq (hz j x (le_of_lt (by
          simpa only [mem_closedBall, dist_zero_right, not_le] using hx))))
    (Eventually.of_forall hl)
  simpa only [integral_indicator measurableSet_ball, integral_const, smul_eq_mul,
    mul_one, Function.comp_apply, Measure.real, Measure.restrict_apply_univ] using hi
end MeasureTheory
