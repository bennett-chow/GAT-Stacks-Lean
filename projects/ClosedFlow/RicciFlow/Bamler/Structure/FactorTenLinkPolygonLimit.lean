/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FactorTenLinkPolygon
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Limits of cyclic chord polygons

Euclidean input for Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, §17.1,
near line 7332), as recorded in the project notes,
"Testing a link circle with finitely many chords": one passes to limits of finitely many
chord lengths.

If `P i : ℕ → V` are `2m`-periodic point configurations whose one-step and two-step chord
lengths converge to `2 sin (h / 2)` and `2 sin h` (those of `2m` points with angular step `h`
on a unit circle) with `0 < h` and `m h < π`, we reach a contradiction: by Bolzano–Weierstrass
the edge vectors subconverge to a cyclic equal-chord polygon with zero sum, which is excluded
by `false_of_cyclic_equal_chord_polygon`.
-/

namespace RicciFlow.Bamler.Structure

open Filter Topology

/-- Periodic sequences are determined by their values modulo the period. -/
theorem eq_apply_mod_of_periodic {V : Type*} {n : ℕ} (f : ℕ → V)
    (hper : ∀ j, f (j + n) = f j) (j : ℕ) : f j = f (j % n) := by
  have key : ∀ r k, f (r + n * k) = f r := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div j n]
  exact key _ _

/-- Chord lengths of row configurations cannot converge to those of an arc of a unit circle
of length `2 m h < 2 π` sampled at `2m` equally spaced points. -/
theorem false_of_tendsto_cyclic_chords {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (m : ℕ) (hm : 0 < m) {h : ℝ} (hh : 0 < h) (hmh : (m : ℝ) * h < Real.pi)
    (P : ℕ → ℕ → V) (hper : ∀ i j, P i (j + 2 * m) = P i j)
    (hone : ∀ j, Filter.Tendsto (fun i => ‖P i (j + 1) - P i j‖) Filter.atTop
      (nhds (2 * Real.sin (h / 2))))
    (htwo : ∀ j, Filter.Tendsto (fun i => ‖P i (j + 2) - P i j‖) Filter.atTop
      (nhds (2 * Real.sin h))) : False := by
  set d : ℝ := 2 * Real.sin (h / 2) with hd_def
  have hm2 : 0 < 2 * m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hhpi : h < Real.pi := by nlinarith
  have hd : 0 < d := by
    have : 0 < Real.sin (h / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  -- edge vectors on ℕ and on `Fin (2m)`
  let Ed : ℕ → ℕ → V := fun i j => P i (j + 1) - P i j
  have hEmod : ∀ i j, Ed i j = Ed i (j % (2 * m)) := by
    intro i j
    refine eq_apply_mod_of_periodic (Ed i) (fun j => ?_) j
    simp only [Ed]
    rw [show j + 2 * m + 1 = j + 1 + 2 * m by omega, hper, hper]
  let E : ℕ → Fin (2 * m) → V := fun i k => Ed i k
  -- boundedness
  set R : ℝ := d + 1
  have hev : ∀ᶠ i in atTop, E i ∈ Metric.closedBall (0 : Fin (2 * m) → V) R := by
    have : ∀ᶠ i in atTop, ∀ k : Fin (2 * m), ‖E i k‖ ≤ R := by
      rw [Filter.eventually_all]
      intro k
      exact (hone k).eventually (Iic_mem_nhds (by simp [R]))
    filter_upwards [this] with i hi
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hi
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_closedBall) hev.frequently
  let e : ℕ → V := fun j => a ⟨j % (2 * m), Nat.mod_lt _ hm2⟩
  have hEe : ∀ j, Tendsto (fun n => Ed (φ n) j) atTop (𝓝 (e j)) := by
    intro j
    have := (continuous_apply (⟨j % (2 * m), Nat.mod_lt _ hm2⟩ : Fin (2 * m))).tendsto a
      |>.comp hlim
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply, E]
    exact (hEmod _ j).symm
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine false_of_cyclic_equal_chord_polygon m hm hh hmh hd e ?_ ?_ ?_ ?_
  · intro j
    simp only [e, Nat.add_mod_right]
  · intro j
    exact tendsto_nhds_unique ((continuous_norm.tendsto _).comp (hEe j))
      ((hone j).comp hφt)
  · intro j
    have h1 : Tendsto (fun n => Ed (φ n) j + Ed (φ n) (j + 1)) atTop
        (𝓝 (e j + e (j + 1))) := (hEe j).add (hEe (j + 1))
    have h2 := (continuous_norm.tendsto _).comp h1
    have h3 : 2 * d * Real.cos (h / 2) = 2 * Real.sin h := by
      have := Real.sin_two_mul (h / 2)
      rw [show 2 * (h / 2) = h by ring] at this
      rw [this, hd_def]
      ring
    rw [h3]
    refine tendsto_nhds_unique h2 (((htwo j).comp hφt).congr (fun n => ?_))
    simp only [Function.comp_apply, Ed]
    congr 1
    rw [show j + 1 + 1 = j + 2 by omega]
    abel
  · have h1 : Tendsto (fun n => ∑ j ∈ Finset.range (2 * m), Ed (φ n) j) atTop
        (𝓝 (∑ j ∈ Finset.range (2 * m), e j)) :=
      tendsto_finsetSum _ (fun j _ => hEe j)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr (fun n => ?_))
    simp only [Ed]
    rw [Finset.sum_range_sub (P (φ n)), show 2 * m = 0 + 2 * m by omega, hper]
    simp

end RicciFlow.Bamler.Structure
