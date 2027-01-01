/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Function.BallQuantizer
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Finite approximations with continuity cells
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Finitely many balls of small radius and null boundary cover all but
arbitrarily small probability mass. -/
theorem exists_finite_null_frontier_balls
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ (c : ℕ → X) (r : ℕ → ℝ) (N : ℕ),
      (∀ i, 0 < r i ∧ r i < ε) ∧
      (∀ i, (μ : Measure X) (frontier (Metric.ball (c i) (r i))) = 0) ∧
      (μ : Measure X) (⋃ i ∈ Finset.range N, Metric.ball (c i) (r i))ᶜ < δ := by
  classical
  let : Nonempty X := μ.nonempty
  let c := TopologicalSpace.denseSeq X
  have hex (i : ℕ) : ∃ r ∈ Ioo (ε / 2) ε,
      (μ : Measure X) (frontier (Metric.ball (c i) r)) = 0 := by
    simpa only [Metric.thickening_singleton] using
      exists_null_frontier_thickening (μ : Measure X) {c i} (by linarith : ε / 2 < ε)
  choose r hr hn using hex
  let U : ℕ → Set X := fun N => ⋃ i ∈ Finset.range N, Metric.ball (c i) (r i)
  have hU : Monotone U := by
    intro n m hnm x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le hnm), hxi⟩
  have hcover : (⋃ N, U N) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq X)
      x (ε / 2) (by positivity)
    exact mem_iUnion.mpr ⟨i + 1, mem_iUnion₂.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi.trans (hr i).1⟩⟩
  have hmass : Tendsto (fun N => (μ : Measure X) (U N)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hcover, measure_univ] using
      (tendsto_measure_iUnion_atTop (μ := (μ : Measure X)) hU)
  have hcompl : Tendsto (fun N => (μ : Measure X) (U N)ᶜ) atTop (𝓝 0) := by
    have heq (N) : (μ : Measure X) (U N)ᶜ = 1 - (μ : Measure X) (U N) := by
      simpa only [measure_univ] using
        (measure_compl (μ := (μ : Measure X)) (s := U N)
          (by dsimp [U]; measurability) (measure_ne_top _ _))
    simp_rw [heq]
    simpa using (ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hmass
      (Or.inl (by simp)))
  obtain ⟨N, hN⟩ := (hcompl.eventually (gt_mem_nhds hδ)).exists
  exact ⟨c, r, N, fun i => ⟨(by linarith [(hr i).1]), (hr i).2⟩, hn, hN⟩

/-- Every probability measure on a separable metric space admits a measurable
finite approximation with small displacement off a small exceptional set.
The covered set and every approximation fiber have null boundary. -/
theorem exists_simpleFunc_approximation
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (x₀ : X)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ (f : SimpleFunc X X) (U : Set X), IsOpen U ∧
      (μ : Measure X) (frontier U) = 0 ∧ (μ : Measure X) Uᶜ < δ ∧
      (∀ x ∈ U, dist x (f x) ≤ ε) ∧ (∀ x ∉ U, f x = x₀) ∧
      (∀ y, (μ : Measure X) (frontier (f ⁻¹' {y})) = 0) := by
  obtain ⟨c, r, N, hr, hn, hmass⟩ := exists_finite_null_frontier_balls μ ε hε δ hδ
  obtain ⟨f, hnear, hfar, hf⟩ := exists_simpleFunc_ball_quantizer (μ : Measure X) x₀
    (Finset.range N) c r ε (fun i _ => (hr i).2.le) (fun i _ => hn i)
  refine ⟨f, ⋃ i ∈ Finset.range N, Metric.ball (c i) (r i),
    isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball)), ?_,
    hmass, hnear, hfar, hf⟩
  exact null_frontier_biUnion_finset _ _ (fun i _ => hn i)

end MeasureTheory
