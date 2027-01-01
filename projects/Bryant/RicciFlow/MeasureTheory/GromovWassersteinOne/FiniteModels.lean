/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Quotient
import RicciFlow.MeasureTheory.GromovWassersteinOne.Distortion
import RicciFlow.MeasureTheory.Measure.FiniteLabeling
import RicciFlow.Topology.EMetricSpace.FiniteDiscretization
import RicciFlow.Analysis.Order.FloorApproximation

/-!
# Total boundedness of bounded finite rational metric-measure models
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.MetricMeasureSpace
/-- Finite metric probability spaces of uniformly bounded cardinality and
diameter, with a common integer denominator for atom masses, form a totally
bounded family in Gromov–Wasserstein distance. -/
theorem totallyBounded_finite_rational_family
    {ι : Type*} (s : ι → MetricProbabilitySpace.{u}) [∀ i, Fintype (s i).Space]
    (N : ℕ) (D : ℝ) (hcard : ∀ i, Fintype.card (s i).Space ≤ N)
    (hdiam : ∀ i (x y : (s i).Space), dist x y ≤ D)
    (hweight : ∀ i (x : (s i).Space), ∃ m : ℕ, m ≤ N ∧
      ((s i).probability : Measure (s i).Space).real {x} = (m : ℝ) / N) :
    TotallyBounded (range (fun i => ofProbabilityMeasure (s i).probability)) := by
  classical
  choose a ρ w hmap hw using fun i =>
    exists_fin_rational_labeling (s i).probability (hcard i) (hweight i)
  apply EMetric.totallyBounded_range_of_finite_discretization
  intro ε hε
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ
  let M : ℕ := ⌊D / δ⌋₊ + 1
  let C : ι → (Fin N → Fin (N + 1)) × (Fin N → Fin N → Fin M) :=
    fun i => ⟨w i, fun x y => ⟨⌊dist (a i x) (a i y) / δ⌋₊,
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
        (hdiam i (a i x) (a i y)) hδpos.le))⟩⟩
  refine ⟨_, inferInstance, C, ?_⟩
  intro i j hij
  have hwEq : w i = w j := congrArg Prod.fst hij
  have hρEq : ρ i = ρ j := by
    apply ext_real_singleton
    intro x
    rw [hw i x, hw j x, hwEq]
  have hd (x y : Fin N) :
      |dist (a i x) (a i y) - dist (a j x) (a j y)| ≤ 2 * δ := by
    have hfloor := congrArg Fin.val (congrFun (congrFun (congrArg Prod.snd hij) x) y)
    change ⌊dist (a i x) (a i y) / δ⌋₊ = ⌊dist (a j x) (a j y) / δ⌋₊ at hfloor
    exact (Real.abs_sub_lt_of_nat_floor_div_eq dist_nonneg dist_nonneg
      hδpos hfloor).le.trans (by linarith)
  have hgw := gromovWassersteinOne_le_of_common_finite_labels (ρ i)
    (a i) (a j) hδpos hd
  rw [hmap i, hρEq, hmap j] at hgw
  rw [edist_ofProbabilityMeasure]
  exact hgw.trans_lt hδε
end MeasureTheory.MetricMeasureSpace
