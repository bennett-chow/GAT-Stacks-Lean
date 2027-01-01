/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.Class
import RicciFlow.Bamler.Compactness.FiniteApproximationGW
import RicciFlow.MeasureTheory.GromovWassersteinOne.FiniteModels

/-!
# Total boundedness of Bamler's controlled metric-measure class
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u

namespace Bamler.Compactness
/-- Uniform variance and mass-distribution bounds make any family totally
bounded in Gromov–Wasserstein distance, through uniform finite approximations. -/
theorem totallyBounded_of_variance_mass_bounds
    {ι : Type*} (s : ι → MetricProbabilitySpace.{u})
    (r : ℝ) (hr : 0 < r) (V : NNReal) (b : ℝ → ℝ)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ)
    (hvar : ∀ i, metricVariance ((s i).probability : Measure (s i).Space)
      ((s i).probability : Measure (s i).Space) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2))
    (hmass : ∀ i δ, δ ∈ Ioc (0 : ℝ) 1 →
      ((s i).probability : Measure (s i).Space)
        {x | ((s i).probability : Measure (s i).Space) (closedBall x (δ * r)) <
          ENNReal.ofReal (b δ)} ≤ ENNReal.ofReal δ) :
    TotallyBounded (range
      (fun i => MetricMeasureSpace.ofProbabilityMeasure (s i).probability)) := by
  classical
  apply EMetric.totallyBounded_of_totallyBounded_approximations
  intro ε hε
  obtain ⟨N, _, happrox⟩ := exists_uniform_finite_measured_approximation
    r (ε / r) hr (div_pos hε hr) V b hb
  choose S hS hcard hdiam ν m hm hatom hgw hW using fun i =>
    happrox (s i).Space (s i).probability (hvar i) (hmass i)
  let : ∀ i, Fintype (MetricProbabilitySpace.ofProbabilityMeasure (ν i)).Space := fun i =>
    show Fintype (S i) from inferInstance
  have ht : TotallyBounded (range
      (fun i => MetricMeasureSpace.ofProbabilityMeasure (ν i))) := by
    apply MetricMeasureSpace.totallyBounded_finite_rational_family
      (fun i => MetricProbabilitySpace.ofProbabilityMeasure (ν i)) N (N * r)
    · intro i
      change Fintype.card (S i) ≤ N
      rw [Fintype.card_coe]
      exact hcard i
    · intro i x y
      exact hdiam i x.val x.property y.val y.property
    · intro i x
      refine ⟨m i x, ?_, hatom i x⟩
      have h := Finset.single_le_sum (s := Finset.univ) (f := m i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      rwa [hm i] at h
  refine ⟨_, ht, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨MetricMeasureSpace.ofProbabilityMeasure (ν i), mem_range_self i, ?_⟩
  rw [MetricMeasureSpace.edist_ofProbabilityMeasure]
  have h := (hgw i).trans (hW i)
  rwa [div_mul_cancel₀ ε hr.ne'] at h

/-- Bamler's controlled metric-measure class is totally bounded. Closedness
is a separate obligation needed for the compactness theorem. -/
theorem totallyBounded_metricMeasureClass
    (r : ℝ) (hr : 0 < r) (V : NNReal) (b : ℝ → ℝ)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ) :
    TotallyBounded (metricMeasureClass.{u} r V b) := by
  classical
  choose s _ hs hrep using fun p : metricMeasureClass.{u} r V b => p.property
  have ht := totallyBounded_of_variance_mass_bounds s r hr V b hb
    (fun p => (hs p).1) (fun p => (hs p).2)
  apply ht.subset
  intro p hp
  exact ⟨⟨p, hp⟩, hrep ⟨p, hp⟩⟩
end Bamler.Compactness
