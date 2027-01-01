/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Strata
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.Thickening
import HarmonicMaps.MeasureTheory.EuclideanSetSize
import HarmonicMaps.QuantitativeStratification.FullRankStrata

/-!
# The ambient-rank size conclusion for the actual strata

Source-only application of the generic Euclidean subset size theorem.
-/

section

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace DeGiorgi

/-- The ambient-rank size clauses for the literal actual B2-source/B1-query
strata. The same dimension-only constant works before every map, tolerance,
finite cutoff and arbitrary-index test family. No energy input is needed. -/
theorem exists_uniform_fullRank_quantitative_stratum_size_ball_two (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)) (ε : ℝ),
      ((Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) d ε) ≤ ENNReal.ofReal C) ∧
      (∃ f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
        (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) d ε \ ⋃ j, range (f j)) = 0) ∧
      (∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (r : I → ℝ),
        (∀ i, 0 < r i ∧ r i < 1) →
        (∀ i, x i ∈ quantitativeStratumAtScale hu (ball o 1) d ε (r i)) →
        Pairwise (fun i j => Disjoint (ball (x i) (C * r i)) (ball (x j) (C * r j))) →
          ∑' i, ENNReal.ofReal (r i) ^ d ≤ ENNReal.ofReal C) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        volume (thickening r (quantitativeStratum hu (ball o 1) d ε)) ≤
          volume (thickening r (quantitativeStratumAtScale hu (ball o 1) d ε r)) ∧
        volume (thickening r (quantitativeStratumAtScale hu (ball o 1) d ε r)) ≤
          ENNReal.ofReal C * ENNReal.ofReal r ^ (d - d) := by
  obtain ⟨C, hC, hsize⟩ :=
    MeasureTheory.exists_uniform_full_dimension_size_of_subset_unitBall d
  refine ⟨C, hC, ?_⟩
  intro n o u hu ε
  obtain ⟨hmass, hcover, hpack, hvol⟩ := hsize o (ball o 1) Subset.rfl
  have hfull := quantitativeStratum_eq_of_dimension_le hu (ball o 1) (le_refl d) ε
  have hfinite (r : ℝ) :=
    quantitativeStratumAtScale_eq_of_dimension_le hu (ball o 1) (le_refl d) ε r
  refine ⟨hfull.symm ▸ hmass, hfull.symm ▸ hcover, ?_, ?_⟩
  · intro I x r hr hx hdisj
    exact hpack x r hr (fun i => (hfinite (r i)) ▸ hx i) hdisj
  · intro r hr hr1
    rw [hfull, hfinite r]
    exact ⟨le_rfl, hvol r hr hr1⟩

end DeGiorgi
end

end
