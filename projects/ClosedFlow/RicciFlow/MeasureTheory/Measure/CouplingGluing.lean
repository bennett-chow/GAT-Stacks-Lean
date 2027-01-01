/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import RicciFlow.MeasureTheory.Measure.CompProdMap
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Gluing couplings

Bamler compactness Lemma 2.2: construct a probability measure with two
prescribed adjacent pair marginals and hence the prescribed outer marginals.
Only the last measurable space needs to be standard Borel in this proof.
-/

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- Glue two probability couplings along their common marginal. The returned
joint measure has both prescribed pair marginals, and its outer marginal is a
coupling. Disintegration constructs the measure; it is not assumed as input. -/
theorem exists_joint_of_isCoupling
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z]
    (μ : Measure X) (ν : Measure Y) (ξ : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {q12 : Measure (X × Y)} {q23 : Measure (Y × Z)}
    (h12 : q12.IsCoupling μ ν) (h23 : q23.IsCoupling ν ξ) :
    ∃ q : Measure ((X × Y) × Z), IsProbabilityMeasure q ∧
      q.fst = q12 ∧
      q.map (fun p => (p.1.2, p.2)) = q23 ∧
      (q.map (fun p => (p.1.1, p.2))).IsCoupling μ ξ := by
  let : IsProbabilityMeasure q12 := h12.isProbabilityMeasure
  let : IsProbabilityMeasure q23 := h23.isProbabilityMeasure
  let : Nonempty Z := nonempty_of_isProbabilityMeasure ξ
  let Q := q12.compProd (q23.condKernel.prodMkLeft X)
  have hfst : Q.fst = q12 := Measure.fst_compProd _ _
  have hlast : Q.map (fun p => (p.1.2, p.2)) = q23 := by
    rw [map_compProd_prodMkLeft, h12.snd_eq, ← h23.fst_eq]
    exact Measure.disintegrate q23 q23.condKernel
  refine ⟨Q, inferInstance, hfst, hlast, ?_⟩
  change (Q.map (fun p => (p.1.1, p.2))).IsCoupling μ ξ
  constructor
  · calc
      (Q.map (fun p => (p.1.1, p.2))).fst = Q.fst.fst := by
        simp only [Measure.fst]
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = μ := by rw [hfst, h12.fst_eq]
  · calc
      (Q.map (fun p => (p.1.1, p.2))).snd =
          (Q.map (fun p => (p.1.2, p.2))).snd := by
        simp only [Measure.snd]
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = ξ := by rw [hlast, h23.snd_eq]

end MeasureTheory.Measure
