/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Couplings of measures

A coupling is characterized by its two actual marginal equations. Probability
normalization follows from either probability marginal; it is not extra data.
-/

namespace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measure on a product is a coupling when its two marginals are the given measures. -/
structure IsCoupling (q : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop where
  /-- The first marginal is the first prescribed measure. -/
  fst_eq : q.fst = μ
  /-- The second marginal is the second prescribed measure. -/
  snd_eq : q.snd = ν

/-- A coupling with a probability first marginal is itself a probability measure. -/
theorem IsCoupling.isProbabilityMeasure {q : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hq : q.IsCoupling μ ν) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure q where
  measure_univ := by
    rw [← Measure.fst_univ, hq.fst_eq]
    exact measure_univ

/-- The independent product is a coupling of probability measures. -/
theorem isCoupling_prod (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).IsCoupling μ ν :=
  ⟨Measure.fst_prod, Measure.snd_prod⟩

end MeasureTheory.Measure
