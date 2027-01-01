/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling

/-!
# Couplings of finite measures with equal mass

The normalized product construction includes zero mass. Addition permits
combining a prescribed common part with a coupling of residual mass.
-/

open scoped ENNReal

namespace MeasureTheory.Measure

/-- The product of equal finite-mass measures, divided by that mass,
is a coupling. The zero-mass case is included. -/
theorem isCoupling_inv_smul_prod
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    ((μ Set.univ)⁻¹ • μ.prod ν).IsCoupling μ ν := by
  by_cases hm : μ Set.univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp hm
    have hν : ν = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans hm)
    subst μ ν
    constructor <;> simp [Measure.fst, Measure.snd]
  · constructor
    · rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_fst_prod, smul_smul, ← hmass,
        ENNReal.inv_mul_cancel hm (measure_ne_top μ Set.univ), one_smul]
    · rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_snd_prod, smul_smul,
        ENNReal.inv_mul_cancel hm (measure_ne_top μ Set.univ), one_smul]

/-- Adding couplings adds their two prescribed marginals. -/
theorem IsCoupling.add
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {q q' : Measure (X × Y)} {μ μ' : Measure X} {ν ν' : Measure Y}
    (h : q.IsCoupling μ ν) (h' : q'.IsCoupling μ' ν') :
    (q + q').IsCoupling (μ + μ') (ν + ν') := by
  constructor
  · rw [Measure.fst_add, h.fst_eq, h'.fst_eq]
  · rw [Measure.snd_add, h.snd_eq, h'.snd_eq]

end MeasureTheory.Measure
