/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingMap
import RicciFlow.MeasureTheory.Measure.CouplingGluing
import RicciFlow.MeasureTheory.WassersteinOne.Primal

/-!
# Metric properties of primal Wasserstein distance

The diagonal and swap couplings give reflexivity and symmetry. The Dirac formula
holds without a first-moment assumption. Gluing gives the triangle inequality
on a standard Borel space, retaining infinite distances.
-/

open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- A measure has zero transport cost to itself via its diagonal coupling. -/
@[simp] theorem wassersteinOnePrimal_self
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) :
    wassersteinOnePrimal μ μ = 0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂(μ : Measure X).map (fun x => (x,x)) :=
      wassersteinOnePrimal_le_cost μ μ (Measure.isCoupling_diagonal _)
    _ = 0 := by rw [lintegral_map measurable_edist (by fun_prop)]; simp

/-- The primal transport distance is symmetric, on any pseudometric space with any measurable
structure: the swap of a coupling is a coupling, and `Prod.swap` is a measurable equivalence
(`MeasurableEquiv.prodComm`), so neither `OpensMeasurableSpace` nor `SecondCountableTopology` is
needed. -/
theorem wassersteinOnePrimal_comm
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    wassersteinOnePrimal μ ν = wassersteinOnePrimal ν μ := by
  suffices h : ∀ a b : ProbabilityMeasure X,
      wassersteinOnePrimal a b ≤ wassersteinOnePrimal b a from
    le_antisymm (h μ ν) (h ν μ)
  intro a b
  refine le_iInf fun q => le_iInf fun hq => ?_
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂q.map Prod.swap :=
      wassersteinOnePrimal_le_cost a b (Measure.IsCoupling.swap hq)
    _ = ∫⁻ p, edist p.1 p.2 ∂q := by
      rw [show q.map Prod.swap = q.map (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X) from rfl,
        lintegral_map_equiv]
      exact lintegral_congr fun p => edist_comm _ _

/-- The transport distance from a point mass is its first moment. -/
theorem wassersteinOnePrimal_dirac
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (x : X) (μ : ProbabilityMeasure X) :
    wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure μ =
      ∫⁻ y, edist x y ∂(μ : Measure X) := by
  apply le_antisymm
  · calc
      _ ≤ ∫⁻ p, edist p.1 p.2 ∂(Measure.dirac x).prod (μ : Measure X) :=
        wassersteinOnePrimal_le_cost _ _ (Measure.isCoupling_prod _ _)
      _ = _ := by
        rw [lintegral_prod _ (by fun_prop), lintegral_dirac']
        exact measurable_edist.lintegral_prod_right
  · rw [← wassersteinOne_dirac]
    exact wassersteinOne_le_wassersteinOnePrimal _ _

/-- The primal triangle inequality follows from gluing couplings, without
optimal-coupling existence or primal-dual equality. -/
theorem wassersteinOnePrimal_triangle
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    (μ ν ξ : ProbabilityMeasure X) :
    wassersteinOnePrimal μ ξ ≤ wassersteinOnePrimal μ ν + wassersteinOnePrimal ν ξ := by
  simp only [wassersteinOnePrimal, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun q23 => le_iInf fun h23 => le_iInf fun q12 => le_iInf fun h12 => ?_
  obtain ⟨Q, _hQ, hfst, hlast, houter⟩ :=
    Measure.exists_joint_of_isCoupling (μ : Measure X) (ν : Measure X) (ξ : Measure X) h12 h23
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂Q.map (fun p => (p.1.1, p.2)) :=
      wassersteinOnePrimal_le_cost μ ξ houter
    _ = ∫⁻ p, edist p.1.1 p.2 ∂Q := lintegral_map measurable_edist (by fun_prop)
    _ ≤ ∫⁻ p, edist p.1.1 p.1.2 + edist p.1.2 p.2 ∂Q :=
      lintegral_mono fun p => edist_triangle _ _ _
    _ = (∫⁻ p, edist p.1.1 p.1.2 ∂Q) + ∫⁻ p, edist p.1.2 p.2 ∂Q :=
      lintegral_add_left (by fun_prop) _
    _ = (∫⁻ p, edist p.1 p.2 ∂q12) + ∫⁻ p, edist p.1 p.2 ∂q23 := by
      congr 1
      · rw [← lintegral_map measurable_edist measurable_fst, ← Measure.fst, hfst]
      · rw [← lintegral_map measurable_edist
          (by fun_prop : Measurable (fun p : (X × X) × X => (p.1.2, p.2))), hlast]

end MeasureTheory.ProbabilityMeasure
