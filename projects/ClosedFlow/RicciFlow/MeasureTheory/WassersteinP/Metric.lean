/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingMap
import RicciFlow.MeasureTheory.Measure.CouplingGluing
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import RicciFlow.MeasureTheory.WassersteinP.Primal

/-!
# Metric properties of the primal `p`-Wasserstein distance

The diagonal coupling gives reflexivity and the swap coupling gives symmetry.
Every coupling with a point mass has the same cost, which gives the Dirac
moment formula without any moment assumption. Gluing two couplings on a
standard Borel space and Minkowski's inequality in `L^p` of the glued measure
give the extended triangle inequality for every real `1 ≤ p`. Separation
follows from domination of the first-moment distance. Together these are the
extended-metric part of journal Proposition 2.3; infinite distances are kept.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X]

/-- A probability measure has zero `p`-transport distance to itself for every
positive exponent, via its diagonal coupling. -/
@[simp] theorem wassersteinPrimal_self {p : ℝ} (hp : 0 < p) (μ : ProbabilityMeasure X) :
    wassersteinPrimal p μ μ = 0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(μ : Measure X).map (fun x => (x, x))) ^ (1 / p) :=
      wassersteinPrimal_le_cost hp.le μ μ (Measure.isCoupling_diagonal _)
    _ = 0 := by
      rw [lintegral_map (measurable_edist.pow_const p) (by fun_prop)]
      simp [ENNReal.zero_rpow_of_pos, hp]

/-- The primal `p`-transport distance is symmetric, for every real exponent. -/
theorem wassersteinPrimal_comm (p : ℝ) (μ ν : ProbabilityMeasure X) :
    wassersteinPrimal p μ ν = wassersteinPrimal p ν μ := by
  suffices h : ∀ a b : ProbabilityMeasure X,
      (⨅ (q : Measure (X × X)) (_ : q.IsCoupling (a : Measure X) (b : Measure X)),
        ∫⁻ z, edist z.1 z.2 ^ p ∂q) ≤
      ⨅ (q : Measure (X × X)) (_ : q.IsCoupling (b : Measure X) (a : Measure X)),
        ∫⁻ z, edist z.1 z.2 ^ p ∂q by
    rw [wassersteinPrimal, wassersteinPrimal, le_antisymm (h μ ν) (h ν μ)]
  intro a b
  refine le_iInf fun q => le_iInf fun hq => ?_
  calc
    _ ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂q.map Prod.swap :=
      iInf_le_of_le _ (iInf_le _ (Measure.IsCoupling.swap hq))
    _ = ∫⁻ z, edist z.1 z.2 ^ p ∂q := by
      rw [lintegral_map (measurable_edist.pow_const p) measurable_swap]
      simp only [Prod.swap, edist_comm]

/-- Every coupling of a point mass with a probability measure has the same
`p`-th power cost, namely the `p`-th moment about the point. -/
theorem lintegral_edist_rpow_of_isCoupling_dirac (p : ℝ) (x : X) (μ : ProbabilityMeasure X)
    {q : Measure (X × X)} (hq : q.IsCoupling (Measure.dirac x) (μ : Measure X)) :
    ∫⁻ z, edist z.1 z.2 ^ p ∂q = ∫⁻ y, edist x y ^ p ∂(μ : Measure X) := by
  have hs : MeasurableSet {y : X | edist y x ≠ 0} :=
    (measurable_id.edist measurable_const) (measurableSet_singleton 0).compl
  have hae : ∀ᵐ z ∂q, edist z.1 x = 0 := by
    rw [ae_iff]
    change q (Prod.fst ⁻¹' {y : X | edist y x ≠ 0}) = 0
    rw [← Measure.fst_apply hs, hq.fst_eq, Measure.dirac_apply' _ hs]
    simp
  calc
    _ = ∫⁻ z, edist x z.2 ^ p ∂q :=
      lintegral_congr_ae (hae.mono fun z hz => by rw [edist_congr_right hz])
    _ = ∫⁻ y, edist x y ^ p ∂q.snd :=
      (lintegral_map ((measurable_const.edist measurable_id).pow_const p)
        measurable_snd).symm
    _ = _ := by rw [hq.snd_eq]

/-- The `p`-transport distance from a point mass is the `p`-th root of the
`p`-th moment about that point, for every real exponent and without any moment
assumption. -/
theorem wassersteinPrimal_dirac_left (p : ℝ) (x : X) (μ : ProbabilityMeasure X) :
    wassersteinPrimal p (Measure.dirac x).toProbabilityMeasure μ =
      (∫⁻ y, edist x y ^ p ∂(μ : Measure X)) ^ (1 / p) := by
  rw [wassersteinPrimal]
  congr 1
  apply le_antisymm
  · exact iInf_le_of_le _ (iInf_le_of_le (Measure.isCoupling_prod _ _)
      (lintegral_edist_rpow_of_isCoupling_dirac p x μ (Measure.isCoupling_prod _ _)).le)
  · exact le_iInf fun q => le_iInf fun hq =>
      (lintegral_edist_rpow_of_isCoupling_dirac p x μ hq).ge

/-- The `p`-transport distance to a point mass is the `p`-th root of the
`p`-th moment about that point. -/
theorem wassersteinPrimal_dirac_right (p : ℝ) (μ : ProbabilityMeasure X) (x : X) :
    wassersteinPrimal p μ (Measure.dirac x).toProbabilityMeasure =
      (∫⁻ y, edist x y ^ p ∂(μ : Measure X)) ^ (1 / p) := by
  rw [wassersteinPrimal_comm, wassersteinPrimal_dirac_left]

/-- The `p`-transport distance between two point masses is the distance between
the points, for every nonzero real exponent. -/
@[simp] theorem wassersteinPrimal_dirac_dirac {p : ℝ} (hp : p ≠ 0) (x y : X) :
    wassersteinPrimal p (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure = edist x y := by
  rw [wassersteinPrimal_dirac_left, Measure.toProbabilityMeasure,
    ProbabilityMeasure.coe_mk,
    lintegral_dirac' _ (by fun_prop : Measurable fun z : X => edist x z ^ p), one_div,
    ENNReal.rpow_rpow_inv hp]

/-- Changing the base point of a point mass changes the `p`-transport distance by
at most the distance between the base points, for every real `1 ≤ p`. Hence
finiteness of the `p`-th moment does not depend on the base point. -/
theorem wassersteinPrimal_dirac_right_le {p : ℝ} (hp : 1 ≤ p) (μ : ProbabilityMeasure X)
    (x y : X) :
    wassersteinPrimal p μ (Measure.dirac y).toProbabilityMeasure ≤
      wassersteinPrimal p μ (Measure.dirac x).toProbabilityMeasure + edist x y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [wassersteinPrimal_dirac_right, wassersteinPrimal_dirac_right]
  calc
    _ ≤ (∫⁻ z, (edist x z + edist y x) ^ p ∂(μ : Measure X)) ^ (1 / p) := by
      gcongr with z
      rw [add_comm]
      exact edist_triangle _ _ _
    _ ≤ (∫⁻ z, edist x z ^ p ∂(μ : Measure X)) ^ (1 / p) +
        (∫⁻ _, edist y x ^ p ∂(μ : Measure X)) ^ (1 / p) :=
      ENNReal.lintegral_Lp_add_le (by fun_prop) aemeasurable_const hp
    _ = _ := by
      rw [lintegral_const, measure_univ, mul_one, one_div, ENNReal.rpow_rpow_inv hp0.ne',
        edist_comm]

/-- Finiteness of the `p`-transport distance to a point mass does not depend on
the point, for every real `1 ≤ p`. -/
theorem wassersteinPrimal_dirac_ne_top_iff {p : ℝ} (hp : 1 ≤ p) (μ : ProbabilityMeasure X)
    (x y : X) :
    wassersteinPrimal p μ (Measure.dirac x).toProbabilityMeasure ≠ ∞ ↔
      wassersteinPrimal p μ (Measure.dirac y).toProbabilityMeasure ≠ ∞ := by
  constructor
  · intro h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h, edist_ne_top x y⟩)
      (wassersteinPrimal_dirac_right_le hp μ x y)
  · intro h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h, edist_ne_top y x⟩)
      (wassersteinPrimal_dirac_right_le hp μ y x)

/-- **Triangle inequality.** For every real `1 ≤ p`, the primal `p`-transport
distance satisfies the extended triangle inequality. Couplings are glued on a
standard Borel space and Minkowski's inequality is applied to the glued
measure; neither optimal couplings nor finite moments are used. -/
theorem wassersteinPrimal_triangle [StandardBorelSpace X] {p : ℝ} (hp : 1 ≤ p)
    (μ ν ξ : ProbabilityMeasure X) :
    wassersteinPrimal p μ ξ ≤ wassersteinPrimal p μ ν + wassersteinPrimal p ν ξ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  simp only [wassersteinPrimal_eq_iInf hp0, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun q23 => le_iInf fun h23 => le_iInf fun q12 => le_iInf fun h12 => ?_
  obtain ⟨Q, _hQ, hfst, hlast, houter⟩ :=
    Measure.exists_joint_of_isCoupling (μ : Measure X) (ν : Measure X) (ξ : Measure X) h12 h23
  have hm12 : Measurable fun z : (X × X) × X => edist z.1.1 z.1.2 := by fun_prop
  have hm23 : Measurable fun z : (X × X) × X => edist z.1.2 z.2 := by fun_prop
  calc
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂Q.map (fun z => (z.1.1, z.2))) ^ (1 / p) :=
      iInf_le_of_le _ (iInf_le _ houter)
    _ = (∫⁻ z, edist z.1.1 z.2 ^ p ∂Q) ^ (1 / p) := by
      rw [lintegral_map (measurable_edist.pow_const p) (by fun_prop)]
    _ ≤ (∫⁻ z, (edist z.1.1 z.1.2 + edist z.1.2 z.2) ^ p ∂Q) ^ (1 / p) := by
      gcongr with z
      exact edist_triangle _ _ _
    _ ≤ (∫⁻ z, edist z.1.1 z.1.2 ^ p ∂Q) ^ (1 / p) +
        (∫⁻ z, edist z.1.2 z.2 ^ p ∂Q) ^ (1 / p) :=
      ENNReal.lintegral_Lp_add_le hm12.aemeasurable hm23.aemeasurable hp
    _ = (∫⁻ z, edist z.1 z.2 ^ p ∂q12) ^ (1 / p) +
        (∫⁻ z, edist z.1 z.2 ^ p ∂q23) ^ (1 / p) := by
      congr 2
      · rw [← lintegral_map (measurable_edist.pow_const p) measurable_fst, ← Measure.fst, hfst]
      · rw [← lintegral_map (measurable_edist.pow_const p)
          (by fun_prop : Measurable (fun z : (X × X) × X => (z.1.2, z.2))), hlast]

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

/-- For every real `1 ≤ p`, the primal `p`-transport distance separates Borel
probability measures on a separable metric space. -/
@[simp] theorem wassersteinPrimal_eq_zero_iff
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 1 ≤ p) (μ ν : ProbabilityMeasure X) :
    wassersteinPrimal p μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    apply (wassersteinOnePrimal_eq_zero_iff μ ν).mp
    exact le_antisymm
      ((wassersteinOnePrimal_le_wassersteinPrimal hp μ ν).trans_eq h) bot_le
  · rintro rfl
    exact wassersteinPrimal_self (zero_lt_one.trans_le hp) μ

end MeasureTheory.ProbabilityMeasure
