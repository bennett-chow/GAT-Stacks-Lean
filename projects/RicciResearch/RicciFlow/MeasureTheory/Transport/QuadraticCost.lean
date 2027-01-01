/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Transport.Coupling
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Quadratic transport cost defined by all probability couplings. Extended
nonnegative integrals retain infinite costs. Boundedness gives finiteness. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The squared transport distance is the infimum of actual squared-distance
integrals over all couplings of the two probabilities. -/
def quadraticTransportCost (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨅ π : Coupling μ ν, ∫⁻ p, edist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X))

/-- The nonnegative square root of the primal quadratic transport cost. -/
def wassersteinTwo (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  quadraticTransportCost μ ν ^ (1 / (2 : ℝ))

/-- Every coupling supplies an upper bound for the optimal squared cost. -/
theorem quadraticTransportCost_le {μ ν : ProbabilityMeasure X} (π : Coupling μ ν) :
    quadraticTransportCost μ ν ≤
      ∫⁻ p, edist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X)) :=
  iInf_le _ π

/-- Squaring recovers exactly the coupling infimum, including infinite costs. -/
theorem wassersteinTwo_sq (μ ν : ProbabilityMeasure X) :
    wassersteinTwo μ ν ^ 2 = quadraticTransportCost μ ν := by
  rw [wassersteinTwo, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

private theorem cost_swap {μ ν : ProbabilityMeasure X} (π : Coupling μ ν) :
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π.symm.joint : Measure (X × X))) =
      ∫⁻ p, edist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X)) := by
  change (∫⁻ p, edist p.1 p.2 ^ 2 ∂Measure.map Prod.swap _) = _
  have hc : Measurable (fun p : X × X => edist p.1 p.2 ^ 2) :=
    (continuous_fst.edist continuous_snd).measurable.pow_const 2
  rw [lintegral_map hc measurable_swap]
  apply lintegral_congr
  intro p
  exact congrArg (fun r : ℝ≥0∞ => r ^ 2) (edist_comm p.2 p.1)

/-- Transposing couplings proves symmetry of the squared cost. -/
theorem quadraticTransportCost_comm (μ ν : ProbabilityMeasure X) :
    quadraticTransportCost μ ν = quadraticTransportCost ν μ := by
  have h (α β : ProbabilityMeasure X) :
      quadraticTransportCost α β ≤ quadraticTransportCost β α := by
    apply le_iInf
    intro π
    exact (quadraticTransportCost_le π.symm).trans_eq (cost_swap π)
  exact le_antisymm (h μ ν) (h ν μ)

/-- The square root is symmetric as well. -/
theorem wassersteinTwo_comm (μ ν : ProbabilityMeasure X) :
    wassersteinTwo μ ν = wassersteinTwo ν μ := by
  rw [wassersteinTwo, wassersteinTwo, quadraticTransportCost_comm]

/-- The graph coupling bounds transport cost by the actual displacement of
any measurable deterministic map. -/
theorem quadraticTransportCost_map_le (μ : ProbabilityMeasure X)
    (T : X → X) (hT : Measurable T) :
    quadraticTransportCost μ (μ.map T) ≤ ∫⁻ x, edist x (T x) ^ 2 ∂(μ : Measure X) := by
  apply (quadraticTransportCost_le (Coupling.ofMap μ T hT)).trans_eq
  change (∫⁻ p, edist p.1 p.2 ^ 2 ∂Measure.map (fun x => (x, T x)) _) = _
  have hp : Measurable (fun x => (x, T x)) := measurable_id.prodMk hT
  have hc : Measurable (fun p : X × X => edist p.1 p.2 ^ 2) :=
    (continuous_fst.edist continuous_snd).measurable.pow_const 2
  exact lintegral_map hc hp

/-- Identity transport has zero cost. -/
theorem quadraticTransportCost_self (μ : ProbabilityMeasure X) :
    quadraticTransportCost μ μ = 0 := by
  have h := quadraticTransportCost_map_le μ id measurable_id
  have hm : μ.map id = μ := by
    apply Subtype.ext
    exact Measure.map_id
  rw [hm] at h
  simp only [id_eq, edist_self, zero_pow (by decide : 2 ≠ 0), lintegral_zero] at h
  exact le_antisymm h bot_le

/-- A probability is at zero quadratic transport distance from itself. -/
theorem wassersteinTwo_self (μ : ProbabilityMeasure X) : wassersteinTwo μ μ = 0 := by
  rw [wassersteinTwo, quadraticTransportCost_self]
  exact ENNReal.zero_rpow_of_pos (by norm_num)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- On a bounded space the diameter bounds the squared coupling cost. -/
theorem quadraticTransportCost_le_diam [BoundedSpace X] (μ ν : ProbabilityMeasure X) :
    quadraticTransportCost μ ν ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set X)) ^ 2 := by
  apply (quadraticTransportCost_le (Coupling.independent μ ν)).trans
  calc
    _ ≤ ∫⁻ _ : X × X, ENNReal.ofReal (Metric.diam (Set.univ : Set X)) ^ 2
        ∂((Coupling.independent μ ν).joint : Measure (X × X)) := by
      apply lintegral_mono
      intro p
      apply pow_le_pow_left₀ bot_le _
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
          (Set.mem_univ _) (Set.mem_univ _))
    _ = _ := by simp

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- The coupling infimum is finite on every bounded metric space. -/
theorem quadraticTransportCost_ne_top [BoundedSpace X] (μ ν : ProbabilityMeasure X) :
    quadraticTransportCost μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (quadraticTransportCost_le_diam μ ν)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- The quadratic transport distance is finite on bounded metric spaces. -/
theorem wassersteinTwo_ne_top [BoundedSpace X] (μ ν : ProbabilityMeasure X) :
    wassersteinTwo μ ν ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (quadraticTransportCost_ne_top μ ν)

end MeasureTheory.ProbabilityMeasure
