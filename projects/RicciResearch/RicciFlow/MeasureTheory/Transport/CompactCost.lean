/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Transport.QuadraticCost

/-! Finite real integral formulas for the coupling cost on compact spaces. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X]

/-- On a compact space, the extended squared-distance integral is exactly
the nonnegative real squared-distance integral, with no undefined integral. -/
theorem lintegral_edist_sq_eq_ofReal_integral (π : ProbabilityMeasure (X × X)) :
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (X × X))) =
      ENNReal.ofReal (∫ p, dist p.1 p.2 ^ 2 ∂(π : Measure (X × X))) := by
  have hc : Continuous (fun p : X × X => dist p.1 p.2 ^ 2) :=
    (continuous_fst.dist continuous_snd).pow 2
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (π : Measure (X × X))) (HasCompactSupport.of_compactSpace _)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun p : X × X => sq_nonneg (dist p.1 p.2)))]
  apply lintegral_congr
  intro p
  rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]

/-- Every individual coupling has finite squared cost on a compact space. -/
theorem lintegral_edist_sq_ne_top (π : ProbabilityMeasure (X × X)) :
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (X × X))) ≠ ⊤ := by
  rw [lintegral_edist_sq_eq_ofReal_integral]
  exact ENNReal.ofReal_ne_top

/-- The real value of the optimal cost is exactly the infimum of real
quadratic coupling costs. -/
theorem quadraticTransportCost_toReal_eq_iInf (μ ν : ProbabilityMeasure X) :
    (quadraticTransportCost μ ν).toReal =
      ⨅ π : Coupling μ ν, ∫ p, dist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X)) := by
  rw [quadraticTransportCost, ENNReal.toReal_iInf
    (fun π : Coupling μ ν => lintegral_edist_sq_ne_top π.joint)]
  congr 1
  funext π
  rw [lintegral_edist_sq_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg (fun p : X × X => sq_nonneg (dist p.1 p.2)))]

omit [BorelSpace X] [CompactSpace X] in
/-- Squaring the real-valued distance recovers the real-valued optimal cost. -/
theorem wassersteinTwo_toReal_sq (μ ν : ProbabilityMeasure X) :
    (wassersteinTwo μ ν).toReal ^ 2 = (quadraticTransportCost μ ν).toReal := by
  rw [← ENNReal.toReal_pow, wassersteinTwo_sq]

omit [BorelSpace X] [CompactSpace X] in
/-- The real-valued distance is the square root of the real-valued cost. -/
theorem wassersteinTwo_toReal_eq_sqrt (μ ν : ProbabilityMeasure X) :
    (wassersteinTwo μ ν).toReal = Real.sqrt (quadraticTransportCost μ ν).toReal := by
  rw [wassersteinTwo, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

/-- Every actual coupling bounds the finite real optimal cost. -/
theorem quadraticTransportCost_toReal_le {μ ν : ProbabilityMeasure X} (π : Coupling μ ν) :
    (quadraticTransportCost μ ν).toReal ≤
      ∫ p, dist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X)) := by
  have h := ENNReal.toReal_mono (lintegral_edist_sq_ne_top π.joint)
    (quadraticTransportCost_le π)
  rwa [lintegral_edist_sq_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg (fun p : X × X => sq_nonneg (dist p.1 p.2)))] at h

/-- The squared real distance to a pushforward is bounded by the map's
integrated squared displacement. -/
theorem wassersteinTwo_map_toReal_sq_le (μ : ProbabilityMeasure X)
    (T : X → X) (hT : Measurable T) :
    (wassersteinTwo μ (μ.map T)).toReal ^ 2 ≤ ∫ x, dist x (T x) ^ 2 ∂(μ : Measure X) := by
  rw [wassersteinTwo_toReal_sq]
  apply (quadraticTransportCost_toReal_le (Coupling.ofMap μ T hT)).trans_eq
  change (∫ p, dist p.1 p.2 ^ 2 ∂Measure.map (fun x => (x, T x)) _) = _
  have hp : Measurable (fun x => (x, T x)) := measurable_id.prodMk hT
  have hc : StronglyMeasurable (fun p : X × X => dist p.1 p.2 ^ 2) :=
    ((continuous_fst.dist continuous_snd).pow 2).stronglyMeasurable
  exact integral_map_of_stronglyMeasurable hp hc

end MeasureTheory.ProbabilityMeasure
