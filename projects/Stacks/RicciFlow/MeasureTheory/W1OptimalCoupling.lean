/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.W1Coupling
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Semicontinuity.Basic

/-! # Existence of an optimal coupling for `W₁`

Source: Differential Geometry Stacks, *metric-measure-spaces/transport* (section `#triangle`).

Let `X` be a Polish space, here a complete second-countable metric space `(X, d)` with its
Borel σ-algebra (the distance may take the value `∞`), and let `μ`, `ν` be Borel probability
measures on `X`. A coupling of `μ` and `ν` is a measure `π` on `X × X` with marginals `μ` and
`ν`, and its cost is `∫⁻ d(x, y) dπ(x, y) ∈ [0, ∞]` (see `W1Coupling`). We prove that the
infimum defining `W₁(μ, ν)` is attained.

* `isCompact_couplings`: the couplings form a compact set of probability measures on `X × X`
  for the topology of weak convergence. They form a closed set, because the two marginal maps
  `π ↦ π ∘ fst⁻¹` and `π ↦ π ∘ snd⁻¹` are continuous; and a tight set, because a single Borel
  probability measure on a Polish space is tight and a set of measures on a product is tight
  when both sets of marginals are. Prokhorov's theorem gives compactness.
* `lowerSemicontinuous_transportCost`: the cost `π ↦ ∫⁻ d(x, y) dπ` is lower semicontinuous.
  It is the supremum over `n ∈ ℕ` of `π ↦ ∫⁻ min(d(x, y), n) dπ` (monotone convergence), and
  each truncated cost integrates a bounded continuous function, so it is continuous.
* `exists_optimal_coupling`: a lower semicontinuous function attains its minimum on a nonempty
  compact set, and the product `μ ⊗ ν` shows the set of couplings is nonempty. So some coupling
  `π` has `∫⁻ d dπ = W₁(μ, ν)`. This holds also when `W₁(μ, ν) = ∞`.
* `eq_of_W1_eq_zero`: if `W₁(μ, ν) = 0`, then `μ = ν`. An optimal coupling has cost `0`, so it
  is concentrated on the diagonal `{x = y}`, and its two marginals coincide.

Nothing is claimed about uniqueness of the optimal coupling.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RicciFlow.MeasureTheory.W1OptimalCoupling

open RicciFlow.MeasureTheory.W1Coupling

/-- The **truncated distance** `min(d(x, y), n)` on `X × X`, as a bounded continuous function
with values in `ℝ≥0`. It is continuous because `d` is continuous into `[0, ∞]`, and the
truncation keeps it finite and bounded by `n`. -/
noncomputable def truncDist {X : Type*} [PseudoEMetricSpace X] (n : ℕ) : X × X →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p : X × X => (min (edist p.1 p.2) (n : ℝ≥0∞)).toNNReal, by
      refine (ENNReal.continuousOn_toNNReal).comp_continuous
        ((continuous_fst.edist continuous_snd).min continuous_const) fun p => ?_
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)⟩
    n fun (p q : X × X) => by
      have hp : ((min (edist p.1 p.2) (n : ℝ≥0∞)).toNNReal : ℝ) ≤ n := by
        rw [ENNReal.coe_toNNReal_eq_toReal]
        exact ENNReal.toReal_le_of_le_ofReal n.cast_nonneg
          ((min_le_right _ _).trans_eq (ENNReal.ofReal_natCast n).symm)
      have hq : ((min (edist q.1 q.2) (n : ℝ≥0∞)).toNNReal : ℝ) ≤ n := by
        rw [ENNReal.coe_toNNReal_eq_toReal]
        exact ENNReal.toReal_le_of_le_ofReal n.cast_nonneg
          ((min_le_right _ _).trans_eq (ENNReal.ofReal_natCast n).symm)
      simp only [ContinuousMap.coe_mk, NNReal.dist_eq]
      rw [abs_sub_le_iff]
      constructor <;> linarith [NNReal.coe_nonneg (min (edist p.1 p.2) (n : ℝ≥0∞)).toNNReal,
        NNReal.coe_nonneg (min (edist q.1 q.2) (n : ℝ≥0∞)).toNNReal]

/-- The truncated distance, read back in `[0, ∞]`, is `min(d(x, y), n)`. -/
theorem coe_truncDist {X : Type*} [PseudoEMetricSpace X] (n : ℕ) (p : X × X) :
    ((truncDist n p : ℝ≥0) : ℝ≥0∞) = min (edist p.1 p.2) (n : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))

/-- **Lower semicontinuity of the transport cost.** For a second-countable pseudo-emetric space
`X` with its Borel σ-algebra, the cost `π ↦ ∫⁻ d(x, y) dπ(x, y) ∈ [0, ∞]` is lower
semicontinuous on probability measures on `X × X` with the topology of weak convergence.

By monotone convergence the cost is `⨆ n, ∫⁻ min(d, n) dπ`; each truncated integrand is a
bounded continuous function, so each truncated cost is continuous in `π`, and a supremum of
continuous functions is lower semicontinuous. Second countability makes the Borel σ-algebra of
`X × X` the product σ-algebra, so that `d` and its truncations are measurable for it. -/
theorem lowerSemicontinuous_transportCost {X : Type*} [PseudoEMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    LowerSemicontinuous fun π : ProbabilityMeasure (X × X) =>
      transportCost (π : Measure (X × X)) := by
  have key : ∀ π : ProbabilityMeasure (X × X), transportCost (π : Measure (X × X)) =
      ⨆ n : ℕ, ∫⁻ p, (truncDist n p : ℝ≥0∞) ∂(π : Measure (X × X)) := by
    intro π
    simp_rw [coe_truncDist]
    rw [← lintegral_iSup]
    · unfold transportCost
      refine lintegral_congr fun p => ?_
      rw [← inf_iSup_eq, ENNReal.iSup_natCast]
      exact (inf_top_eq _).symm
    · exact fun n => ((continuous_fst.edist continuous_snd).min continuous_const).measurable
    · intro m n hmn p
      exact min_le_min_left _ (by exact_mod_cast hmn)
  simp_rw [key]
  exact lowerSemicontinuous_iSup fun n =>
    (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
      (truncDist n)).lowerSemicontinuous

/-- **Compactness of the set of couplings.** For a complete second-countable emetric space `X`
with its Borel σ-algebra and Borel probability measures `μ`, `ν`, the couplings of `μ` and `ν`
form a compact subset of the probability measures on `X × X` (topology of weak convergence).

Closedness: the marginal maps `π ↦ π.map fst` and `π ↦ π.map snd` are continuous, and points
are closed because the topology is Hausdorff. Tightness: every first marginal is `μ` and every
second marginal is `ν`, and a single probability measure on a complete second-countable space is
tight (this uses completeness); tightness of both marginals gives tightness on the product.
Prokhorov's theorem (Hausdorffness of `X × X` uses that `d` is an emetric, not a pseudo-emetric)
then gives compactness of the closure, which is the set itself. -/
theorem isCompact_couplings {X : Type*} [EMetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCompact {π : ProbabilityMeasure (X × X) | IsCoupling μ ν (π : Measure (X × X))} := by
  set S := {π : ProbabilityMeasure (X × X) | IsCoupling μ ν (π : Measure (X × X))} with hS
  let μ' : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let ν' : ProbabilityMeasure X := ⟨ν, inferInstance⟩
  have hSeq : S = (fun π : ProbabilityMeasure (X × X) => π.map Prod.fst) ⁻¹' {μ'} ∩
      (fun π : ProbabilityMeasure (X × X) => π.map Prod.snd) ⁻¹' {ν'} := by
    ext π
    simp only [hS, IsCoupling, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, ← ProbabilityMeasure.toMeasure_injective.eq_iff,
      ProbabilityMeasure.toMeasure_map]
    rfl
  have hclosed : IsClosed S := by
    rw [hSeq]
    exact (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)).inter
      (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_snd))
  have htight : IsTightMeasureSet
      {((π : ProbabilityMeasure (X × X)) : Measure (X × X)) | π ∈ S} := by
    refine IsTightMeasureSet.prodMk ?_ ?_
    · refine (isTightMeasureSet_singleton (μ := μ)).subset ?_
      rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
      exact hπ.1
    · refine (isTightMeasureSet_singleton (μ := ν)).subset ?_
      rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
      exact hπ.2
  simpa [hclosed.closure_eq] using isCompact_closure_of_isTightMeasureSet htight

/-- A coupling of probability measures is a probability measure: its total mass is the total
mass `μ(X) = 1` of its first marginal. -/
theorem isProbabilityMeasure_of_isCoupling {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] {π : Measure (X × X)} (hπ : IsCoupling μ ν π) :
    IsProbabilityMeasure π := by
  constructor
  have := Measure.map_apply (μ := π) measurable_fst MeasurableSet.univ
  rw [hπ.1, Set.preimage_univ, measure_univ] at this
  exact this.symm

/-- **Existence of an optimal coupling.** For a complete second-countable emetric space `X`
with its Borel σ-algebra and Borel probability measures `μ`, `ν`, there is a coupling `π` of
`μ` and `ν` whose cost attains the infimum: `∫⁻ d(x, y) dπ = W₁(μ, ν)`. The value may be `∞`.

The couplings form a nonempty compact set (`isCompact_couplings`; the product `μ ⊗ ν` is one),
the cost is lower semicontinuous on it (`lowerSemicontinuous_transportCost`), so the cost has a
minimizer there. Every coupling in the sense of measures is a probability measure
(`isProbabilityMeasure_of_isCoupling`), so the minimizer beats every competitor in `W₁`. -/
theorem exists_optimal_coupling {X : Type*} [EMetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × X), IsCoupling μ ν π ∧ transportCost π = W1 μ ν := by
  have hne : {π : ProbabilityMeasure (X × X) | IsCoupling μ ν (π : Measure (X × X))}.Nonempty :=
    ⟨⟨μ.prod ν, inferInstance⟩, isCoupling_prod μ ν⟩
  obtain ⟨π, hπ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne (isCompact_couplings μ ν)
    (lowerSemicontinuous_transportCost.lowerSemicontinuousOn _)
  refine ⟨π, hπ, le_antisymm (le_iInf₂ fun ρ hρ => ?_) (W1_le_transportCost hπ)⟩
  have := isProbabilityMeasure_of_isCoupling hρ
  exact isMinOn_iff.1 hmin ⟨ρ, this⟩ hρ

/-- **`W₁` separates probability measures.** If `W₁(μ, ν) = 0`, then `μ = ν`.

Take an optimal coupling `π` (`exists_optimal_coupling`); its cost `∫⁻ d(x, y) dπ` is `0`, so
`d(x, y) = 0` for `π`-almost every `(x, y)`. Because `d` is an emetric (this is where
`d(x, y) = 0 ⇒ x = y` is used), `x = y` for `π`-almost every `(x, y)`, so the two projections
agree `π`-almost everywhere and the two marginals `μ` and `ν` are equal. -/
theorem eq_of_W1_eq_zero {X : Type*} [EMetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : W1 μ ν = 0) : μ = ν := by
  obtain ⟨π, hπ, hc⟩ := exists_optimal_coupling μ ν
  rw [h] at hc
  have hae : (fun p : X × X => edist p.1 p.2) =ᵐ[π] 0 :=
    (lintegral_eq_zero_iff' (continuous_fst.edist continuous_snd).measurable.aemeasurable).1 hc
  have hfs : (Prod.fst : X × X → X) =ᵐ[π] Prod.snd := by
    filter_upwards [hae] with p hp
    exact edist_eq_zero.1 hp
  rw [← hπ.1, ← hπ.2]
  exact Measure.map_congr hfs

end RicciFlow.MeasureTheory.W1OptimalCoupling
