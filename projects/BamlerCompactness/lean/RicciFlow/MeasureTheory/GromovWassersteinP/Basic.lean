/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientUniverse
import RicciFlow.MeasureTheory.GromovWassersteinOne.CostTriangle
import RicciFlow.MeasureTheory.GromovWassersteinP.Isometry
import RicciFlow.MeasureTheory.WassersteinP.Metric

/-!
# Gromov–Wasserstein `p`-distance through common ambient embeddings

Journal Definition 2.10 and the pseudometric part of journal Proposition 2.11.
For a real exponent `p`, the Gromov–`W_p`–Wasserstein distance is the infimum of
the primal `p`-transport distances of the two pushforwards over all actual
common isometric embeddings into complete separable metric spaces of the source
universe. Extended values are allowed and no finite-moment hypothesis is
imposed.

The common embeddings, their gluing and their universe reduction are the
cost-free constructions of the case `p = 1`; only the transport cost is
replaced. Every isometric ambient, in any universe and without completeness or
separability, bounds the infimum, so restricting the ambient spaces does not
change the definition. For `p = 1` the definition is `gromovWassersteinOne`,
and for `1 ≤ p` it dominates `gromovWassersteinOne`.

The extended pseudometric laws hold for every real `1 ≤ p`; reflexivity holds
for every positive exponent.
-/

open MeasureTheory ProbabilityMeasure TopologicalSpace
open scoped ENNReal

universe u v

namespace Metric.CommonEmbedding

variable {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- The primal `p`-transport cost of the two pushforward probabilities in the
common ambient space. -/
noncomputable def costP (p : ℝ) [MeasurableSpace X] [MeasurableSpace Y]
    (e : CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : ℝ≥0∞ :=
  wassersteinPrimal p (μ.map e.left) (ν.map e.right)

/-- For the exponent one, the `p`-transport cost is the first-moment cost. -/
@[simp] theorem costP_one [MeasurableSpace X] [MeasurableSpace Y]
    (e : CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    e.costP 1 μ ν = e.cost μ ν :=
  wassersteinPrimal_one _ _

/-- The first-moment cost is at most the `p`-transport cost for every real
`1 ≤ p`. -/
theorem cost_le_costP [MeasurableSpace X] [MeasurableSpace Y] {p : ℝ} (hp : 1 ≤ p)
    (e : CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    e.cost μ ν ≤ e.costP p μ ν :=
  wassersteinOnePrimal_le_wassersteinPrimal hp _ _

/-- Interchanging the embeddings does not change their `p`-transport cost. -/
theorem costP_swap [MeasurableSpace X] [MeasurableSpace Y] (p : ℝ)
    (e : CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    e.swap.costP p ν μ = e.costP p μ ν :=
  wassersteinPrimal_comm p (ν.map e.right) (μ.map e.left)

/-- The identity common embedding gives the original primal `p`-transport
distance. -/
theorem costP_refl [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : ℝ) (μ ν : ProbabilityMeasure X) :
    (refl X).costP p μ ν = wassersteinPrimal p μ ν := by
  change wassersteinPrimal p (μ.map id) (ν.map id) = _
  rw [ProbabilityMeasure.map_id, ProbabilityMeasure.map_id]

/-- One amalgam, chosen before all probabilities, bounds every `p`-transport
cost by the sum of the two original costs, for every real `1 ≤ p`. -/
theorem exists_forall_costP_triangle
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z] {p : ℝ} (hp : 1 ≤ p)
    (e : CommonEmbedding X Y) (f : CommonEmbedding Y Z) :
    ∃ g : CommonEmbedding X Z,
      ∀ (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z),
        g.costP p μ ξ ≤ e.costP p μ ν + f.costP p ν ξ := by
  obtain ⟨g, i, j, hi, hj, hl, hr, hcomm⟩ := exists_amalgam e f
  refine ⟨g, fun μ ν ξ => ?_⟩
  have hi' := hi.continuous.measurable
  have hj' := hj.continuous.measurable
  have hl' : μ.map g.left = (μ.map e.left).map i := by
    rw [ProbabilityMeasure.map_map μ hi' e.isometry_left.continuous.measurable, hl]
  have hr' : ξ.map g.right = (ξ.map f.right).map j := by
    rw [ProbabilityMeasure.map_map ξ hj' f.isometry_right.continuous.measurable, hr]
  have hm : (ν.map e.right).map i = (ν.map f.left).map j := by
    rw [ProbabilityMeasure.map_map ν hi' e.isometry_right.continuous.measurable,
      ProbabilityMeasure.map_map ν hj' f.isometry_left.continuous.measurable, hcomm]
  change wassersteinPrimal p (μ.map g.left) (ξ.map g.right) ≤ _
  rw [hl', hr']
  calc
    _ ≤ wassersteinPrimal p ((μ.map e.left).map i) ((ν.map e.right).map i) +
        wassersteinPrimal p ((ν.map e.right).map i) ((ξ.map f.right).map j) :=
      wassersteinPrimal_triangle hp _ _ _
    _ = e.costP p μ ν + f.costP p ν ξ := by
      rw [wassersteinPrimal_map_eq_of_complete_source p (μ.map e.left) (ν.map e.right) hi, hm,
        wassersteinPrimal_map_eq_of_complete_source p (ν.map f.left) (ξ.map f.right) hj]
      rfl

/-- Gluing common embeddings gives an actual third common embedding whose
`p`-transport cost is at most the sum of the two original costs. -/
theorem exists_costP_triangle
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z] {p : ℝ} (hp : 1 ≤ p)
    (e : CommonEmbedding X Y) (f : CommonEmbedding Y Z)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z) :
    ∃ g : CommonEmbedding X Z, g.costP p μ ξ ≤ e.costP p μ ν + f.costP p ν ξ := by
  obtain ⟨g, hg⟩ := exists_forall_costP_triangle hp e f
  exact ⟨g, hg μ ν ξ⟩

end Metric.CommonEmbedding

namespace Metric.CommonEmbedding

/-- An ambient in any universe, neither complete nor separable, gives exactly
the same `p`-transport cost in a common complete separable ambient in the
shared source universe. -/
theorem exists_costP_eq_of_isometries_any_universe
    {X Y : Type u} {Z : Type v} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    ∃ e : CommonEmbedding X Y, e.costP p μ ν = wassersteinPrimal p (μ.map i) (ν.map j) := by
  obtain ⟨e, k, hk, hki, hkj⟩ := exists_isometric_model_of_isometries hi hj
  refine ⟨e, ?_⟩
  have h := wassersteinPrimal_map_eq_of_complete_source p (μ.map e.left) (ν.map e.right) hk
  rw [ProbabilityMeasure.map_map μ hk.continuous.measurable e.isometry_left.continuous.measurable,
    ProbabilityMeasure.map_map ν hk.continuous.measurable e.isometry_right.continuous.measurable,
    hki, hkj] at h
  exact h.symm

end Metric.CommonEmbedding

namespace MeasureTheory.ProbabilityMeasure

variable {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **Journal Definition 2.10.** The Gromov–`W_p`–Wasserstein distance: the
infimum of primal `p`-transport costs over complete separable common ambient
embeddings in the source universe. Infinite values are allowed. -/
noncomputable def gromovWasserstein (p : ℝ) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) : ℝ≥0∞ :=
  ⨅ e : Metric.CommonEmbedding X Y, e.costP p μ ν

/-- Each common embedding supplies an upper bound for the
Gromov–`W_p`–Wasserstein distance. -/
theorem gromovWasserstein_le_costP (p : ℝ) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (e : Metric.CommonEmbedding X Y) :
    gromovWasserstein p μ ν ≤ e.costP p μ ν :=
  iInf_le _ e

/-- A strict upper bound for the infimum is realized by a common embedding. -/
theorem gromovWasserstein_lt_iff (p : ℝ) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) {r : ℝ≥0∞} :
    gromovWasserstein p μ ν < r ↔ ∃ e : Metric.CommonEmbedding X Y, e.costP p μ ν < r := by
  simp only [gromovWasserstein, iInf_lt_iff]

/-- For the exponent one, the Gromov–`W_p`–Wasserstein distance is the
Gromov–Wasserstein distance `gromovWassersteinOne`. -/
@[simp] theorem gromovWasserstein_one (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    gromovWasserstein 1 μ ν = gromovWassersteinOne μ ν := by
  simp only [gromovWasserstein, gromovWassersteinOne, Metric.CommonEmbedding.costP_one]

/-- The Gromov–`W_1`–Wasserstein distance is at most the
Gromov–`W_p`–Wasserstein distance for every real `1 ≤ p`. -/
theorem gromovWassersteinOne_le_gromovWasserstein {p : ℝ} (hp : 1 ≤ p)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    gromovWassersteinOne μ ν ≤ gromovWasserstein p μ ν :=
  le_iInf fun e => (gromovWassersteinOne_le_cost μ ν e).trans (e.cost_le_costP hp μ ν)

/-- The Gromov–`W_p`–Wasserstein distance is symmetric, for every real exponent. -/
theorem gromovWasserstein_comm (p : ℝ) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) :
    gromovWasserstein p μ ν = gromovWasserstein p ν μ := by
  apply le_antisymm
  · exact le_iInf fun e =>
      (gromovWasserstein_le_costP p μ ν e.swap).trans_eq (e.costP_swap p ν μ)
  · exact le_iInf fun e =>
      (gromovWasserstein_le_costP p ν μ e.swap).trans_eq (e.costP_swap p μ ν)

/-- **Journal Proposition 2.11, triangle inequality.** For every real `1 ≤ p`,
the extended triangle inequality follows by gluing actual common embeddings. -/
theorem gromovWasserstein_triangle [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    {p : ℝ} (hp : 1 ≤ p)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z) :
    gromovWasserstein p μ ξ ≤ gromovWasserstein p μ ν + gromovWasserstein p ν ξ := by
  simp only [gromovWasserstein, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun e => le_iInf fun f => ?_
  obtain ⟨g, hg⟩ := Metric.CommonEmbedding.exists_costP_triangle hp f e μ ν ξ
  exact (iInf_le (fun g : Metric.CommonEmbedding X Z => g.costP p μ ξ) g).trans hg

/-- The original space is an admissible common ambient space. -/
theorem gromovWasserstein_le_wassersteinPrimal
    [CompleteSpace X] [SeparableSpace X] [BorelSpace X] (p : ℝ)
    (μ ν : ProbabilityMeasure X) :
    gromovWasserstein p μ ν ≤ wassersteinPrimal p μ ν :=
  (gromovWasserstein_le_costP p μ ν (Metric.CommonEmbedding.refl X)).trans_eq
    (Metric.CommonEmbedding.costP_refl p μ ν)

/-- **Journal Proposition 2.11, reflexivity.** Every metric probability has zero
Gromov–`W_p`–Wasserstein distance from itself, for every positive exponent. -/
@[simp] theorem gromovWasserstein_self
    [CompleteSpace X] [SeparableSpace X] [BorelSpace X] {p : ℝ} (hp : 0 < p)
    (μ : ProbabilityMeasure X) :
    gromovWasserstein p μ μ = 0 := by
  apply le_antisymm _ bot_le
  exact (gromovWasserstein_le_wassersteinPrimal p μ μ).trans_eq (wassersteinPrimal_self hp μ)

/-- An isometric inclusion into the first source space bounds the
Gromov–`W_p`–Wasserstein distance by the `p`-transport distance in that
source. -/
theorem gromovWasserstein_le_wassersteinPrimal_map
    [CompleteSpace X] [SeparableSpace X] [BorelSpace X] (p : ℝ)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {f : Y → X} (hf : Isometry f) :
    gromovWasserstein p μ ν ≤ wassersteinPrimal p μ (ν.map f) := by
  let e : Metric.CommonEmbedding X Y :=
    ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      id, f, isometry_id, hf⟩
  have h := gromovWasserstein_le_costP p μ ν e
  change gromovWasserstein p μ ν ≤ wassersteinPrimal p (μ.map id) (ν.map f) at h
  simpa only [ProbabilityMeasure.map_id] using h

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

/-- Every actual common isometric ambient bounds the Gromov–`W_p`–Wasserstein
distance, regardless of the ambient carrier universe, completeness or
separability. -/
theorem gromovWasserstein_le_of_isometries_any_universe
    {X Y : Type u} {Z : Type v} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    gromovWasserstein p μ ν ≤ wassersteinPrimal p (μ.map i) (ν.map j) := by
  obtain ⟨e, he⟩ :=
    Metric.CommonEmbedding.exists_costP_eq_of_isometries_any_universe p μ ν hi hj
  exact (gromovWasserstein_le_costP p μ ν e).trans_eq he

/-- Any isometric embeddings into any Borel metric ambient space of the source
universe bound the Gromov–`W_p`–Wasserstein infimum; the ambient need not be
complete or separable. -/
theorem gromovWasserstein_le_of_isometries
    {X Y Z : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] (p : ℝ)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    gromovWasserstein p μ ν ≤ wassersteinPrimal p (μ.map i) (ν.map j) :=
  gromovWasserstein_le_of_isometries_any_universe p μ ν hi hj

end MeasureTheory.ProbabilityMeasure
