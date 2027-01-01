/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RetainedTangentSliceGluing
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # Transport through the prescribed intermediate slice -/
noncomputable section
open Function Set Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure
open TopologicalSpace
open scoped ENNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Restrict the possibly nonseparable comparison ambient to the two embedded
complete slices. The same restriction preserves costs for all probability pairs. -/
theorem retained_slice_ambient_cost {X Y Z : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (CommonEmbedding.ofIsometries hi hj).cost μ ν = wassersteinOnePrimal (μ.map i) (ν.map j) := by
  let e := CommonEmbedding.ofIsometries hi hj
  let embedBack : e.Space → Z := fun z => z.val
  have iso : Isometry embedBack := fun _ _ => rfl
  have eq := wassersteinOnePrimal_map_eq_of_complete_source (μ.map e.left) (ν.map e.right) iso
  rw [ProbabilityMeasure.map_map μ iso.continuous.measurable e.isometry_left.continuous.measurable,
    ProbabilityMeasure.map_map ν iso.continuous.measurable e.isometry_right.continuous.measurable]
    at eq
  exact eq.symm

namespace RetainedTangentSliceGluing
variable {O : Type u} [MetricSpace O] [CompleteSpace O] [SeparableSpace O]
  [MeasurableSpace O] [BorelSpace O] {X Y : ℕ → Type u}
  [∀ n, MetricSpace (X n)] [∀ n, MetricSpace (Y n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
  [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
  {inner : ∀ n, CommonEmbedding (X n) (Y n)} {outer : ∀ n, Y n → O}
  (G : RetainedTangentSliceGluing inner outer)

/-- The cost from a source probability to any target probability is bounded
by the two original costs in their respective prescribed comparisons. -/
theorem source_to_target_cost_le (iso : ∀ n, Isometry (outer n)) (n : ℕ)
    (μ : ProbabilityMeasure (X n)) (ν : ProbabilityMeasure (Y n)) (ω : ProbabilityMeasure O) :
    letI := borel G.Space
    wassersteinOnePrimal (μ.map (G.stage n ∘ (inner n).left)) (ω.map G.target) ≤
      (inner n).cost μ ν + wassersteinOnePrimal (ν.map (outer n)) ω := by
  let : MeasurableSpace G.Space := borel G.Space
  let : BorelSpace G.Space := ⟨rfl⟩
  have bound := wassersteinOnePrimal_triangle (μ.map (G.stage n ∘ (inner n).left))
    (ν.map (G.target ∘ outer n)) (ω.map G.target)
  rw [G.transport_cost n μ ν,
    ← ProbabilityMeasure.map_map ν G.target_isometry.continuous.measurable
      (iso n).continuous.measurable,
    wassersteinOnePrimal_map_eq _ _ G.target_isometry] at bound
  exact bound

/-- If the two original comparisons have vanishing cost, the closed-row measures
converge to the specified target measure in one fixed space. -/
theorem source_measures_tendsto (iso : ∀ n, Isometry (outer n))
    (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ∀ n, ProbabilityMeasure (Y n))
    (ω : ProbabilityMeasure O)
    (inside : Tendsto (fun n => (inner n).cost (μ n) (ν n)) atTop (𝓝 0))
    (outside : Tendsto (fun n => wassersteinOnePrimal ((ν n).map (outer n)) ω) atTop (𝓝 0)) :
    letI := borel G.Space
    Tendsto (fun n => wassersteinOnePrimal ((μ n).map (G.stage n ∘ (inner n).left))
      (ω.map G.target)) atTop (𝓝 0) := by
  let : MeasurableSpace G.Space := borel G.Space
  have upper := inside.add outside
  rw [zero_add] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ => bot_le)
    (fun n => G.source_to_target_cost_le iso n (μ n) (ν n) ω)

end RetainedTangentSliceGluing
end RicciFlow.VolumeDichotomy
