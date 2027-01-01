/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Topology.MetricSpace.PartialStarAmalgamation
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
import RicciFlow.MeasureTheory.WassersteinOne.Isometry

/-! # Gluing the closed row and tangent comparisons at a retained time -/
noncomputable section
open Function Set Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure
open TopologicalSpace
open scoped ENNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- One ambient metric space for the outer comparison and all the inner ones.
At each scale the embeddings agree on the entire intermediate slice. -/
structure RetainedTangentSliceGluing {O : Type u} [MetricSpace O]
    {X Y : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, MetricSpace (Y n)]
    (inner : ∀ n, CommonEmbedding (X n) (Y n)) (outer : ∀ n, Y n → O) where
  Space : Type u
  metric : MetricSpace Space
  complete : CompleteSpace Space
  separable : SeparableSpace Space
  target : O → Space
  stage : ∀ n, (inner n).Space → Space
  target_isometry : Isometry target
  stage_isometry : ∀ n, Isometry (stage n)
  agree : ∀ n, stage n ∘ (inner n).right = target ∘ outer n

attribute [instance] RetainedTangentSliceGluing.metric RetainedTangentSliceGluing.complete
  RetainedTangentSliceGluing.separable

namespace RetainedTangentSliceGluing
variable {O : Type u} [MetricSpace O] {X Y : ℕ → Type u}
  [∀ n, MetricSpace (X n)] [∀ n, MetricSpace (Y n)]
  {inner : ∀ n, CommonEmbedding (X n) (Y n)} {outer : ∀ n, Y n → O}

/-- The space and its maps are chosen before any points, heat measures or compact tests. -/
theorem exists_for_prescribed_comparisons [SeparableSpace O]
    (inner : ∀ n, CommonEmbedding (X n) (Y n)) (outer : ∀ n, Y n → O)
    (iso : ∀ n, Isometry (outer n)) : Nonempty (RetainedTangentSliceGluing inner outer) := by
  classical
  have edge (n : ℕ) : ∃ A : CommonEmbedding (inner n).Space O,
      A.left ∘ (inner n).right = A.right ∘ outer n := by
    obtain ⟨V, m, c, s, i, j, hi, hj, eq⟩ :=
      Metric.exists_complete_separable_amalgam (inner n).isometry_right (iso n)
    let : MeasurableSpace V := borel V
    let : BorelSpace V := ⟨rfl⟩
    exact ⟨⟨V, m, c, s, inferInstance, inferInstance, i, j, hi, hj⟩, eq⟩
  choose A meet using edge
  obtain ⟨V, m, c, s, inside, base, isInside, isBase, shared⟩ :=
    Metric.exists_complete_separable_partial_star_amalgam (fun n => (A n).Space) O
      (fun _ => True) (fun n _ => (A n).right) (fun n _ => (A n).isometry_right)
  refine ⟨⟨V, m, c, s, base, fun n => inside n ∘ (A n).left, isBase,
    fun n => (isInside n).comp (A n).isometry_left, ?_⟩⟩
  intro n
  funext y
  exact (congrArg (inside n) (congrFun (meet n) y)).trans (congrFun (shared n trivial) (outer n y))

variable (G : RetainedTangentSliceGluing inner outer)

/-- A family of closed representatives approaching the intermediate representatives
converges to their prescribed outer limit in the same ambient space. -/
theorem representatives_tendsto (x : ∀ n, X n) (y : ∀ n, Y n) (p : O)
    (innerLimit : Tendsto (fun n => dist ((inner n).left (x n)) ((inner n).right (y n)))
      atTop (𝓝 0)) (outerLimit : Tendsto (fun n => outer n (y n)) atTop (𝓝 p)) :
    Tendsto (fun n => G.stage n ((inner n).left (x n))) atTop (𝓝 (G.target p)) := by
  apply (G.target_isometry.continuous.continuousAt.tendsto.comp outerLimit).congr_dist
  apply innerLimit.congr
  intro n
  change dist _ _ = dist (G.target (outer n (y n))) _
  rw [← show G.stage n ((inner n).right (y n)) = G.target (outer n (y n)) from
    congrFun (G.agree n) (y n), (G.stage_isometry n).dist_eq, dist_comm]

/-- The primal transport cost of any closed-row probability and any intermediate
probability is preserved, including for kernels at different poles. -/
theorem transport_cost [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    (n : ℕ) (μ : ProbabilityMeasure (X n)) (ν : ProbabilityMeasure (Y n)) :
    letI := borel G.Space
    wassersteinOnePrimal (μ.map (G.stage n ∘ (inner n).left)) (ν.map (G.target ∘ outer n)) =
      (inner n).cost μ ν := by
  let : MeasurableSpace G.Space := borel G.Space
  let : BorelSpace G.Space := ⟨rfl⟩
  rw [← G.agree n, ← ProbabilityMeasure.map_map μ (G.stage_isometry n).continuous.measurable
    (inner n).isometry_left.continuous.measurable,
    ← ProbabilityMeasure.map_map ν (G.stage_isometry n).continuous.measurable
      (inner n).isometry_right.continuous.measurable]
  exact wassersteinOnePrimal_map_eq _ _ (G.stage_isometry n)

end RetainedTangentSliceGluing
end RicciFlow.VolumeDichotomy
