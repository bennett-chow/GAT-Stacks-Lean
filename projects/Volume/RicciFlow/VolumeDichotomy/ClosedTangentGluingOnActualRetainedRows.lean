/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RetainedTangentSliceTransport
import RicciFlow.VolumeDichotomy.ClosedTangentSourceCompactness
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows

/-! # Comparing the actual closed rows to their prescribed outer tangent on a retained slice -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- At a common retained time glue the actual embeddings of the selected inner
closed rows to the prescribed outer comparison. Every point distance across the
inner comparison is preserved. Any closed-row probability and any probability on
the target are compared using their two physical costs through the intermediate slice. -/
theorem ClosedTangentSourceLimit.exists_gluing_on_retained_closed_rows
    (T : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (κ i : ℕ → ℕ) (t : Iic (0 : ℝ)) (ht : (t : ℝ) ∈ T.comparison.times none)
    (outerLive : ∀ n, (t : ℝ) ∈ T.comparison.times (some (κ n)))
    (stageLive : ∀ n, (t : ℝ) ∈ (P (T.seq (κ n))).comparison.times none)
    (rowLive : ∀ n, (t : ℝ) ∈ (P (T.seq (κ n))).comparison.times (some (i n))) :
    let C n := (P (T.seq (κ n))).comparison
    let closed n := (C n).embedding (some (i n)) ⟨t, rowLive n⟩
    let stage n := (C n).embedding none ⟨t, stageLive n⟩
    let a n := T.comparison.embedding (some (κ n)) ⟨t, outerLive n⟩
    let b := T.comparison.embedding none ⟨t, ht⟩
    let edge n := CommonEmbedding.ofIsometries
      ((C n).isometry_embedding (some (i n)) ⟨t, rowLive n⟩)
      ((C n).isometry_embedding none ⟨t, stageLive n⟩)
    ∃ G : RetainedTangentSliceGluing edge a,
      (∀ n x y, dist (G.stage n ((edge n).left x)) (G.target (a n y)) =
        dist (closed n x) (stage n y)) ∧
      ∀ n (μ : ProbabilityMeasure _) (ν : ProbabilityMeasure _) (targetMass : ProbabilityMeasure _),
        letI := borel G.Space
        wassersteinOnePrimal (μ.map (G.stage n ∘ (edge n).left)) (targetMass.map (G.target ∘ b)) ≤
          wassersteinOnePrimal (μ.map (closed n)) (ν.map (stage n)) +
            wassersteinOnePrimal (ν.map (a n)) (targetMass.map b) := by
  intro C closed stage a b edge
  let : SeparableSpace (T.comparison.Space t) := T.separable t
  let : CompleteSpace (T.comparison.Space t) := T.complete t
  have ha n : Isometry (a n) := T.comparison.isometry_embedding (some (κ n)) ⟨t, outerLive n⟩
  have hb : Isometry b := T.comparison.isometry_embedding none ⟨t, ht⟩
  have gluing :=
    RetainedTangentSliceGluing.exists_for_prescribed_comparisons (O := T.comparison.Space t)
      edge a ha
  obtain ⟨G⟩ := gluing
  refine ⟨G, ?_, ?_⟩
  · intro n x y
    rw [← show G.stage n ((edge n).right y) = G.target (a n y) from congrFun (G.agree n) y,
      (G.stage_isometry n).dist_eq]
    rfl
  · intro n μ ν targetMass
    let : MeasurableSpace G.Space := borel G.Space
    let : BorelSpace G.Space := ⟨rfl⟩
    have bound := G.source_to_target_cost_le ha n μ ν (targetMass.map b)
    rw [ProbabilityMeasure.map_map targetMass G.target_isometry.continuous.measurable
      hb.continuous.measurable]
      at bound
    exact bound.trans_eq (congrArg
      (fun x => x + wassersteinOnePrimal (ν.map (a n)) (targetMass.map b))
      (retained_slice_ambient_cost ((C n).isometry_embedding (some (i n)) ⟨t, rowLive n⟩)
        ((C n).isometry_embedding none ⟨t, stageLive n⟩) μ ν))

end RicciFlow.VolumeDichotomy
