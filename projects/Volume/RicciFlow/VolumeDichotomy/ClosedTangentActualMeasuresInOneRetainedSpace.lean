/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RetainedTangentCompactBallCoverage
import RicciFlow.VolumeDichotomy.ClosedTangentGluingOnActualRetainedRows
import RicciFlow.VolumeDichotomy.ClosedTangentRetainedCostOnCalibratedRows

/-! # The native closed and tangent heat probabilities in a single metric space -/
noncomputable section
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

/-- The original closed probabilities and the tangent probability converge on
embeddings preserving every prescribed inner-to-middle point distance. -/
def ClosedTangentSourceLimit.HasGluedOriginalSliceMeasures
    (T : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (t : Iic (0 : ℝ))
    (O : RetainedSliceProbabilityRows (varyingFamily (fun n => F (T.seq n)) T.limit) T.comparison t)
    (B : ∀ k, RetainedSliceProbabilityRows (P k).poleRows (P k).comparison t)
    (j : ℕ → ℕ) : Prop :=
    let k n := T.seq (O.row n)
    let i n := (B (k n)).row (j (k n))
    let C n := (P (k n)).comparison
    let closed n := (C n).embedding (some (i n)) ⟨t, (B (k n)).live (some (j (k n)))⟩
    let stage n := (C n).embedding none ⟨t, (B (k n)).live none⟩
    let a n := T.comparison.embedding (some (O.row n)) ⟨t, O.live (some n)⟩
    let b := T.comparison.embedding none ⟨t, O.live none⟩
    let μ n := ((P (k n)).poleRows (some (i n))).conjugate.probability
      ⟨t, (C n).subset_domain (some (i n)) ((B (k n)).live (some (j (k n))))⟩
    let targetMass := T.limit.conjugate.probability
      ⟨t, T.comparison.subset_domain none (O.live none)⟩
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
        (target : T.comparison.Space t → Z)
        (row : ∀ n, ((P (k n)).poleRows (some (i n))).flow.Slice
          ⟨t, (C n).subset_domain (some (i n)) ((B (k n)).live (some (j (k n))))⟩ → Z),
      Isometry target ∧ (∀ n, Isometry (row n)) ∧
      (∀ n x y, dist (row n x) (target (a n y)) = dist (closed n x) (stage n y)) ∧
      (letI := borel Z
       Tendsto (fun n => wassersteinOnePrimal ((μ n).map (row n)) (targetMass.map (target ∘ b)))
         atTop (𝓝 0)) ∧
      ∀ (K : Set (T.limit.flow.Slice ⟨t, T.comparison.subset_domain none (O.live none)⟩)),
        IsCompact K → ∀ r > (0 : ℝ), ∃ β > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ K,
          ENNReal.ofReal β ≤ (μ n).toMeasure (row n ⁻¹' ball (target (b p)) r)

/-- Along any retained diagonal with vanishing inner cost, the original closed
probabilities converge in W₁ to the distinguished probability of this tangent.
The common embeddings preserve each original inner cross-distance to every
intermediate point in the outer slice. -/
theorem ClosedTangentSourceLimit.original_probabilities_converge_in_one_retained_space
    (T : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (t : Iic (0 : ℝ))
    (O : RetainedSliceProbabilityRows (varyingFamily (fun n => F (T.seq n)) T.limit) T.comparison t)
    (B : ∀ k, RetainedSliceProbabilityRows (P k).poleRows (P k).comparison t)
    (j : ℕ → ℕ) (vanish : Tendsto (fun m => (B (T.seq m)).cost (j (T.seq m))) atTop (𝓝 0)) :
    T.HasGluedOriginalSliceMeasures P t O B j := by
  unfold HasGluedOriginalSliceMeasures
  intro k i C closed stage a b μ targetMass
  obtain ⟨G, distances, comparison⟩ := T.exists_gluing_on_retained_closed_rows P O.row i t
    (O.live none) (fun n => O.live (some n)) (fun n => (B (k n)).live none)
    (fun n => (B (k n)).live (some (j (k n))))
  let : MetricSpace G.Space := G.metric
  let : CompleteSpace G.Space := G.complete
  let : SeparableSpace G.Space := G.separable
  let e n := CommonEmbedding.ofIsometries
    ((C n).isometry_embedding (some (i n)) ⟨t, (B (k n)).live (some (j (k n)))⟩)
    ((C n).isometry_embedding none ⟨t, (B (k n)).live none⟩)
  let row n := G.stage n ∘ (e n).left
  let ν n := (F (k n)).conjugate.probability
    ⟨t, (C n).subset_domain none ((B (k n)).live none)⟩
  refine ⟨G.Space, G.metric, G.complete, G.separable, G.target, row, G.target_isometry,
    fun n => (G.stage_isometry n).comp (e n).isometry_left, distances, ?_⟩
  let : MeasurableSpace G.Space := borel G.Space
  have upper := (vanish.comp O.strict.tendsto_atTop).add O.cost_tendsto
  rw [zero_add] at upper
  have cv : Tendsto (fun n => wassersteinOnePrimal ((μ n).map (row n))
      (targetMass.map (G.target ∘ b))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ => bot_le)
      (fun n => comparison n (μ n) (ν n) targetMass)
  let : BorelSpace G.Space := ⟨rfl⟩
  exact ⟨cv, uniform_source_mass_near_compact_of_prescribed_transport row
    (fun n => ((G.stage_isometry n).comp (e n).isometry_left).continuous.measurable)
    (G.target ∘ b) (G.target_isometry.comp (T.comparison.isometry_embedding none _))
    μ targetMass (T.limit.fullSupport _) cv⟩

end RicciFlow.VolumeDichotomy
