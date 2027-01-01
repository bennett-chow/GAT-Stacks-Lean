/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketNormalization
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarClosedComparison

/-! # The entropy subsequence of the same original presented tangent

Selecting the source Nash constant reindexes the outer scales and both actual
comparisons together with the closed presentation. The tangent pair is literally
unchanged. Original-row provenance is consequently transported at the same index,
without pairing a selected source metric with an unselected outer scale.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h b L : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}

namespace ClosedInteriorPresentedTangentWithClosedComparison

/-- Extract all source data together, retaining the identical tangent pair,
its distinguished probability flow, and the complete/separable witnesses of
each comparison's own unchanged ambient slices. -/
def subsequence
    (X : ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z L)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z L := by
  let scales (n : ℕ) := X.scale (σ n)
  let : ∀ n, NeZero (scales n) := fun n =>
    X.toClosedInteriorPresentedTangent.scale_nonzero (σ n)
  let C := varyingReindex X.comparison σ
  have conv : ConvergesWithinOnCompacts
      (varyingFamily (fun n => closedTangentSourcePair
        (closedLimitInteriorPast Q full hb) z (scales n)) X.tangent) C ∅ :=
    X.converges.varyingSubsequence hσ.tendsto_atTop
  let base : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z L := {
    scale := scales
    scale_strict := X.scale_strict.comp hσ
    scale_tendsto := X.scale_tendsto.comp hσ.tendsto_atTop
    tangent := X.tangent
    all_times := X.all_times
    future_continuous := X.future_continuous
    bounds := X.bounds
    pole := X.pole
    isTangent := isTangentFlowAlong_of_closedTangentSource_convergence
      (closedLimitInteriorPast Q full hb) z X.tangent X.pole scales C conv
    presentation := X.presentation.subsequence σ hσ.tendsto_atTop
    comparison := C
    complete := X.complete
    separable := X.separable
    converges := conv }
  exact {
    toClosedInteriorPresentedTangent := base
    closedComparison_complete := X.closedComparison_complete
    closedComparison_separable := X.closedComparison_separable }

/-- The entropy selection does not select a new limiting metric-flow pair. -/
@[simp] theorem subsequence_tangent
    (X : ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z L)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : (X.subsequence σ hσ).tangent = X.tangent := rfl

/-- The original zooms follow the same selection as the presenting closed rows. -/
@[simp] theorem subsequence_scale
    (X : ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z L)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (n : ℕ) :
    (X.subsequence σ hσ).scale n = X.scale (σ n) := rfl

/-- Every literal closed-row field is retained at precisely the selected index. -/
theorem subsequence_rows
    (X : ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z L)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (n : ℕ) :
    (X.subsequence σ hσ).presentation.depth n = X.presentation.depth (σ n) ∧
      (X.subsequence σ hσ).presentation.metric n = X.presentation.metric (σ n) ∧
      (X.subsequence σ hσ).presentation.pole n = X.presentation.pole (σ n) := ⟨rfl, rfl, rfl⟩

/-- The actual chosen tangent admits one entropy-normalized source extraction.
Its outer scales, source rows and comparisons all use the same strict index;
the unit almost-selfsimilar tests remain attached to those actual rows. The
all-chart scalar identity then applies with this supplied anchor limit. -/
theorem exists_entropy_normalized_subsequence
    (X : ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z L)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop,
      X.presentation.rowAlmostSelfsimilar i 0 (X.presentation.pole i) (ε i) 1) :
    ∃ W ∈ Icc L (0 : ℝ), ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ,
      let Y := X.subsequence σ hσ
      Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
        Tendsto (ε ∘ σ) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, Y.presentation.rowAlmostSelfsimilar i 0
          (Y.presentation.pole i) (ε (σ i)) 1 := by
  obtain ⟨W, hW, σ, hσ, hlim, hε', hgood'⟩ :=
    X.presentation.exists_unitNashAnchor_limit_with_selfsimilar_rows hε hgood
  exact ⟨W, hW, σ, hσ, hlim, hε', hgood'⟩

end ClosedInteriorPresentedTangentWithClosedComparison
end RicciFlow.VolumeDichotomy
