/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentPoleEntropyExistence
import RicciFlow.VolumeDichotomy.ClosedTangentNegativeShrinkerAtlas

/-! # An actual interior tangent with shrinking regular charts on its original closed rows -/
noncomputable section
open Set Filter DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L₀ : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)

/-- The same selected tangent realizes both the original metric, pole and
clock identities and the shrinking equation on its native smooth chart
atlases over all negative windows. -/
theorem exists_original_tangent_with_shrinking_window_atlases
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) (hterminal : Q.HasSingletonSlice h)
    {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s)
      (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth (s i)) h hh).carrier),
    let R := P.subsequence s hs.tendsto_atTop
    let B := closedInteriorBasedPole Q full hb z
    let times : ∀ o, (B : ℝ) ∈ (R.poleRows o).times := fun o => match o with
      | none => B.property
      | some i => by
          change (B : ℝ) ∈ (closedPoleSlab (P.depth (s i)) h hh).carrier
          simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hmem i
    ∃ xs : ∀ o, (R.poleRows o).flow.Slice ⟨B, times o⟩, xs none = z ∧
      R.comparison.PointConvergesWithinIn (fun o => ⟨B, times o⟩) xs ∅
        (Iic h ∩ Iio (B : ℝ)) ∧
      ∃ budget : ℝ, 0 < budget ∧ ∀ (ε : ℕ → ℝ), (∀ k, ε k ∈ Ioo (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison
          (E := E) (N := N) Q full hb z (-budget)) (κ index : ℕ → ℕ),
        StrictMono κ ∧ Tendsto (ε ∘ κ) atTop (𝓝 0) ∧ StrictMono index ∧
          StrictMono (s ∘ index) ∧
          (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
            (ε (κ n)) 1) ∧
          X.presentation.HasNegativeWindowShrinkerAtlas ∧
          ∀ n, MapsTo (fun t : ℝ => b + t / (X.scale n : ℝ) ^ 2)
              (closedPoleSlab (X.presentation.depth n) 0 (le_refl 0)).carrier
              (closedPoleSlab (P.depth (s (index n))) h hh).carrier ∧
            X.presentation.metric n = rescaledMetricFamily (P.metric (s (index n)))
              ((X.scale n : ℝ) ^ 2)
              (@sq_scale_pos (X.scale n) (X.toClosedInteriorPresentedTangent.scale_nonzero n)) b ∧
            X.presentation.pole n = (xs (some (index n))).val := by
  obtain ⟨s,hs,hmem,xs,hz,hpt,budget,hbudget,chooseTangent⟩ :=
    P.exists_presented_tangent_with_original_rows_of_unit_entropy hH full hterminal hb z
  refine ⟨s,hs,hmem,xs,hz,hpt,budget,hbudget,?_⟩
  intro ε hz hlim
  obtain ⟨X,κ,index,hκ,hε,mono,orig,self,clock⟩ := chooseTangent ε hz hlim
  refine ⟨X,κ,index,hκ,hε,mono,orig,self,?_,clock⟩
  exact X.presentation.negativeWindowShrinkerAtlas_of_selfsimilar_rows X.all_times
    (X.bounds _ Subset.rfl).concentrated hε (.of_forall self)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
