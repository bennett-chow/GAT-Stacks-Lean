/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSourceCompactness
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRecognition
import RicciFlow.VolumeDichotomy.ClosedInteriorCMZPresentation

/-! # A native tangent and its closed presentation at the original interior pole

The scale selection is made by closed Ricci-flow compactness, using the
actual based rescalings of the prescribed pole. Pointed smooth and measure
comparison are not inputs or conclusions of this construction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The selected literal source family is exactly the original CMZ
interior-rescaling family, with no change of its kernels or probabilities. -/
theorem closedTangentSourceFamily_eq_interior {h b : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] :
    (fun o => equalAmbientPair (varyingFamily (fun n => closedTangentSourcePair
      (closedLimitInteriorPast Q full hb) z (scale n)) T o) (by cases o <;> rfl)) =
      interiorTangentSourceFamily Q full hb z T scale id := by
  funext o
  cases o <;> rfl

/-- Actual native tangent data at the original prescribed interior point,
including strict divergent scales and a closed-source presentation with
exactly the original all-poles entropy floor. -/
structure ClosedInteriorPresentedTangent {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (full : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩) (L : ℝ) where
  scale : ℕ → ℝ≥0
  [scale_nonzero : ∀ n, NeZero (scale n)]
  scale_strict : StrictMono (fun n => (scale n : ℝ))
  scale_tendsto : Tendsto (fun n => (scale n : ℝ)) atTop atTop
  tangent : MetricFlowPair.{u} (Iic (0 : ℝ))
  all_times : tangent.times = Iic 0
  future_continuous : tangent.flow.IsFutureContinuous
  bounds : ∀ J ⊆ Iic (0 : ℝ),
    tangent.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1
  pole : tangent.HasSingletonSlice 0
  isTangent : (closedLimitInteriorPast Q full hb).IsTangentFlowAlong
    ⟨0, by simp⟩ z tangent scale
  presentation : ClosedNoncollapsedLimitPresentation (E := E) (N := N)
    (le_refl 0) L tangent
  comparison : Correspondence.{u, u}
    (fun o => (varyingFamily (fun n => closedTangentSourcePair
      (closedLimitInteriorPast Q full hb) z (scale n)) tangent o).flow) (Iic 0)
  complete : ∀ t, CompleteSpace (comparison.Space t)
  separable : ∀ t, SeparableSpace (comparison.Space t)
  converges : ConvergesWithinOnCompacts
    (varyingFamily (fun n => closedTangentSourcePair
      (closedLimitInteriorPast Q full hb) z (scale n)) tangent) comparison ∅

/-- Construct the tangent itself, rather than postulating its existence.
All presenting metrics, kernels and poles come from the given presentation;
the same L is used before every scale and every row selection. -/
theorem ClosedNoncollapsedLimitPresentation.exists_interior_presented_tangent
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hN : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩) :
    Nonempty (ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z L) := by
  classical
  let G := closedLimitInteriorPast Q full hb
  let scale : ℕ → ℝ≥0 := fun n => (n : ℝ≥0) + 1
  let : ∀ n, NeZero (scale n) := fun n => ⟨by dsimp [scale]; positivity⟩
  let F := fun n => closedTangentSourcePair G z (scale n)
  have hP (n : ℕ) : Nonempty (ClosedNoncollapsedLimitPresentation
      (E := E) (N := N) (le_refl 0) L (F n)) := by
    exact P.interiorTangentSource_presentation hN hH full hb z
      (closedTangentSourcePair G z 1) scale id n
  let S := fun n => Classical.choice (hP n)
  obtain ⟨X⟩ := exists_closedTangentSourceLimit F S
  let selected := fun n => scale (X.seq n)
  let : ∀ n, NeZero (selected n) := fun n => inferInstanceAs (NeZero (scale (X.seq n)))
  have hstrict : StrictMono (fun n => (selected n : ℝ)) := by
    intro m n hmn
    dsimp [selected, scale]
    exact_mod_cast Nat.add_lt_add_right (X.strict hmn) 1
  have hdiv : Tendsto (fun n => (selected n : ℝ)) atTop atTop := by
    simpa only [selected, scale, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      Function.comp_def] using
      tendsto_atTop_add_const_right _ 1
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp X.strict.tendsto_atTop)
  have htangent : G.IsTangentFlowAlong ⟨0, by simp⟩ z X.limit selected :=
    isTangentFlowAlong_of_closedTangentSource_convergence G z X.limit X.pole selected
      X.comparison X.converges
  exact ⟨{
    scale := selected
    scale_strict := hstrict
    scale_tendsto := hdiv
    tangent := X.limit
    all_times := X.all_times
    future_continuous := X.future_continuous
    bounds := X.bounds
    pole := X.pole
    isTangent := htangent
    presentation := X.presentation
    comparison := X.comparison
    complete := X.complete
    separable := X.separable
    converges := X.converges }⟩

end RicciFlow.VolumeDichotomy
