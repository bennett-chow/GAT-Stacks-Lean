/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSurvivingSliceDiffeomorph

/-! # The literal model dimension for an original native fiber inclusion -/
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Equality of the dimension indices changes only the model used on the native
fiber; the inclusion keeps the same original regular point at every argument. -/
theorem actual_native_fiber_inclusion_at_model_dimension
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H)
    (s : ℝ) (n m : ℕ) (dim : n = m) :
    let F := (P.originalOpenPairs none).flow
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime F A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let V := P.originalAtlasSliceDomain σ K s m
    ∀ (e : V → X) (_ : ∀ y, CoveredRegularSpacetime.nativePoint (e y) = (y.val : F.regularPart)),
      ContMDiff (𝓡 m) J ∞ e := by
  cases dim
  exact P.original_clock_fiber_inclusion_contMDiff σ K conc s n

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
