/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactTestHeat
/-! # Probability of the actual original moving-pole transitions -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On the same original rows and at the same convergent moving poles,
the actual strict-past transition measures have mass one on a tail. -/
theorem original_moving_pole_transition_probability
    (σ θ : ℕ → ℕ) (hσ : StrictMono σ) (hθ : StrictMono θ) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∀ (τ : (R none).times) (x : (R none).flow.SpaceTime)
      (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
      C.PointConvergesWithin (fun o => (extend x xs o).time)
        (fun o => (extend x xs o).point) S → τ.val < (x.time : ℝ) →
      ∀ᶠ i in atTop, IsProbabilityMeasure (conjugateKernelMeasure (P.metric (σ (θ i)))
        (P.originalKernel (σ (θ i))) (xs (θ i)).time (xs (θ i)).point.val τ.val) := by
  intro R C τ x xs S conv bt
  have depth : Tendsto (fun i => (P.depth (σ (θ i)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp (hσ.comp hθ).tendsto_atTop)
  have tc := ((C.pointConvergesWithin_iff _ _ _).mp conv).1
  filter_upwards [depth.eventually (eventually_ge_atTop (-τ.val)),
    hθ.tendsto_atTop.eventually (tc.eventually (Ioi_mem_nhds bt))] with i hd later
  let k := σ (θ i)
  have hs : τ.val ∈ (closedPoleSlab (P.depth k) h hh).carrier :=
    ⟨by dsimp [k]; linarith, τ.property.1.le⟩
  have hp : ((xs (θ i)).time : ℝ) ∈ (closedPoleSlab (P.depth k) h hh).carrier :=
    (xs (θ i)).time.2.2
  have ev :=
    RicciFlow.Analysis.Heat.Evolving.forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
    (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth τ hs (xs (θ i)).time hp later.le
  exact ev.isProbabilityMeasure_conjugate le_rfl later.le le_rfl _

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
