/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPhysicalMetric
import RicciFlow.VolumeDichotomy.ClosedSplittingDefectPullback

/-! # Intrinsic gradient and Hessian defects of the actual closed row in an atlas member -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On the actual atlas map both scalar defects of every smooth signed observable
agree exactly with the defects on the physical closed manifold. The tail is
independent of the observable, the point and the time in the member. -/
theorem original_window_physical_splitting_defects {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ t ∈ K.lim.times, ∃ ht : t ∈ (K.chart i).times,
        ∀ (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W],
          let e (x : W) := ((K.chart i).slice ⟨t, ht⟩ (K.toCarrier i x.val)).val
          let m := (localPullMetric ((K.chart i).metric t) (K.toCarrier i) he).restrictOpen W
          let g := P.metric (σ i) t
          ∀ (f : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) (x : W),
            |normGradSqFun m (f ∘ e) x - 1| = |normGradSqFun g f (e x) - 1| ∧
            normSq0S m x 2 (hessTensorAt m (f ∘ e) x) =
              normSq0S g (e x) 2 (hessTensorAt g f (e x)) := by
  filter_upwards [P.original_window_physical_pullback_metric hbh htimes σ hσ K] with i hi
  obtain ⟨he, H⟩ := hi
  refine ⟨he, ?_⟩
  intro t ht
  obtain ⟨ht', hc⟩ := H t ht
  refine ⟨ht', ?_⟩
  intro W _ _ e m g f x
  obtain ⟨hd, _, hmetric⟩ := hc W
  have hm : localPullMetric g e hd = m := hmetric
  simpa only [hm] using closedLine_splitting_defects_localPull g e hd f x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
