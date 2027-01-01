/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFlowUnderDiffeomorphism
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusUnderDiffeomorphism
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSourceIsometry
import RicciFlow.Bamler.MetricFlow.OriginalNoncollapseChart
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Pseudolocality.CurvatureVolume.Pullback
import DifferentialGeometry.Topology.StandardModel

/-! # A regular chart for an original source in an arbitrary finite-dimensional model

The entropy and curvature assumptions refer to the given metric on the given
physical row. The canonical Euclidean copy supplies the carrier of its chart.
The flow isometry identifies the original heat measures on that same row.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal
universe u

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
attribute [local instance] borelOf

/-- The dimension, two-sided curvature bound and original positive volume
floor hold on a chart of the actual support restriction. -/
theorem closed_original_window_source_chart_bounds_of_general_model
    {h : ℝ} (hh : 0 ≤ h) (j : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab j h hh).carrier) (p : N)
    {W : Set ℝ} (hW : W ⊆ (closedPoleSlab j h hh).carrier) (hconn : W.OrdConnected)
    (hleft : ∀ t ∈ W, ∃ s ∈ W, s < t) (hbefore : ∀ t ∈ W, t < h)
    (z : ((closedPoleHeatPair hh j g hg p).flow.restrict hW).SpaceTime)
    {ρ τ Y : ℝ} (hρ : 0 < ρ) (hscale : (ρ / 2) ^ 2 ≤ τ)
    (hslab : Icc ((z.time : ℝ) - τ) z.time ⊆ W)
    (hradius : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) <
      curvatureRadius (toSolutionOn g (closedPoleSlab j h hh)) z.point.val z.time)
    (hwindow : Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ W)
    (hN : -Y ≤ pointedNashEntropy g
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
      ((z.time : ℝ) - τ) z.time z.point.val) :
    let n := Module.finrank ℝ E
    let α := noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n
    0 < α ∧ ∃ (ψ : ((closedPoleHeatPair hh j g hg p).flow.restrict hW).RegularChart)
      (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.dim = n ∧ ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds ρ α ∧
      Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ ψ.openTimes := by
  intro n α
  have hn : 0 < n := NeZero.pos _
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn.ne'⟩
  let c := DifferentialGeometry.Geometry.Topology.standardModelCopy (I := 𝓘(ℝ, E)) (M := N)
    (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv
  let : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  let m (t : ℝ) := Diffeomorph.pullbackMetricCross (g t) c.equiv.symm
  let D : RealTimeInterval := {
    carrier := W
    regular := interior W
    initial := z.time
    initial_mem := z.time.2
    regular_subset := interior_subset
    regular_isOpen := isOpen_interior
    regular_mem_nhds := fun ht => mem_interior_iff_mem_nhds.mp ht }
  let base := closed_original_native_ricciFlow hh j g hg
  have hab : -((j : ℝ) + 1) < h := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have copy : RicciFlow.Geometry.Flow.IsRicciFlowOn m (Icc (-((j : ℝ) + 1)) h) :=
    RicciFlow.Pseudolocality.isRicciFlowOn_pullbackCross hab base c.equiv.symm
  let flow := base.mono hW
  let flow' := copy.mono hW
  let ker := closed_original_kernel_on_subset hh j g hg hW
  let ker' := isEvolvingHeatKernelOn_intervalHeatKernel m hconn flow'.metric_local_extension
  let ordinary := original_metricFlow_pullbackIsometry g c.equiv.symm hconn flow flow' ker ker'
  let support := closed_original_window_supportIsometry hh j g hg p hW hconn hbefore
  let φ := regularChartOfRicciFlowOn hconn hleft flow' ker'
  let ψ := φ.mapFlowIsometry (ordinary.trans support.symm)
  let x := c.equiv z.point.val
  have hx : c.equiv.symm x = z.point.val := by
    exact c.equiv.symm_apply_apply z.point.val
  have hr := hradius.trans_le
    (curvatureRadius_le_of_same_metric_time_subset (D' := D) g hW z.point.val z.time)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (n : ℝ) * (ρ / 2) ≤ (n : ℝ) * ρ :=
    mul_le_mul_of_nonneg_left (half_le_self hρ.le) (Nat.cast_nonneg n)
  have volume := volume_ball_ge_of_curvatureRadius_and_entropy_on_interval (toSolutionOn g D)
    hconn Subset.rfl flow ker (half_pos hρ) hscale hslab hn z.point.val
    ((ENNReal.ofReal_le_ofReal hhalf).trans_lt hr) hN
  have hv : ENNReal.ofReal α ≤
      riemannianVolumeMeasure (𝓡 n) c.Q (m z.time) (riemannianBallOf (m z.time) x (ρ / 2)) := by
    rw [show riemannianVolumeMeasure (𝓡 n) c.Q (m z.time) (riemannianBallOf (m z.time) x (ρ / 2)) =
      riemannianVolumeMeasure 𝓘(ℝ, E) N (g z.time) (riemannianBallOf (g z.time) z.point.val (ρ / 2))
      from by
        have v := RicciFlow.Pseudolocality.volume_ball_pullbackCross
          (g z.time) c.equiv.symm x (ρ / 2)
        rw [hx] at v
        exact v]
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) N (g z.time)
    let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr volume
  have hr' : ENNReal.ofReal ρ < curvatureRadius (toSolutionOn m D) x z.time := by
    rw [show curvatureRadius (toSolutionOn m D) x z.time =
      curvatureRadius (toSolutionOn g D) z.point.val z.time from by
        have v := original_curvatureRadius_pullback g c.equiv.symm D x z.time
        rw [hx] at v
        exact v]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith : ρ ≤ (n : ℝ) * ρ)).trans_lt hr
  have bound := regularChartOfRicciFlowOn_bounds_of_lt_curvatureRadius (toSolutionOn m D)
    hconn hleft flow' ker' x hρ hr' hwindow hv
  refine ⟨mul_pos (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos (half_pos hρ) _), ψ, x, z.time.2, rfl, ?_, bound.1, bound.2⟩
  apply support.spaceTimeEquiv.injective
  let v : φ.Carrier × φ.times := (x, ⟨_, z.time.2⟩)
  have he := RegularChart.mapFlowIsometry_toSpaceTime φ (ordinary.trans support.symm) v
  refine (congrArg support.spaceTimeEquiv he).trans ?_
  change support.spaceTimeEquiv (support.spaceTimeEquiv.symm
    (ordinary.spaceTimeEquiv (φ.toSpaceTime v))) = support.spaceTimeEquiv z
  rw [support.spaceTimeEquiv.apply_symm_apply]
  exact congrArg (fun y => (⟨z.time, y⟩ : (metricFlowOfRicciFlowOn hconn flow ker).SpaceTime))
    (c.equiv.symm_apply_apply z.point.val)

end RicciFlow.VolumeDichotomy
