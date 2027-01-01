/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalOpenLeftFlow
import RicciFlow.Bamler.MetricFlow.OriginalNoncollapseChart

/-! # Original radius and entropy produce actual open-left chart bounds

The chart is constructed on the unchanged original metric with its original
closed heat kernel. No original endpoint is declared left-open. Only the
chosen open-left subsolution enters the native regular-chart constructor.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume Bamler Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
/-- A positive radius and fixed earlier/later time buffers admit one smaller
chart scale and its entropy scale, before any source spatial point is used. -/
theorem exists_buffered_original_chart_scale {a t h τ L : ℝ}
    (hat : a < t) (hth : t < h) (hτ : 0 < τ) (hL : 0 < L) (n : ℕ) :
    ∃ ρ > 0, (n : ℝ) * ρ < L ∧ (ρ / 2) ^ 2 ≤ τ ∧
      Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ Ioo a h := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  let δ := min (L / ((n : ℝ) + 1)) (min 1 (min (t - a) (min (h - t) τ)))
  have hδ : 0 < δ := lt_min (div_pos hL hn)
    (lt_min zero_lt_one (lt_min (sub_pos.mpr hat) (lt_min (sub_pos.mpr hth) hτ)))
  obtain ⟨ρ, hρ, hρδ⟩ := exists_between hδ
  have hρL : ρ < L / ((n : ℝ) + 1) := hρδ.trans_le (min_le_left _ _)
  have hρ1 : ρ < 1 := hρδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρa : ρ < t - a :=
    hρδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρh : ρ < h - t := hρδ.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρτ : ρ < τ := hρδ.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hsq : ρ ^ 2 < ρ := by nlinarith
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · have hp := (lt_div_iff₀ hn).mp hρL
    nlinarith
  · nlinarith
  · intro u hu
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

variable {n : ℕ} [NeZero n] {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- An original curvature-radius lower bound and Nash floor construct all
native chart bounds on a buffered open-left subsolution, using the identical
closed kernel. The chart's center and the original spatial point coincide. -/
theorem closed_original_openLeft_chart_bounds
    {h a : ℝ} (hh : 0 ≤ h) (j : ℕ)
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) N)
    (hg : IsRicciFlowOn g (closedPoleSlab j h hh).carrier)
    (hbuf : -((j : ℝ) + 1) ≤ a) (hah : a < h)
    (x : N) {t ρ τ Y : ℝ} (hρ : 0 < ρ) (hscale : (ρ / 2) ^ 2 ≤ τ)
    (hslab : Icc (t - τ) t ⊆ Ioc a h)
    (hradius : ENNReal.ofReal ((n : ℝ) * ρ) <
      curvatureRadius (toSolutionOn g (closedPoleSlab j h hh)) x t)
    (hwindow : Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ Ioc a h)
    (hN : -Y ≤ pointedNashEntropy g
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) (t - τ) t x) :
    let hflow := closed_original_native_openLeft_ricciFlow hh j g hg hbuf
    let hK := closed_original_kernel_on_openLeft hh j g hg hbuf
    let hleft := (closed_original_openLeft_solution_and_radius hh j g hg hbuf hah).2.1
    let φ := regularChartOfRicciFlowOn ordConnected_Ioc hleft hflow hK
    let α := noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n
    0 < α ∧ (φ.toChartFlow x t).Bounds ρ α ∧
      Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ φ.openTimes := by
  intro hflow hK hleft φ α
  let D := RealTimeInterval.openClosed a h h ⟨hah, le_rfl⟩
  have hsub : D.carrier ⊆ (closedPoleSlab j h hh).carrier :=
    fun _ ht => ⟨hbuf.trans ht.1.le, ht.2⟩
  have hreg : interior D.carrier ⊆ D.regular := by
    change interior (Ioc a h) ⊆ Ioo a h
    rw [interior_Ioc]
  exact regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius (toSolutionOn g D)
    ordConnected_Ioc hreg hleft hflow hK x hρ hscale hslab
    (hradius.trans_le (curvatureRadius_le_of_same_metric_time_subset g hsub x t)) hwindow hN

end RicciFlow.VolumeDichotomy
