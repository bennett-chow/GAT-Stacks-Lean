/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart
import RicciFlow.Bamler.Volume.OriginalNoncollapseInterval

/-! # Entropy and actual curvature radius give the original noncollapsed chart

The original interval flow, full kernel and Nash anchor produce the ball-volume
input of the regular-chart bounds. The dimensional radius shrink supplies the
scalar upper bound needed by Bamler I, Theorem6.1. No volume conclusion or
analytic constructor hypothesis is supplied by the caller.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff ENNReal

namespace Bamler.SmoothFlow
universe u
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {K : KernelFunction M}
attribute [local instance] borelOf
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- An original Nash anchor and the actual curvature radius give positive chart
volume and all regular-chart bounds, retaining the same flow, kernel and pole. -/
theorem regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hDl : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    (x : M) {t ρ τ Y : ℝ} (hρ : 0 < ρ) (hscale : (ρ / 2) ^ 2 ≤ τ)
    (hslab : Icc (t - τ) t ⊆ D.carrier)
    (hradius : ENNReal.ofReal ((n : ℝ) * ρ) < curvatureRadius S x t)
    (hwindow : Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ D.carrier)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (t - τ) t x) :
    let α := noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n
    let φ := regularChartOfRicciFlowOn hD hDl hflow hK
    0 < α ∧ (φ.toChartFlow x t).Bounds ρ α ∧
      Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ φ.openTimes := by
  dsimp only
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hr1 : ENNReal.ofReal ρ < curvatureRadius S x t :=
    (ENNReal.ofReal_le_ofReal (by nlinarith : ρ ≤ (n : ℝ) * ρ)).trans_lt hradius
  have hr2 : ENNReal.ofReal
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)*(ρ / 2)) < curvatureRadius S x t := by
    rw [finrank_euclideanSpace_fin]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith : (n : ℝ)*(ρ / 2) ≤ (n : ℝ) * ρ)).trans_lt hradius
  have hv := volume_ball_ge_of_curvatureRadius_and_entropy_on_interval S hD hregular
    hflow hK (half_pos hρ) hscale hslab
    (by simpa only [finrank_euclideanSpace_fin] using NeZero.pos n) x hr2 hN
  let μ := riemannianVolumeMeasure (𝓡 n) M (S.base.metric t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hvolume : ENNReal.ofReal (noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n) ≤
      μ (riemannianBallOf (S.base.metric t) x (ρ / 2)) := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    simpa only [finrank_euclideanSpace_fin, sliceVolume, Measure.real] using hv
  exact ⟨mul_pos (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos (half_pos hρ) n),
    regularChartOfRicciFlowOn_bounds_of_lt_curvatureRadius S hD hDl hflow hK
      x hρ hr1 hwindow hvolume⟩

end Bamler.SmoothFlow
