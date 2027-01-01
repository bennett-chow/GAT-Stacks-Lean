/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.GaussianLineHeat
import RicciFlow.VolumeDichotomy.SplitLineSpaceTime

/-! # Actual Gaussian-coordinate Fourier modes are classical heat solutions -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped ENNReal NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {P : MetricFlow.{u} (Iio h)}

/-- The exact Gaussian coordinate yields a genuine bounded-mode HeatFlow on
any restriction of the original metric flow. -/
def InteriorGaussianSplit.cosHeatFlowOn (L : InteriorGaussianSplit P)
    {J : Set ℝ} (hJ : J ⊆ Iio h) (k a : ℝ) : (P.restrict hJ).HeatFlow :=
  gaussianLineCosHeatFlow (P.restrict hJ)
    (fun t => L.lineCoordinate ⟨t, hJ t.2⟩)
    (fun t => (L.lipschitz_lineCoordinate ⟨t, hJ t.2⟩).continuous.measurable)
    (fun s t hst p => L.map_lineCoordinate_kernel ⟨s, hJ s.2⟩ ⟨t, hJ t.2⟩ hst p) k a

/-- Every actual regular chart pulls the bounded Fourier mode back to the
classical heat equation. The equality hvalue merely specifies the extension
outside J; no PDE or regularity of the coordinate is assumed. -/
theorem InteriorGaussianSplit.cosHeatOnRegularChart
    (L : InteriorGaussianSplit P) (φ : P.RegularChart)
    {J : Set ℝ} (hJ : J ⊆ φ.times) (hord : J.OrdConnected)
    (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t) (l : ℝ) (hl : ∀ t ∈ J, l ≤ t)
    (k a : ℝ) (v : ℝ → φ.Carrier → ℝ)
    (hvalue : ∀ t (ht : t ∈ J) y,
      v t y = Real.exp (-k ^ 2 * t) * Real.cos
        (k * (L.lineCoordinate ⟨t, φ.times_subset (hJ ht)⟩ (φ.slice ⟨t, hJ ht⟩ y) - a))) :
    ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) v := by
  let u := L.cosHeatFlowOn (hJ.trans φ.times_subset) k a
  apply φ.heat J hJ hord hleft u
  · exact ⟨Real.exp (-k ^ 2 * l), gaussianLineCosHeatFlow_bounded _ _ _ _ k a l
      (fun t => hl t t.2)⟩
  · exact hvalue
end RicciFlow.VolumeDichotomy
