/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianUniformPair
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # Dimension-only actual pair Gaussians after a physical past buffer -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar deficit at the source is dimensionally bounded when the
closed flow has already existed for at least the tested heat age. -/
theorem closedRicciFlow_scalar_floor_of_past_buffer
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hclosed : RicciFlow.Geometry.IsRicciFlowOn g (Icc a b))
    (hdim : 0 < Module.finrank ℝ E) (hst : s < t) (htb : t ≤ b)
    (hwarm : t - s ≤ s - a) (y : M) :
    -((Module.finrank ℝ E : ℝ) / 2) / (t - s) ≤ metricScalarAt (g s) y := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have has : a < s := by linarith
  have hab : a < b := (has.trans hst).trans_le htb
  let D := RealTimeInterval.closed a b hab.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hg₀ : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) :=
    hclosed.locallySmooth a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab.le
  have hnew : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b) := ⟨hg₀, hclosed.equation⟩
  have hS : IsSolutionOn S := hnew.isSolutionOn (uniqueDiffOn_Icc hab)
  have hs := scalar_lower_bound_from_earlier_slice S hS has
    (fun q hq => ⟨hq.1, hq.2.trans (hst.le.trans htb)⟩)
    (fun q hq => ⟨hq.1, hq.2.trans_le (hst.le.trans htb)⟩) y
  change -(Module.finrank ℝ E : ℝ) / (2 * (s - a)) < metricScalarAt (g s) y at hs
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have hh := div_le_div_of_nonneg_left hn (sub_pos.mpr hst) hwarm
  have he : -(Module.finrank ℝ E : ℝ) / (2 * (s - a)) =
      -((Module.finrank ℝ E : ℝ) / 2) / (s - a) := by simp only [div_mul_eq_div_div, neg_div]
  rw [he, neg_div] at hs
  rw [neg_div]
  linarith

/-- A dimension-only pair Gaussian for the same physical closed-flow kernel,
with the analytic scalar-floor input discharged by its earlier time buffer. -/
theorem closedRicciKernel_pair_le_entropy_scaled_gaussian_of_past_buffer
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hclosed : RicciFlow.Geometry.IsRicciFlowOn g (Icc a b))
    (hK : IsEvolvingHeatKernel g a b K) (hdim : 2 ≤ Module.finrank ℝ E)
    (hst : s < t) (htb : t ≤ b) (hwarm : t - s ≤ s - a) (x y₁ y₂ : M) :
    K x t y₁ s * K x t y₂ s ≤
      coarsePairGaussianCoefficient (Module.finrank ℝ E) ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-2 * pointedNashEntropy g K s t x) *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / (64 * (t - s))) := by
  have has : a < s := by linarith
  exact closedRicciKernel_pair_le_entropy_scaled_gaussian hclosed
    ((has.trans hst).trans_le htb) hK hdim has.le hst htb (by positivity)
    (closedRicciFlow_scalar_floor_of_past_buffer hclosed (by omega) hst htb hwarm) x y₁ y₂

end RicciFlow.VolumeDichotomy
