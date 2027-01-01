/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Theorem
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.PotentialDerivativeDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.SharpSublevel

/-! # Sharp geometric estimates on the same normalized spherical end -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Integration.Measure
open scoped Topology Manifold ContDiff
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All estimates use the actual height, metric and area. The field at order
k+2 is the kth covariant derivative of the Hessian of the normalized potential. -/
structure SharpSphericalEndEstimates (D : NormalEndChart g f) : Prop
    extends IntrinsicSphericalEndEstimates D where
  round_limit : D.IntrinsicRoundLimit
  potential_distance : ∀ o : M, let d := fun x => (riemannianEDistOf g o x).toReal
    Tendsto (fun x => f x / d x) (comap d atTop) (𝓝 1)
  potential_derivatives : ∀ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ x in comap (norm : Euc 4 → ℝ) atTop,
    normSq0S g (D.chart x) (2+k)
      (iterCov g 2 (metricNabla0S g (metricDualOneForm g (gradG g f))) k (D.chart x)) ≤
      K / ‖x‖ ^ (2+k)
  level_area : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
    c * s^(3/2:ℝ) ≤ (riemannianHausdorffMeasure g 3).real {x | f x = s} ∧
    (riemannianHausdorffMeasure g 3).real {x | f x = s} ≤ K * s^(3/2:ℝ)
  sublevel_volume : ∃ K ≥ (0 : ℝ), ∀ᶠ s : ℝ in atTop,
    (riemannianVolumeMeasure I₄ M g).real {x | f x ≤ s} ≤ K * s^(5/2:ℝ)

/-- In a complete four-dimensional steady singularity model with one ordinary
spherical-cylinder tangent, the entire normalized potential end satisfies all
the geometric estimates in the manuscript's Proposition 1.2. -/
theorem SmoothCylindricalModel.sphericalEnd_with_sharp_estimates (H : SmoothCylindricalModel g f) :
    ∃ (p : M) (c : ℝ) (hc : 0 < c), (∀ x, f p ≤ f x) ∧ (∀ x, hamiltonEnergy g f x = c) ∧
      let h := scaleMetric c hc g
      let F := f - ContMDiffMap.const (f p)
      NormalizedSmoothSoliton h F ∧ ∃ D : NormalEndChart h F, SharpSphericalEndEstimates D := by
  obtain ⟨p,c,hc,hp,he,h,D,hround,hD,hd⟩ := H.sphericalEnd
  refine ⟨p,c,hc,hp,he,h,D,hD,hround,hd,
    hD.curvature.potential_covariant_decay D h.toChart.toSteadySolitonEquations,
    hD.uniform_round.hausdorff_area_three_halves D,?_⟩
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (scaleMetric c hc g)
  exact hD.toSphericalLevelBounds.sublevel_volume_five_halves D h.toChart
    (lt_add_of_pos_right D.start zero_lt_one) (h.compact_sublevels _).measure_lt_top.ne

end BryantBlueprint
