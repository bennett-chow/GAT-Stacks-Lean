/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPoissonEquation
import DifferentialGeometry.Analysis.Elliptic.MetricExtension
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

/-! # The actual smooth metric supplies the local soliton Poisson lift -/

noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [SigmaCompactSpace M] in
/-- For the actual chart density `J` and inverse metric, the local lift solves
`div(J g⁻¹ grad v)=J(n/(2τ)−R)`. The coefficient and scalar-curvature
regularity are derived from the given smooth metric. -/
theorem exists_metric_soliton_trace_poisson_lift
    (g : SmoothRiemannianMetric I M) (α : M) (τ : ℝ)
    (hd : 2 ≤ Module.finrank ℝ E) {Ω U : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsCompact (closure Ω))
    (hΩO : closure Ω ⊆ chartTargetEuclid (I := I) α)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v U ∧ ∀ x ∈ U,
      (∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
        (fun y => DeGiorgi.matMulE
          (Matrix.of (fun i j => weightedInvGramOnEuclid (I := I) g α i j y))
          (DeGiorgi.smoothGradField v y) i) x (EuclideanSpace.single i 1)) =
        densityOnEuclid (I := I) g α x *
          ((Module.finrank ℝ E : ℝ) / (2 * τ) -
            metricScalarAt (I := I) g
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm x))) := by
  let O := chartTargetEuclid (I := I) α
  let a : V → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y => Matrix.of (fun i j => weightedInvGramOnEuclid (I := I) g α i j y)
  let R : V → ℝ := fun y => metricScalarAt (I := I) g
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
  have sR : ContDiffOn ℝ ∞ R O := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (metricScalar_smooth (I := I) g).comp_contMDiffOn
      (contMDiffOn_chart_symm (I := I) α)
  have sF : ContDiffOn ℝ ∞ (fun y => densityOnEuclid (I := I) g α y *
      ((Module.finrank ℝ E : ℝ) / (2 * τ) - R y)) O :=
    (densityOnEuclid_contDiffOn (I := I) g α).mul (contDiffOn_const.sub sR)
  exact exists_local_classical_poisson_lift hd (chartTargetEuclid_isOpen (I := I) α)
    hΩ hΩb hΩc hΩO hU hUc hUΩ a
    (fun i j => weightedInvGramOnEuclid_contDiffOn (I := I) g α i j)
    (fun _ hx => weightedInvGramOnEuclid_posDef (I := I) g α hx) sF

end RicciFlow.VolumeDichotomy.Closing
