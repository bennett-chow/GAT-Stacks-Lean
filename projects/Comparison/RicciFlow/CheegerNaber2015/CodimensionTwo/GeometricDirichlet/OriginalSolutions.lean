import RicciFlow.CheegerNaber2015.CodimensionTwo.GeometricDirichlet.InteriorExtension
import RicciFlow.CheegerNaber2015.CodimensionTwo.CoordinateDirichlet.Perturbation

/-! Genuine Riemannian harmonic replacements in a near-Euclidean compact chart. -/
noncomputable section
open Manifold Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis Analysis.Laplacian.MetricExtension Analysis.Laplacian.ChartLocalLaplacian
  Integral.Measure Integral.L2 Geometry.Operator Geometry.Connection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation:max "Std" e:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ e))

/-- On the chosen chart the original harmonic coordinates have simultaneous L² value and
first-derivative errors tending to zero with the operator error in the metric conductivity. -/
theorem exists_harmonic_replacement_in_original_chart
    (hd : 2 ≤ Module.finrank ℝ E) {s r R : ℝ} (hr : 0 < r) (hsr : s < r) (hrR : r < R) :
    ∃ C ≥ (0 : ℝ), ∀ (g : SmoothRiemannianMetric I M) (a : M),
      ball (0 : Std E) R ⊆ chartTargetEuclid (I := I) a →
      ∀ ε ≥ (0 : ℝ), ε ≤ 1 / 2 →
      (∀ x ∈ ball (0 : Std E) r, ∀ ξ, ‖DeGiorgi.matMulE
        (Matrix.of (fun i j => weightedInvGramOnEuclid g a i j x)) ξ - ξ‖ ≤ ε * ‖ξ‖) →
      ∀ j : Fin (Module.finrank ℝ E), ∃ (f : M → ℝ) (v : Std E → ℝ),
        ContMDiff I 𝓘(ℝ) ∞ f ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
        ContinuousOn v (closedBall 0 r) ∧ (∀ x ∈ sphere 0 r, v x = x j) ∧
        (∀ x ∈ closedBall 0 r, |v x| ≤ r) ∧
        (∀ x ∈ closedBall (0 : Std E) s,
          let y := (extChartAt I a).symm ((toEuclidean (E := E)).symm x)
          f y = v x ∧ laplacian (LeviCivita g) g f y = 0) ∧
        (∫ x in ball (0 : Std E) r, ‖DeGiorgi.smoothGradField v x - EuclideanSpace.single j 1‖
          ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ C * ε ∧
        (eLpNorm (fun x => v x - x j) 2 (volume.restrict (ball 0 r))).toReal ≤ C * ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨C,hC,H⟩ := DeGiorgi.exists_coordinate_dirichlet_perturbation_constant hd hr hrR
  refine ⟨C,hC,fun g a hU ε hε hsmall hflux j => ?_⟩
  let A (x : Std E) := Matrix.of (fun i j => weightedInvGramOnEuclid g a i j x)
  obtain ⟨v,hv,hvc,hb,hsup,hh,hE,hF⟩ := H A
    (fun i j => (weightedInvGramOnEuclid_contDiffOn g a i j).mono hU)
    (fun x hx => weightedInvGramOnEuclid_posDef g a (hU hx)) ε hε hsmall hflux j
  obtain ⟨f,hf,hgeom⟩ := exists_harmonic_chart_extension_of_conductivity g a hsr
    ((ball_subset_ball hrR.le).trans hU) (B := A) (fun _ _ => rfl) v hv hh
  exact ⟨f,v,hf,hv,hvc,hb,hsup,hgeom,hE,hF⟩

end DifferentialGeometry
