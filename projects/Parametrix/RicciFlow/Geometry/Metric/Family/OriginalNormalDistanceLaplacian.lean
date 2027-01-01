/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.OriginalNormalSliceMetric
import RicciFlow.Geometry.Operator.OpenRadialLaplacian

/-! # The true squared-distance Laplacian and moving transport coefficient -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Exponential RicciFlow.Geometry.Manifold RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M}
  {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
  {A : Set (ℝ × M)} {r : ℝ}
private local instance (U : TopologicalSpace.Opens F) : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

/-- The actual squared-distance Laplacian has exactly the radial log-Jacobian
correction, on the full same normal ball and including its center. -/
theorem OriginalMovingNormalChart.distance_laplacian
    (d : OriginalMovingNormalChart b g f A r) (p : ℝ × M)
    (v : d.moving.sliceDomain p) :
    laplacian (LeviCivita (g p.1)) (g p.1) (fun x => normalDistanceSq g (p.1, p.2, x))
        (originalNormalMap b f g p v) =
      2 * (Module.finrank ℝ F : ℝ) +
        2 * fderiv ℝ (fun w => Real.log (originalNormalDensity b f g p w)) v (v : F) := by
  have hv : (p, (v : F)) ∈ d.moving.graph.source := v.property
  have ht := d.moving.graph.map_source hv
  have hs := (d.distance_smooth.contMDiffAt (d.moving.graph.open_target.mem_nhds ht))
  rw [d.moving.graph_eq] at hs
  have hslice : ContMDiffAt I 𝓘(ℝ, ℝ) 2
      (fun x => normalDistanceSq g (p.1, p.2, x)) (originalNormalMap b f g p v) :=
    (hs.comp (originalNormalMap b f g p v) (contMDiffAt_const.prodMk
      (contMDiffAt_const.prodMk contMDiffAt_id))).of_le
        (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  have he : (fun w : d.moving.sliceDomain p =>
      normalDistanceSq g (p.1, p.2, originalNormalMap b f g p w)) =
      fun w : d.moving.sliceDomain p => ‖(w : F)‖ ^ 2 := by
    funext w
    have hh := d.distance_identity (x := (p, (w : F))) w.property
    simpa only [Function.comp_apply, d.moving.graph_eq] using hh
  have hl := d.moving.sliceMetric_laplacian (g p.1) p v hslice
  rw [he] at hl
  rw [← hl, laplacian_norm_sq_of_radial_metric _ _ (d.sliceMetric_gauss p)]
  have hdensity : riemannianVolumeDensity
      ((euclideanMetric (E := F)).restrictOpen (d.moving.sliceDomain p))
      (d.moving.sliceMetric (g p.1) p) =
      fun w : d.moving.sliceDomain p => originalNormalDensity b f g p w :=
    funext (d.sliceMetric_density p)
  rw [hdensity]
  have hj : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ)
      (fun w => Real.log (originalNormalDensity b f g p w)) (v : F) :=
    ((d.density_contDiffAt p v).log (d.density_pos p v).ne').contMDiffAt.mdifferentiableAt
      (by simp)
  have hd := mvfderiv_restrictOpen (d.moving.sliceDomain p)
    (fun w => Real.log (originalNormalDensity b f g p w)) v (v : F) hj
  erw [hd, mvfderiv_model_apply_eq_fderiv]
  rfl

/-- The actual transport coefficient B includes the time drift with the
positive one-half sign forced by fixed-geometric-point differentiation. -/
theorem OriginalMovingNormalChart.transport_coefficient
    (d : OriginalMovingNormalChart b g f A r) (p : ℝ × M)
    (v : d.moving.sliceDomain p) :
    (laplacian (LeviCivita (g p.1)) (g p.1) (fun x => normalDistanceSq g (p.1, p.2, x))
        (originalNormalMap b f g p v) -
      deriv (fun t => normalDistanceSq g (t, p.2, originalNormalMap b f g p v)) p.1 -
      2 * (Module.finrank ℝ F : ℝ)) / 4 =
      (1 / 2 : ℝ) * fderiv ℝ (fun w => Real.log (originalNormalDensity b f g p w)) v (v : F) +
      (1 / 2 : ℝ) * ⟪(v : F), d.moving.drift (p, v)⟫_ℝ := by
  have hv : (p, (v : F)) ∈ d.moving.graph.source := v.property
  rw [d.source_eq] at hv
  rw [d.distance_laplacian, d.distance_time_derivative hv.1 hv.2]
  ring

end RicciFlow.Geometry.Metric.Family
