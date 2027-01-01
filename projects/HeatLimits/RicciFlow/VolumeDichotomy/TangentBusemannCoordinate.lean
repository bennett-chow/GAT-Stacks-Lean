/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LineCoordinateBusemann
import RicciFlow.VolumeDichotomy.MetricProductLine
import RicciFlow.VolumeDichotomy.TangentMetricLine

/-! # Identify the actual native product coordinate with its intrinsic Busemann function -/
noncomputable section
open Bundle Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace RiemannianSliceRealization
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The real coordinate in a genuine global metric product is minus the actual
intrinsic Busemann function of its positive translated line. -/
theorem busemann_eq_neg_of_product_identification
    {X : Type u} [MetricSpace X] (R : RiemannianSliceRealization (I := I) X)
    [ConnectedSpace R.model.M]
    [RiemannianBundle (fun x : R.model.M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x)]
    [PseudoEMetricSpace R.model.M] [IsRiemannianManifold I R.model.M]
    (hmetric : IsMetricNorm R.model.metric)
    {Y : Type*} [MetricSpace Y] (Φ : WithLp 2 (Y × ℝ) ≃ᵢ X) (y₀ : Y) :
    ∀ x : R.model.M,
      busemann (I := I) (fun r => R.identify.symm (Φ (WithLp.toLp 2 (y₀,r)))) x =
        -((Φ.symm (R.identify x)).ofLp.2) := by
  let γ : ℝ → X := fun r => Φ (WithLp.toLp 2 (y₀,r))
  have hiso : Isometry γ := Φ.isometry.comp (withLp_prod_line_isometry y₀)
  have hline : ∀ s t, edist (γ s) (γ t) = ENNReal.ofReal |s-t| := by
    intro s t
    rw [hiso.edist_eq,edist_dist,Real.dist_eq]
  have hγ := R.metricLine_isMinimizingLine hmetric γ hline
  apply busemann_eq_neg_of_line_coordinate_pythagorean hγ.positive_ray
    (fun x : R.model.M => (Φ.symm (R.identify x)).ofLp.2)
  intro x
  let p := Φ.symm (R.identify x)
  refine ⟨dist y₀ p.ofLp.1, ?_⟩
  intro n
  have hd : (riemannianEDist I (R.identify.symm (γ (n:ℝ))) x).toReal =
      dist (WithLp.toLp 2 (y₀,(n:ℝ))) p := by
    rw [← riemannianEDistOf_eq_riemannianEDist R.model.metric hmetric, ← R.edist_eq,
      R.identify.apply_symm_apply]
    change (edist (Φ (WithLp.toLp 2 (y₀,(n:ℝ)))) (R.identify x)).toReal = _
    rw [← Φ.apply_symm_apply (R.identify x),Φ.isometry.edist_eq,← dist_edist]
  rw [hd]
  have hp := withLp_prod_dist_sq (WithLp.toLp 2 (y₀,(n:ℝ))) p
  change dist (WithLp.toLp 2 (y₀,(n:ℝ))) p ^ 2 =
    dist y₀ p.ofLp.1 ^ 2 + dist (n:ℝ) p.ofLp.2 ^ 2 at hp
  simpa only [Real.dist_eq,sq_abs] using hp
end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
