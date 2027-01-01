/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentBusemannCoordinate
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Smooth harmonic unit parallel geometry of the actual product coordinate -/
noncomputable section
open Bundle Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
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
/-- The genuine metric-product coordinate on a complete Ricci-nonnegative
realized slice is smooth, harmonic, has unit gradient, and has parallel gradient.
Every operator here is the actual intrinsic operator of the realized metric. -/
theorem product_coordinate_smooth_harmonic_unit_parallel
    {X : Type u} [MetricSpace X] (R : RiemannianSliceRealization (I := I) X)
    [ConnectedSpace R.model.M]
    [RiemannianBundle (fun x : R.model.M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x)]
    [PseudoEMetricSpace R.model.M] [IsRiemannianManifold I R.model.M]
    [CompleteSpace R.model.M]
    (hmetric : IsMetricNorm R.model.metric) (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow R.model.metric 0)
    {Y : Type*} [MetricSpace Y] (Φ : WithLp 2 (Y × ℝ) ≃ᵢ X) (y₀ : Y) :
    let c : R.model.M → ℝ := fun x => (Φ.symm (R.identify x)).ofLp.2
    ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧
      (∀ x, laplacian (LeviCivita R.model.metric) R.model.metric c x = 0) ∧
      (∀ x, R.model.metric.inner x (gradientFun R.model.metric c x)
        (gradientFun R.model.metric c x) = 1) ∧
      ∀ x, (LeviCivita R.model.metric).toFun (gradientFun R.model.metric c) x = 0 := by
  intro c
  let γ : ℝ → X := fun r => Φ (WithLp.toLp 2 (y₀,r))
  have hiso : Isometry γ := Φ.isometry.comp (withLp_prod_line_isometry y₀)
  have hline : ∀ s t, edist (γ s) (γ t) = ENNReal.ofReal |s-t| := by
    intro s t
    rw [hiso.edist_eq,edist_dist,Real.dist_eq]
  have hγ := R.metricLine_isMinimizingLine hmetric γ hline
  let B : R.model.M → ℝ := busemann (I := I) (fun r => R.identify.symm (γ r))
  have hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B := hγ.busemann_contMDiff hmetric hd hRic
  have heq := R.busemann_eq_neg_of_product_identification hmetric Φ y₀
  have hceq : c = -B := by
    funext x
    have hx := heq x
    change B x = -c x at hx
    change c x = -B x
    linarith
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c := by rw [hceq]; exact hB.neg
  have hΔB (x : R.model.M) : ΔG R.model.metric ⟨B,hB⟩ x = 0 :=
    hγ.busemann_laplacian_eq_zero hmetric hd hRic x
  have hΔc (x : R.model.M) : ΔG R.model.metric ⟨c,hc⟩ x = 0 := by
    have hm : (⟨c,hc⟩ : C^∞⟮I, R.model.M; ℝ⟯) = ⟨fun y => -B y,hB.neg⟩ := by
      ext y
      exact congrFun hceq y
    rw [hm]
    change ΔG R.model.metric ⟨fun y => -B y,hB.neg⟩ x = 0
    rw [Δ_g_neg R.model.metric hB,hΔB,neg_zero]
  have huc (x : R.model.M) :
      R.model.metric.inner x (gradientFun R.model.metric c x)
        (gradientFun R.model.metric c x) = 1 := by
    have hu := normGradSqFun_busemann_eq_one R.model.metric hmetric hγ.positive_ray x
      (hB.contMDiffAt.mdifferentiableAt (by simp))
    rw [hceq,gradientFun_neg R.model.metric (hB.contMDiffAt.mdifferentiableAt (by simp))]
    simpa only [normGradSqFun_def,gradient_eq_gradFun,map_neg,neg_apply,neg_neg] using hu
  refine ⟨hc,fun x => (laplacian_levi_eq R.model.metric hc x).trans (hΔc x),huc,?_⟩
  intro x
  apply covariantDerivative_gradFun_eq_zero_of_harmonic_of_locally_constant_norm
    R.model.metric hc x (c := 1)
  · exact Filter.Eventually.of_forall (fun y => by
      simpa only [normGradSqFun_def,gradient_eq_gradFun] using huc y)
  · exact Filter.Eventually.of_forall hΔc
  · simpa only [zero_mul] using hRic x (gradFun R.model.metric c x)
end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
