/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentBusemannGradient
import RicciFlow.VolumeDichotomy.SpecifiedBusemannFactor

/-! # Intrinsic geometry of the actual coordinate without bundle setup inputs -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace RiemannianSliceRealization
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A complete connected realized Ricci-nonnegative product slice has a true
smooth harmonic unit canonical coordinate. All metric and bundle instances
are constructed from the actual realized metric inside the proof. -/
theorem productCoordinate_geometry
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    (R : RiemannianSliceRealization (I := I) X) [ConnectedSpace R.model.M]
    (hd : 2 < Module.finrank ℝ E) (hRic : RicciBoundedBelow R.model.metric 0)
    {Y : Type v} [MetricSpace Y] (L : WithLp 2 (Y × ℝ) ≃ᵢ X) (y₀ : Y) :
    let c : R.model.M → ℝ := fun x => (L.symm (R.identify x)).ofLp.2
    ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧
      (∀ x, laplacian (LeviCivita R.model.metric) R.model.metric c x = 0) ∧
      ∀ x, normGradSqFun R.model.metric c x = 1 := by
  let g := R.model.metric
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsManifold I 1 R.model.M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace R.model.M := Manifold.metrizableSpace I R.model.M
  let : T3Space R.model.M := inferInstance
  let : RiemannianBundle (fun x : R.model.M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace R.model.M := EMetricSpace.ofRiemannianMetric I R.model.M
  let : PseudoEMetricSpace R.model.M :=
    (EMetricSpace.ofRiemannianMetric I R.model.M).toPseudoEMetricSpace
  let : MetricSpace R.model.M := EMetricSpace.toMetricSpace (fun x y => by
    change riemannianEDistOf g x y ≠ (⊤ : ENNReal)
    rw [← R.edist_eq]
    exact edist_ne_top _ _)
  let : PseudoEMetricSpace R.model.M :=
    (inferInstance : MetricSpace R.model.M).toEMetricSpace.toPseudoEMetricSpace
  let : IsRiemannianManifold I R.model.M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace R.model.M := R.riemannianMetricComplete.complete
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have h := R.product_coordinate_smooth_harmonic_unit_parallel hnorm hd hRic L y₀
  refine ⟨h.1, h.2.1, ?_⟩
  simpa only [normGradSqFun_def, gradient_eq_gradFun] using h.2.2.1
end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
