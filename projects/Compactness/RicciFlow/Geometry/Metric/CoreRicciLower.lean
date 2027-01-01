/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci
import RicciFlow.Geometry.Metric.CoreBallVolume

/-! # Actual Ricci lower bounds across an isometric open core -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- An actual metric isometry transports a Ricci lower bound to the exact image
set. The tangent vector in the target is arbitrary, not assumed in the image. -/
theorem ricci_lower_on_image_of_pullback_eq
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (Φ : Diffeomorph I J M N ∞) (hmetric : Diffeomorph.pullbackMetricCross G Φ = g)
    {S : Set M} {κ : ℝ} (hRic : ricciBoundedBelowOn g S κ) :
    ricciBoundedBelowOn G (Φ '' S) κ := by
  rintro _ ⟨x, hx, rfl⟩ v
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have he (w : TangentSpace I x) : e w = mfderiv I J Φ x w :=
    congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) => A w)
      (Φ.mfderivToContinuousLinearEquiv_coe (by decide))
  obtain ⟨w, rfl⟩ := e.surjective v
  have hh := hRic x hx w
  rw [← hmetric, Diffeomorph.pullbackMetricCross_inner, ricciTensor_pullbackMetricCross] at hh
  simpa only [he] using hh

set_option backward.isDefEq.respectTransparency false in
/-- The Ricci lower bound on the original source ball transfers to the matching
ambient target ball under an actual isometric open core. -/
theorem ricci_lower_on_core_ball
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    (p : U) {r κ : ℝ}
    (hballs : riemannianBallOf G (Φ p).val r =
      (fun x : U => (Φ x).val) '' {x : U | x.val ∈ riemannianBallOf g p.val r})
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p.val r) κ) :
    ricciBoundedBelowOn G (riemannianBallOf G (Φ p).val r) κ := by
  have hlocal : ricciBoundedBelowOn (g.restrictOpen U)
      {x : U | x.val ∈ riemannianBallOf g p.val r} κ := by
    intro x hx v
    change κ * (g.restrictOpen U).inner x v v ≤ ricciTensor (g.restrictOpen U) x v v
    rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner]
    exact hRic x.val hx v
  have htarget := ricci_lower_on_image_of_pullback_eq (g.restrictOpen U)
    (G.restrictOpen V) Φ hmetric hlocal
  intro z hz v
  rw [hballs] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hh := htarget (Φ x) ⟨x, hx, rfl⟩ v
  change κ * (G.restrictOpen V).inner (Φ x) v v ≤
    ricciTensor (G.restrictOpen V) (Φ x) v v at hh
  rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
    mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner] at hh
  exact hh

end RicciFlow.Geometry.Metric
