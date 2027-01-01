import Continuation.SignatureRadialSmooth.SpatialSmooth

/-! Unconditional center flatness and radial parallelism of the original spatial section. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- The original spatial radial extension has zero covariant derivative at its center. -/
theorem radialTransportSection_leviCivita_center
    (g : SmoothRiemannianMetric I M) (p : M) (η X : TangentSpace I p) :
    LeviCivita g (radialTransportSection g p η) p X = 0 :=
  radialTransportSection_nabla_center_zero g p η X
    ((radialTransportSection_contMDiffAt_center g p η).mdifferentiableAt (by simp))

/-- The original spatial section restricts to a parallel section on every small radial ray. -/
theorem radialTransportSection_covDerivAlong_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) {X : TangentSpace I p}
    (hX : @norm E _ X < radialRadius g p) (η : TangentSpace I p) :
    ∀ t ∈ Ioo (-1 : ℝ) 1,
      covDerivAlong g (fun s : ℝ => expMap g p (s • X))
        (fun s : ℝ => radialTransportSection g p η (expMap g p (s • X))) t = 0 := by
  intro t ht
  have heq : (fun s : ℝ => radialTransportSection g p η (expMap g p (s • X))) =ᶠ[𝓝 t]
      radialParallelTransportSection g p hX η := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact radialTransportSection_pullback_eq g p η hX hs
  rw [covDerivAlong_congr_of_eventuallyEq g (fun s : ℝ => expMap g p (s • X)) heq]
  exact radialParallelTransportSection_covDerivAlong g p hX η
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

end DifferentialGeometry.Geometry.Riemannian.Variation
