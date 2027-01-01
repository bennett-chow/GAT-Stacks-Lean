/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity
import DifferentialGeometry.Geometry.Metric.Completeness
/-!
# Smoothness and radial geodesics of the canonical complete exponential

The auxiliary metric norm and emetric-space instances are installed internally.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set
open scoped Bundle Topology ContDiff
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open Geodesic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem complete_exp_laws
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) :
    ContMDiff I.tangent I ∞ (fun q : TangentBundle I M => expMap g q.proj q.snd) ∧
      ∀ (p : M) (v : TangentSpace I p),
        IsGeodesic g (fun s : ℝ => expMap g p (s • v)) ∧
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => expMap g p (s • v)) 0 (1 : ℝ) : E) = (v : E) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun p : M => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  have hc : IsMetricNorm g := fun p v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g p v
  constructor
  · simpa only [expMap_eq_expMapIntrinsic g hc] using intrinsicExp_smooth g hc
  · intro p v
    have heq : (fun s : ℝ => expMap g p (s • v)) = intrinsicGeodesic g hc p v := by
      ext s
      rw [expMap_eq_expMapIntrinsic g hc]
      exact intrinsicGeodesic_smul g hc p v s
    rw [heq]
    exact ⟨intrinsicGeodesic_isGeodesic g hc p v, intrinsicGeodesic_mfderiv_zero g hc p v⟩

/-- The canonical exponential is jointly smooth on the entire tangent bundle
of a complete metric. -/
theorem expMap_contMDiff_of_complete
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) :
    ContMDiff I.tangent I ∞ (fun q : TangentBundle I M => expMap g q.proj q.snd) :=
  (complete_exp_laws g hg).1

/-- Canonical exponential rays are geodesics with their actual prescribed initial velocities. -/
theorem expMap_radial_of_complete
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (v : TangentSpace I p) :
    IsGeodesic g (fun s : ℝ => expMap g p (s • v)) ∧
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => expMap g p (s • v)) 0 (1 : ℝ) : E) = (v : E) :=
  (complete_exp_laws g hg).2 p v

end DifferentialGeometry.Geometry.Riemannian.Exponential
