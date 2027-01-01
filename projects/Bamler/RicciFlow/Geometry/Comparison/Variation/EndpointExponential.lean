/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.EndpointField
import RicciFlow.Geometry.Exponential.Complete

/-!
# Actual simultaneous exponential endpoint variations

Completeness supplies the jointly smooth canonical exponential. Parameter rays
are actual geodesics, and their velocities are the prescribed weighted fields.
This constructs the path family, not yet the distance-energy barrier.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology ContDiff Bundle
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {n : ℕ}
variable [FiniteDimensional ℝ E]
open Exponential Geodesic

/-- The actual simultaneous exponential path family with the source endpoint weights. -/
def endpointExpVariation (g : SmoothRiemannianMetric I M)
    (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (u v : Fin (n + 1) → ℝ) (r : ℝ) : M :=
  expMap g (γ r) (endpointInterpolationField L e u v r)

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem endpointExpVariation_contMDiff
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (he : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, e i r⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ) I ∞
      (fun p : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
        endpointExpVariation g L e p.1.1 p.1.2 p.2) :=
  (expMap_contMDiff_of_complete g hg).comp (endpointInterpolationField_contMDiff L e hγ he)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
@[simp] theorem endpointExpVariation_central
    (g : SmoothRiemannianMetric I M)
    (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r)) (r : ℝ) :
    endpointExpVariation g L e 0 0 r = γ r := by
  unfold endpointExpVariation
  rw [endpointInterpolationField_zero]
  exact expMap_zero g (γ r)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem endpointExpVariation_endpoints
    (g : SmoothRiemannianMetric I M)
    {L : ℝ} (hL : L ≠ 0) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r)) (u v : Fin (n + 1) → ℝ) :
    endpointExpVariation g L e u v 0 =
        expMap g (γ 0) (∑ i, u i • e i 0) ∧
      endpointExpVariation g L e u v L =
        expMap g (γ L) (∑ i, v i • e i L) := by
  simp [endpointExpVariation, endpointInterpolationField_terminal hL]

/-- Every parameter ray is the actual radial geodesic with the prescribed variation field. -/
theorem endpointExpVariation_ray
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (u v : Fin (n + 1) → ℝ) (r : ℝ) :
    IsGeodesic g (fun s : ℝ => endpointExpVariation g L e (s • u) (s • v) r) ∧
      (mfderiv 𝓘(ℝ, ℝ) I
        (fun s : ℝ => endpointExpVariation g L e (s • u) (s • v) r) 0 (1 : ℝ) : E) =
        (endpointInterpolationField L e u v r : E) := by
  have heq : (fun s : ℝ => endpointExpVariation g L e (s • u) (s • v) r) =
      (fun s : ℝ => expMap g (γ r)
        (s • endpointInterpolationField L e u v r)) := by
    ext s
    simp only [endpointExpVariation, endpointInterpolationField_smul]
  rw [heq]
  exact expMap_radial_of_complete g hg (γ r) (endpointInterpolationField L e u v r)

end DifferentialGeometry.Geometry.Riemannian.Variation
