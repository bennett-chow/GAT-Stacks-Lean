/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.Complete
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Bundle.TangentSpace

/-!
# The actual Hessian from canonical exponential rays
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set
open scoped Topology ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Second derivatives along actual canonical exponential rays compute the Hessian. -/
theorem hessFun_eq_secondDeriv_expMap
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {p : M} (hp : p ∈ U)
    (v : TangentSpace I p) :
    hessFun g f p v v =
      deriv (deriv (fun s : ℝ => f (expMap g p (s • v)))) 0 := by
  let vv : E := v
  have hvv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => s • vv) := by
    apply ContDiff.contMDiff
    exact contDiff_id.smul contDiff_const
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => expMap g p (s • v)) :=
    (expMap_contMDiff_of_complete g hg).comp ((contMDiff_tangentFiber p).comp hvv)
  obtain ⟨hgeo, hv⟩ := expMap_radial_of_complete g hg p v
  have h := deriv2_comp_geo_on g hU hf hs hgeo
    (t := 0) (by simpa only [zero_smul, expMap_zero] using hp)
  change deriv (deriv (fun s : ℝ => f (expMap g p (s • v)))) 0 = _ at h
  have hz : expMap g p ((0 : ℝ) • v) = p := by rw [zero_smul, expMap_zero]
  change deriv (deriv (fun s : ℝ => f (expMap g p (s • v)))) 0 =
    (hessFun g f (expMap g p ((0 : ℝ) • v)) :
      E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => expMap g p (s • v)) 0 (1 : ℝ) : E)
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => expMap g p (s • v)) 0 (1 : ℝ) : E) at h
  erw [hz, hv] at h
  exact h.symm

end DifferentialGeometry.Geometry.Operator
