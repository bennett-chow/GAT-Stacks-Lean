/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicInjectivity
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity

/-! # Joint smoothness of actual complete model exponentials -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual exponential of a complete smooth model metric is jointly smooth
in its initial point and velocity, in the fixed model coordinates. -/
theorem contDiff_model_expMap_of_complete
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete g) :
    ContDiff ℝ ∞ (fun z : E × E => expMap g z.1 z.2) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).tangent) ∞
      (fun z : E × E => (TotalSpace.mk' E z.1 z.2 : TangentBundle 𝓘(ℝ, E) E)) := by
    intro z
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_fst, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_snd : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun q : E × E => q.2) z)
  let _ : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let _ : PseudoEMetricSpace E := metricSpace.toPseudoEMetricSpace
  let _ : @CompleteSpace E metricSpace.toUniformSpace := hcomplete.complete
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
  have h := (intrinsicExp_smooth g hEnorm).comp hv
  have heq : (fun z : E × E => expMap g z.1 z.2) =
      (fun z : E × E => expMapIntrinsic g hEnorm z.1 z.2) := by
    funext z
    exact congrFun (expMap_eq_expMapIntrinsic g hEnorm z.1) z.2
  rw [heq]
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.mp h

end RicciFlow.Geometry.Exponential
