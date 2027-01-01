/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicInjectivity
import Mathlib.Analysis.Calculus.MeanValue

/-! # Euclidean displacement bounds for actual complete model geodesics -/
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
/-- A global half-to-double metric comparison bounds actual complete geodesic
coordinate displacement by twice the initial coordinate speed times elapsed time. -/
theorem norm_expMap_smul_sub_le_of_model_metric_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete g)
    (hbound : ∀ x v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner x v v ∧ g.inner x v v ≤ 2 * ‖v‖ ^ 2)
    (p v : E) (t : ℝ) :
    ‖expMap g p (t • v) - p‖ ≤ 2 * ‖v‖ * |t| := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let _ : PseudoEMetricSpace E := metricSpace.toPseudoEMetricSpace
  let _ : @CompleteSpace E metricSpace.toUniformSpace := hcomplete.complete
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
  let γ := intrinsicGeodesic g hEnorm p (show TangentSpace 𝓘(ℝ, E) p from v)
  have hcd : ContDiff ℝ 1 γ :=
    contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn g hEnorm p v))
  have hd : Differentiable ℝ γ := hcd.differentiable (by norm_num)
  have hb (s : ℝ) : ‖deriv γ s‖ ≤ 2 * ‖v‖ := by
    have hspeed := intrinsicGeodesic_speedSq_eq g hEnorm p v s
    have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1 = deriv γ s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    change g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1) = g.inner p v v at hspeed
    rw [hvel] at hspeed
    have hlo := (hbound (γ s) (deriv γ s)).1
    have hhi := (hbound p v).2
    rw [hspeed] at hlo
    nlinarith [norm_nonneg (deriv γ s), norm_nonneg v]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hd s) (fun s _ => hb s) (mem_univ 0) (mem_univ t)
  have hzero : γ 0 = p := intrinsicGeodesic_zero g hEnorm p v
  have hend : expMap g p (t • v) = γ t := by
    rw [expMap_eq_expMapIntrinsic g hEnorm p]
    exact intrinsicGeodesic_smul g hEnorm p v t
  rw [hend]
  simpa only [hzero, sub_zero, Real.norm_eq_abs] using h

end RicciFlow.Geometry.Exponential
