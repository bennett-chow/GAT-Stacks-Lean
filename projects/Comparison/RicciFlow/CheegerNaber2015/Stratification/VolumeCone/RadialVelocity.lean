/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.MinimizingInteriorUniqueness
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam

/-! The native gradient of squared base distance on strictly interior radial segments. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]



/-- At every interior time of a nonconstant minimizing radial segment, the
gradient of squared base distance is twice time times the actual velocity. -/
theorem gradFun_sqDist_minJoin (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (o x : M) (hox : o ≠ x) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let γ := minJoin g hg o x
    gradFun g (fun y => (riemannianEDist I o y).toReal ^ 2) (γ t) =
      (2*t) • mfderiv 𝓘(ℝ, ℝ) I γ t 1 := by
  intro γ
  let v := minimizingVec g hg o x
  let w := t • v
  let z := expMapIntrinsic g hg o w
  let r := fun y : M => (riemannianEDist I o y).toReal
  have hv : v ∈ SegmentDom g hg o := by
    rw [mem_segmentDom, minimizingVec_exp]
    exact minimizingVec_len g hg o x
  have hw : w ∈ SegmentInt g hg o := by
    refine ⟨t⁻¹, (one_lt_inv₀ ht.1).mpr ht.2, ?_⟩
    simpa only [w, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul] using hv
  have hv0 : v ≠ 0 := by
    intro h
    have H := minimizingVec_exp g hg o x
    change expMapIntrinsic g hg o v = x at H
    rw [h, expMapIntrinsic_zero] at H
    exact hox H
  have hw0 : w ≠ 0 := smul_ne_zero ht.1.ne' hv0
  have H := dist_grad_radial g hg hw hw0
  change MDifferentiableAt I 𝓘(ℝ, ℝ) r z ∧ gradientFun g r z =
    (Real.sqrt (g.inner o w w))⁻¹ • (intrinsicVelocityLift g hg o w 1).snd at H
  have hlen : Real.sqrt (g.inner o w w) = r z :=
    mem_segmentDom.mp (segmentInt_subset g hg o hw)
  have hpos : 0 < r z := hlen ▸ Real.sqrt_pos.mpr (g.pos o w hw0)
  have hz : z = γ t := intrinsicGeodesic_smul g hg o v t
  have hfun : intrinsicGeodesic g hg o w = fun a => γ (t*a+0) := by
    funext a
    rw [add_zero, ← intrinsicGeodesic_smul]
    change intrinsicGeodesic g hg o (a • (t • v)) 1 = intrinsicGeodesic g hg o v (t*a)
    rw [smul_smul, mul_comm a t, intrinsicGeodesic_smul]
  have ha := Geometry.Riemannian.curveVelocity_comp_affine (I := I) γ t 0 1
    ((intrinsicGeodesic_contMDiff g hg o v).mdifferentiableAt (by simp))
  have hvel : ((intrinsicVelocityLift g hg o w 1).snd : E) =
      t • (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) := by
    change (Variation.curveVelocity (I := I) (intrinsicGeodesic g hg o w) 1 : E) = _
    rw [hfun]
    change (Variation.curveVelocity (I := I) (fun a => γ (t*a+0)) 1 : E) =
      t • (Variation.curveVelocity (I := I) γ t : E)
    change (Variation.curveVelocity (I := I) (fun a => γ (t*a+0)) 1 : E) =
      t • (Variation.curveVelocity (I := I) γ (t*1+0) : E) at ha
    rw [show t*1+0 = t by ring] at ha
    exact ha
  have hsq : gradFun g (fun y => (riemannianEDist I o y).toReal ^ 2) z =
      (2 : ℝ) • (intrinsicVelocityLift g hg o w 1).snd := by
    change gradientFun g (fun y => r y ^ 2) z = _
    rw [show (fun y => r y ^ 2) = (fun y => r y * r y) from funext fun _ => pow_two _,
      gradientFun_mul_self g H.1, H.2, hlen]
    change (2 * r z) • ((r z)⁻¹ • ((intrinsicVelocityLift g hg o w 1).snd : E)) =
      (2 : ℝ) • ((intrinsicVelocityLift g hg o w 1).snd : E)
    rw [smul_smul, mul_inv_cancel_right₀ hpos.ne']
  rw [← hz, hsq]
  change (2 : ℝ) • ((intrinsicVelocityLift g hg o w 1).snd : E) = _
  rw [hvel]
  exact smul_smul (2 : ℝ) t (show E from mfderiv 𝓘(ℝ, ℝ) I γ t 1)

end DifferentialGeometry
