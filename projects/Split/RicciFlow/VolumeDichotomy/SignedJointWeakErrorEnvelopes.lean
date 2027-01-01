/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorBasic
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsTestJets

/-! # Integrability of the actual joint weak Bianchi and ray envelopes -/
noncomputable section
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The actual intrinsic lower gap is continuous at every point of the joint
compact atlas. It equals a continuous norm of the SAME global C0 as a germ,
so repeated lower eigenvalues do not require a choice of lower eigenvectors. -/
theorem joint_intrinsic_lower_gap_continuousAt {K : Set M} {k : ℝ}
    (D : SignedJointDivergenceData g f K k) (x : M) (hx : x ∈ K) :
    ContinuousAt (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 -
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1) x := by
  obtain ⟨ν,n,hpr,_,_,hC,_⟩ := D.local_data x hx
  have hw := D.top_eq.filter_mono (nhds_le_nhdsSet hx)
  have hb := D.trace_eq.filter_mono (nhds_le_nhdsSet hx)
  have he : (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 -
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1) =ᶠ[𝓝 x]
      fun y => Real.sqrt (2 * normSq0S g y 2 (D.lowerTensor y)) := by
    filter_upwards [hpr,hC.eventually_nhds,hw,hb] with y hy hyC hyw hyb
    obtain ⟨_,e,ho,h0,h1,hd,hl,_⟩ := hy
    exact (bianchi_global_centered_gap_eq_of_local_principal g D.w D.b D.lowerTensor
      ν n y hyC e ho h0 h1 _ hd hyw hyb hl).symm
  have hc : Continuous (fun y => Real.sqrt (2 * normSq0S g y 2 (D.lowerTensor y))) :=
    (continuous_const.mul (inner0S_contMDiff g D.lowerTensor D.lowerTensor).continuous).sqrt
  exact hc.continuousAt.congr_of_eventuallyEq he

/-- Honest integrability of the actual weak Bianchi control envelope, including
the |grad m| term and the intrinsic lower gap. No global regularity of that
intrinsic gap away from the closed multiplier support is required. -/
theorem joint_weak_bianchi_envelope_integrable {K : Set M} {k : ℝ}
    (D : SignedJointDivergenceData g f K k) (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) (hpos : ∀ x, 0 ≤ m x)
    (hmK : tsupport (m : M → ℝ) ⊆ K) :
    let c := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 -
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1
    Integrable (fun x => gaussianWeight (f : M → ℝ) T x * c x *
      (m x + Real.sqrt (normGradSqFun g m x) * Real.sqrt (normGradSqFun g D.w x)))
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  intro c
  have hc (x : M) (hx : x ∈ tsupport (m : M → ℝ)) : ContinuousAt c x :=
    joint_intrinsic_lower_gap_continuousAt D x (hmK hx)
  have hi := joint_weak_envelope_integrable g f m T hm c
    (fun x => c x * Real.sqrt (normGradSqFun g D.w x)) hc
    (fun x hx => (hc x hx).mul (normGradSqFun_continuous g D.w.contMDiff).continuousAt.sqrt)
  apply hi.congr
  filter_upwards [] with x
  rw [abs_of_nonneg (hpos x)]
  ring

/-- Honest integrability of the actual radial-error control envelope from the
joint signed-ray bound. The sole local requirement is the actual potential
buffer on the closed multiplier support. -/
theorem joint_weak_ray_envelope_integrable {K : Set M} {k : ℝ}
    (D : SignedJointDivergenceData g f K k) (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T C R : ℝ)
    (hm : HasCompactSupport (m : M → ℝ))
    (hf : ∀ x ∈ tsupport (m : M → ℝ), 11 ≤ f x) :
    Integrable (fun x => |(m * D.om) x| *
      (C * signedBandError (f x) + T⁻¹ * (4 * R + 1 / 2)) *
        gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  let Φ := fun x => |D.om x| * (C * signedBandError (f x) + T⁻¹ * (4 * R + 1 / 2))
  have hΦ (x : M) (hx : x ∈ tsupport (m : M → ℝ)) : ContinuousAt Φ x := by
    have hp : 0 < 1 + f x := by linarith [hf x hx]
    have he : ContinuousAt (fun y => signedBandError (f y)) x :=
      ((continuousAt_const.add f.contMDiff.continuous.continuousAt).sqrt).inv₀
        (Real.sqrt_pos.mpr hp).ne'
    exact D.om.contMDiff.continuous.continuousAt.abs.mul
      ((continuousAt_const.mul he).add continuousAt_const)
  have hi := joint_weak_envelope_integrable g f m T hm Φ (fun _ => 0) hΦ
    (fun _ _ => continuousAt_const)
  apply hi.congr
  filter_upwards [] with x
  simp only [Pi.mul_apply,ContMDiffMap.coe_mul,abs_mul,mul_zero,add_zero,Φ]
  ring

end RicciFlow.VolumeDichotomy
