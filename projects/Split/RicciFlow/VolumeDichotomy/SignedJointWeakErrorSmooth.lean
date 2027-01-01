/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorEnvelopes

/-! # Smooth correction gradients give honest compact control envelopes -/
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
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- The physical gradient norm of any globally smooth correction is globally
measurable. This applies directly to each positive-epsilon regularized correction,
without identifying an arbitrary pointwise local axial-energy witness with it. -/
theorem joint_smooth_correction_gradient_measurable
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Measurable (fun x => Real.sqrt (normGradSqFun g U x)) :=
  (normGradSqFun_continuous g U.contMDiff).sqrt.measurable

/-- A concrete polynomial control envelope in actual global joint fields,
the intrinsic lower gap, the physical smooth correction gradient and |grad m|
is integrable. No regularity of a chosen local axial energy X is assumed.
The constants may be instantiated after pointwise elimination of X. -/
theorem joint_smooth_correction_control_integrable {K : Set M} {k : ℝ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (D : SignedJointDivergenceData g f K k) (m U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T A B : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) (hmK : tsupport (m : M → ℝ) ⊆ K) :
    let c := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 -
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1
    let X := fun x => Real.sqrt (normGradSqFun g U x)
    Integrable (fun x => gaussianWeight (f : M → ℝ) T x *
      (|m x| * (A * (1 + |D.om x| + |D.b x| + (D.b x) ^ 2 + c x + X x +
          normGradSqFun g U x)) +
        Real.sqrt (normGradSqFun g m x) *
          (B * (X x + c x * Real.sqrt (normGradSqFun g D.w x) + |D.om x|))))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
  intro c X
  have hU := normGradSqFun_continuous g U.contMDiff
  have hw := normGradSqFun_continuous g D.w.contMDiff
  have hb := D.b.contMDiff.continuous
  have hom := D.om.contMDiff.continuous
  apply joint_weak_envelope_integrable g f m T hm
  · intro x hx
    have hc : ContinuousAt c x := joint_intrinsic_lower_gap_continuousAt D x (hmK hx)
    exact continuousAt_const.mul
      ((((((continuousAt_const.add hom.continuousAt.abs).add hb.continuousAt.abs).add
        (hb.continuousAt.pow 2)).add hc).add hU.continuousAt.sqrt).add hU.continuousAt)
  · intro x hx
    have hc : ContinuousAt c x := joint_intrinsic_lower_gap_continuousAt D x (hmK hx)
    exact continuousAt_const.mul
      ((hU.continuousAt.sqrt.add (hc.mul hw.continuousAt.sqrt)).add hom.continuousAt.abs)

end RicciFlow.VolumeDichotomy
