/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorEnvelopes

/-! # Integrating pointwise elimination of local axial-energy witnesses -/
noncomputable section
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The true joint residual, including the differentiated ray test, vanishes
outside tsupport m. No arbitrary extension of a local principal field occurs. -/
theorem joint_residual_zero_off_support {K : Set M} {k : ℝ}
    (D : SignedJointDivergenceData g f K k) (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ)
    (x : M) (hx : x ∉ tsupport (m : M → ℝ)) : signedJointResidualDensity D m T x = 0 := by
  have hmx : m x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hs : tsupport ((m * D.om : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : M → ℝ) ⊆
      tsupport (m : M → ℝ) := by
    change tsupport ((m : M → ℝ) * (D.om : M → ℝ)) ⊆ tsupport (m : M → ℝ)
    exact tsupport_mul_subset_left
  have hg : gradFun g (m * D.om) x = 0 := by
    by_contra hne
    exact hx (hs (support_gradFun_subset g ((m * D.om : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : M → ℝ) hne))
  unfold signedJointResidualDensity axialGlobalRayDensity
  simp only [Pi.mul_apply,hmx,zero_mul]
  rw [hg]
  simp

/-- Local energy witnesses may be eliminated by pointwise algebra BEFORE
integration. Only the resulting genuine global residual and support-local
continuous envelope are integrated. No measurability of an arbitrary selected
local axial-energy function X is assumed or concluded. -/
theorem joint_residual_integral_le_of_local_envelope
    {K : Set M} {k : ℝ} (D : SignedJointDivergenceData g f K k)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) (Φ Ψ : M → ℝ)
    (hΦ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Φ x)
    (hΨ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Ψ x)
    (hpoint : ∀ x ∈ tsupport (m : M → ℝ), signedJointResidualDensity D m T x ≤
      gaussianWeight (f : M → ℝ) T x *
        (|m x| * Φ x + Real.sqrt (normGradSqFun g m x) * Ψ x)) :
    (∫ x, signedJointResidualDensity D m T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)) ≤
      ∫ x, gaussianWeight (f : M → ℝ) T x *
        (|m x| * Φ x + Real.sqrt (normGradSqFun g m x) * Ψ x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  have hr := (signed_joint_integrated_residual D m hm T).1
  have he := joint_weak_envelope_integrable g f m T hm Φ Ψ hΦ hΨ
  apply integral_mono hr he
  intro x
  by_cases hx : x ∈ tsupport (m : M → ℝ)
  · exact hpoint x hx
  · rw [joint_residual_zero_off_support D m T x hx]
    obtain ⟨hmx,hgm⟩ := joint_weak_test_zero_off_support g m x hx
    simp only [hmx,hgm,abs_zero,zero_mul,Real.sqrt_zero,zero_add,mul_zero,le_refl]

/-- The corresponding integrated estimate for the actual source term uses
only the same m,D and the proved actual weak flux integrals. Integrability of
the upper envelope is supplied here, not left as a caller hypothesis. -/
theorem joint_source_integral_le_of_local_envelope
    {K : Set M} {k : ℝ} (D : SignedJointDivergenceData g f K k)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) (Φ Ψ : M → ℝ)
    (hΦ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Φ x)
    (hΨ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Ψ x)
    (hpoint : ∀ x ∈ tsupport (m : M → ℝ), signedJointResidualDensity D m T x ≤
      gaussianWeight (f : M → ℝ) T x *
        (|m x| * Φ x + Real.sqrt (normGradSqFun g m x) * Ψ x)) :
    (∫ x, m x * (4 * g.inner x (gradFun g D.w x) (gradFun g D.b x) - D.om x * D.b x) *
      gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)) ≤
      (∫ x, gaussianWeight (f : M → ℝ) T x *
        (|m x| * Φ x + Real.sqrt (normGradSqFun g m x) * Ψ x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)) +
      |∫ x, axialGlobalRayDensity g f D.rayFlux D.rayRic D.b (m * D.om) T x
        ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| +
      |∫ x, m x * gaussianWeight (f : M → ℝ) T x *
        covDiv0SField g D.lowerTensor x ![D.test x]
        ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| := by
  have hweak := (signed_joint_integrated_residual D m hm T).2
  have hupper := joint_residual_integral_le_of_local_envelope D m T hm Φ Ψ hΦ hΨ hpoint
  have habs := le_abs_self
    ((∫ x, m x * (4 * g.inner x (gradFun g D.w x) (gradFun g D.b x) - D.om x * D.b x) *
      gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)) -
      ∫ x, signedJointResidualDensity D m T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g))
  linarith only [hweak,hupper,habs]

end RicciFlow.VolumeDichotomy
