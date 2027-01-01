/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorComparison
import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior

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
/-- A support-local paid comparison extends to the entire space without any
continuity of the scalar density or any global local-energy witness. -/
theorem joint_weak_error_global_of_support_comparison
    {K band : Set M} {k : ℝ} (D : SignedJointDivergenceData g f K k)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T L : ℝ) (dens budget : M → ℝ)
    (hs : tsupport (m : M → ℝ) ⊆ band) (hb : ∀ x, 0 ≤ budget x)
    (hoff : ∀ x ∈ band, x ∉ tsupport (m : M → ℝ) → dens x ≤ 0)
    (hon : ∀ x ∈ tsupport (m : M → ℝ),
      dens x - m x * (4 * g.inner x (gradFun g D.w x) (gradFun g D.b x) -
        D.om x * D.b x) * gaussianWeight (f : M → ℝ) T x +
        signedJointResidualDensity D m T x +
        L * (gaussianWeight (f : M → ℝ) T x *
          (signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 -
            signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1) *
          (m x + Real.sqrt (normGradSqFun g m x) *
            Real.sqrt (normGradSqFun g D.w x))) ≤ budget x) :
    ∀ x, band.indicator dens x -
      m x * (4 * g.inner x (gradFun g D.w x) (gradFun g D.b x) -
        D.om x * D.b x) * gaussianWeight (f : M → ℝ) T x +
      signedJointResidualDensity D m T x +
      L * (gaussianWeight (f : M → ℝ) T x *
        (signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 -
          signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1) *
        (m x + Real.sqrt (normGradSqFun g m x) *
          Real.sqrt (normGradSqFun g D.w x))) ≤ budget x := by
  intro x
  by_cases hx : x ∈ tsupport (m : M → ℝ)
  · simpa only [Set.indicator_of_mem (hs hx)] using hon x hx
  · obtain ⟨hmx,hgm⟩ := joint_weak_test_zero_off_support g m x hx
    rw [joint_residual_zero_off_support D m T x hx]
    simp only [hmx,hgm,Real.sqrt_zero,zero_mul,mul_zero,add_zero,sub_zero]
    by_cases hband : x ∈ band
    · rw [Set.indicator_of_mem hband]
      exact (hoff x hband hx).trans (hb x)
    · simpa only [Set.indicator_of_notMem hband] using hb x

omit [SigmaCompactSpace M] in
/-- Literal weighted scalar-collar specialization, with the same joint data
and multiplier as the ray and weak Bianchi estimates. -/
theorem joint_scalar_collar_global_of_support_comparison
    {K band : Set M} {k : ℝ} (D : SignedJointDivergenceData g f K k)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T L : ℝ) (ξ η budget : M → ℝ)
    (h J : ℝ → ℝ) (P A α ρ δ ε : ℝ)
    (hs : tsupport (m : M → ℝ) ⊆ band) (hb : ∀ x, 0 ≤ budget x) :
    let G := gaussianWeight (f : M → ℝ) T
    let dens := fun x => ξ x * η x * scalarCollarExteriorDensity g f h J P A α ρ δ ε T x * G x
    let source := fun x => m x * (4 * g.inner x (gradFun g D.w x) (gradFun g D.b x) -
      D.om x * D.b x) * G x
    let lower := fun x => G x *
      (signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 -
        signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1) *
      (m x + Real.sqrt (normGradSqFun g m x) * Real.sqrt (normGradSqFun g D.w x))
    (∀ x ∈ band, x ∉ tsupport (m : M → ℝ) → dens x ≤ 0) →
    (∀ x ∈ tsupport (m : M → ℝ), dens x - source x +
      signedJointResidualDensity D m T x + L * lower x ≤ budget x) →
    ∀ x, band.indicator dens x - source x +
      signedJointResidualDensity D m T x + L * lower x ≤ budget x := by
  intro G dens source lower hoff hpoint
  exact joint_weak_error_global_of_support_comparison D m T L dens budget hs hb hoff hpoint

end RicciFlow.VolumeDichotomy
