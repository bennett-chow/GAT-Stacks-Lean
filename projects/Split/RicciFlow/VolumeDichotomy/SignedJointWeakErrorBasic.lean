/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointDivergenceDensity

/-! # Compact weak-control envelopes need regularity only on the test support -/
noncomputable section
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Both multiplier factors vanish off its closed support. This includes the
true physical gradient, rather than merely the pointwise value of the test. -/
theorem joint_weak_test_zero_off_support
    (g : SmoothRiemannianMetric I M) (m : C^∞⟮I, M; ℝ⟯) (x : M)
    (hx : x ∉ tsupport (m : M → ℝ)) : m x = 0 ∧ normGradSqFun g m x = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hx,?_⟩
  have hg : gradFun g m x = 0 := by
    by_contra hne
    exact hx (support_gradFun_subset g (m : M → ℝ) hne)
  change g.inner x (gradFun g m x) (gradFun g m x) = 0
  rw [hg]
  simp only [map_zero]

omit [SigmaCompactSpace M] in
/-- A weak-control envelope is globally continuous with compact support when
its coefficient functions are continuous only at points of tsupport m.
There is no global measurability assumption on the unlocalized coefficients. -/
theorem joint_weak_envelope_continuous_compact
    (g : SmoothRiemannianMetric I M) (f m : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) (Φ Ψ : M → ℝ)
    (hΦ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Φ x)
    (hΨ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Ψ x) :
    let e := fun x => gaussianWeight (f : M → ℝ) T x *
      (|m x| * Φ x + Real.sqrt (normGradSqFun g m x) * Ψ x)
    Continuous e ∧ HasCompactSupport e := by
  intro e
  have hout (x : M) (hx : x ∉ tsupport (m : M → ℝ)) : e x = 0 := by
    obtain ⟨hmx,hgm⟩ := joint_weak_test_zero_off_support g m x hx
    simp only [e,hmx,hgm,abs_zero,zero_mul,Real.sqrt_zero,zero_add,mul_zero]
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (m : M → ℝ)
    · exact (gaussianSmoothWeight f T).contMDiff.continuous.continuousAt.mul
        ((m.contMDiff.continuous.continuousAt.abs.mul (hΦ x hx)).add
          ((normGradSqFun_continuous g m.contMDiff).continuousAt.sqrt.mul (hΨ x hx)))
    · have hz : e =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (m : M → ℝ)).isOpen_compl.mem_nhds hx] with y hy
        exact hout y hy
      exact continuousAt_const.congr_of_eventuallyEq hz
  · apply HasCompactSupport.of_support_subset_isCompact hm
    intro x hx
    by_contra hxm
    exact hx (hout x hxm)

/-- The actual weak-control envelope is integrable. Local smooth or continuous
representatives on the closed test support suffice for integral_mono. -/
theorem joint_weak_envelope_integrable
    (g : SmoothRiemannianMetric I M) (f m : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) (Φ Ψ : M → ℝ)
    (hΦ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Φ x)
    (hΨ : ∀ x ∈ tsupport (m : M → ℝ), ContinuousAt Ψ x) :
    Integrable (fun x => gaussianWeight (f : M → ℝ) T x *
      (|m x| * Φ x + Real.sqrt (normGradSqFun g m x) * Ψ x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  obtain ⟨hc,hs⟩ := joint_weak_envelope_continuous_compact g f m T hm Φ Ψ hΦ hΨ
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc hs

end RicciFlow.VolumeDichotomy
