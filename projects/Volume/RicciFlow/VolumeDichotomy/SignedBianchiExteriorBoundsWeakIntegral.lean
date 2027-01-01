/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationWeakBound
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsTestJets

/-! # The actual unoriented canonical tensor integral from physical test jets -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Global genuine tensors with local principal norms satisfy exactly the
canonical weak Bianchi scale. There is no global normal or axis in the API;
the gap identification and test bounds can be supplied by local germs. -/
theorem bianchi_global_canonical_integral_of_physical_test_bounds
    (g : SmoothRiemannianMetric I M) (f a w : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (C : Tensor0SField (I := I) (M := M) ∞ 2)
    (Z : SmoothTangentField (I := I) (M := M)) (c : M → ℝ)
    (ha : HasCompactSupport (a : M → ℝ)) (hapos : ∀ x, 0 ≤ a x)
    (hCf : ∀ x, a x ≠ 0 → C x ![gradFun g f x, Z x] = 0)
    (hgap : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (2 * normSq0S g x 2 (C x)) = c x)
    (K₀ K₁ : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hZ : ∀ x ∈ tsupport (a : M → ℝ),
      Real.sqrt (g.inner x (Z x) (Z x)) ≤ K₀ * Real.sqrt (normGradSqFun g w x))
    (hDZ : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normSq0S g x 2
      (metricNabla0S g (partialEval0SField (metricTensorField g) Z) x)) ≤ K₁) :
    |∫ x, a x * gaussianWeight (f : M → ℝ) T x * covDiv0SField g C x ![Z x]
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      (K₀ + K₁) * ∫ x, gaussianWeight (f : M → ℝ) T x * c x *
        (a x + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let G := gaussianWeight (f : M → ℝ) T
  let L := partialEval0SField (metricTensorField g) Z
  let N := metricNabla0S g L
  let ψ := fun x => a x + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x)
  let F := fun x => G x * Real.sqrt (normSq0S g x 2 (C x)) *
    (|a x| * Real.sqrt (normSq0S g x 2 (N x)) +
      Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (Z x) (Z x)))
  have hzero (x : M) (hx : x ∉ tsupport (a : M → ℝ)) : a x = 0 ∧ normGradSqFun g a x = 0 := by
    refine ⟨image_eq_zero_of_notMem_tsupport hx,?_⟩
    have hg : gradFun g a x = 0 := by
      by_contra hne
      exact hx (support_gradFun_subset g (a : M → ℝ) hne)
    change g.inner x (gradFun g a x) (gradFun g a x) = 0
    rw [hg]
    simp only [map_zero]
  have hψ : Continuous ψ := a.contMDiff.continuous.add
    ((normGradSqFun_continuous g a.contMDiff).sqrt.mul
      (normGradSqFun_continuous g w.contMDiff).sqrt)
  have hraw : Continuous (fun x => G x * Real.sqrt (2 * normSq0S g x 2 (C x)) * ψ x) :=
    ((gaussianSmoothWeight f T).contMDiff.continuous.mul
      (continuous_const.mul (inner0S_contMDiff g C C).continuous).sqrt).mul hψ
  have hs : Function.support (fun x => G x * Real.sqrt (2 * normSq0S g x 2 (C x)) * ψ x) ⊆
      tsupport (a : M → ℝ) := by
    intro x hx
    by_contra hxa
    obtain ⟨hax,hga⟩ := hzero x hxa
    apply hx
    simp only [ψ,hax,hga,Real.sqrt_zero,zero_mul,zero_add,mul_zero]
  have hrawi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hraw
    (HasCompactSupport.of_support_subset_isCompact ha hs)
  have hψi : Integrable (fun x => G x * c x * ψ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply hrawi.congr
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport (a : M → ℝ)
    · rw [hgap x hx]
    · obtain ⟨hax,hga⟩ := hzero x hx
      simp only [ψ,hax,hga,Real.sqrt_zero,zero_mul,zero_add,mul_zero]
  have hpoint (x : M) : F x ≤ (K₀ + K₁) * (G x * c x * ψ x) := by
    by_cases hx : x ∈ tsupport (a : M → ℝ)
    · have hcn : 0 ≤ c x := by rw [← hgap x hx]; positivity
      have hc : Real.sqrt (normSq0S g x 2 (C x)) ≤ c x := by
        rw [← hgap x hx]
        apply Real.sqrt_le_sqrt
        nlinarith only [normSq0S_nonneg g x 2 (C x)]
      have hφ : |a x| * Real.sqrt (normSq0S g x 2 (N x)) +
          Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (Z x) (Z x)) ≤
          (K₀ + K₁) * ψ x := by
        have h₀ := mul_le_mul_of_nonneg_left (hDZ x hx) (hapos x)
        have h₁ := mul_le_mul_of_nonneg_left (hZ x hx) (Real.sqrt_nonneg (normGradSqFun g a x))
        rw [abs_of_nonneg (hapos x)]
        dsimp only [ψ]
        have h₂ := mul_nonneg hK₀ (hapos x)
        have h₃ := mul_nonneg hK₁
          (mul_nonneg (Real.sqrt_nonneg (normGradSqFun g a x))
            (Real.sqrt_nonneg (normGradSqFun g w x)))
        nlinarith only [h₀,h₁,h₂,h₃]
      have hg : 0 ≤ G x := (Real.exp_pos _).le
      have hp := mul_le_mul hc hφ (by positivity) hcn
      have hh := mul_le_mul_of_nonneg_left hp hg
      dsimp only [F]
      nlinarith only [hh]
    · obtain ⟨hax,hga⟩ := hzero x hx
      simp only [F,ψ,hax,hga,abs_zero,zero_mul,Real.sqrt_zero,zero_add,mul_zero,le_refl]
  have hi := axial_mixed_global_lower_gaussian_bound g f a T C Z ha hCf
  have hm := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => by
      change 0 ≤ F x
      have hg : 0 ≤ G x := (Real.exp_pos _).le
      exact mul_nonneg (mul_nonneg hg (Real.sqrt_nonneg _)) (by positivity)))
    (hψi.const_mul (K₀ + K₁)) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hm
  exact hi.trans hm

end RicciFlow.VolumeDichotomy
