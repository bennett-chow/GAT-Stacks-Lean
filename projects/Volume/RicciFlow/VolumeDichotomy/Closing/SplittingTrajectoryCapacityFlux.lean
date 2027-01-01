/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryUniformCapacity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The exact transition-shell cost of a smoothed capacity cutoff

The gradient of the constructed smooth cutoff remains supported in the original
seed transition region. Its L¹ cost is linear in that region's measure; no
square-root loss or full regular-locus mass assumption is used.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
/-- Positive-radius precompactness gives the required compact PRODUCT support.
Neither the radius cutoff nor the test must be compactly supported separately. -/
theorem splittingTrajectory_radius_test_hasCompactSupport
    {X : Type*} [TopologicalSpace X] (ρ η v : X → ℝ) (r : ℝ) (A : Set X)
    (hzero : ∀ x, ρ x ≤ r → η x = 0) (hv : Function.support v ⊆ A)
    (hcompact : IsCompact (closure ({x | r < ρ x} ∩ A))) :
    HasCompactSupport (fun x => η x * v x) := by
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  change η x * v x ≠ 0 at hx
  have hη : η x ≠ 0 := fun hz => hx (by rw [hz,zero_mul])
  have hvx : v x ≠ 0 := fun hz => hx (by rw [hz,mul_zero])
  exact ⟨lt_of_not_ge (fun hl => hη (hzero x hl)), hv hvx⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact clipping preserves the original shell even after smooth approximation. -/
theorem splittingTrajectory_capacity_gradient_zero_off_shell
    (g : SmoothRiemannianMetric I M) (f χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hrange : ∀ x, χ x ∈ Icc 0 1)
    (hzero : ∀ x, f x ≤ 0 → χ x = 0) (hone : ∀ x, 1 ≤ f x → χ x = 1)
    {x : M} (hx : x ∉ {y | 0 < f y ∧ f y < 1}) : gradientFun g χ x = 0 := by
  by_cases hlow : f x ≤ 0
  · apply gradientFun_eq_zero_of_isLocalMin g _ (hχ.mdifferentiable (by simp) x)
    exact Eventually.of_forall (fun y => by rw [hzero x hlow]; exact (hrange y).1)
  · have hhigh : 1 ≤ f x := by
      by_contra hn
      exact hx ⟨lt_of_not_ge hlow, lt_of_not_ge hn⟩
    apply gradientFun_eq_zero_of_isLocalMax g _ (hχ.mdifferentiable (by simp) x)
    exact Eventually.of_forall (fun y => by rw [hone x hhigh]; exact (hrange y).2)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient integral is bounded by the mass of the original shell,
with a linear capacity cost. Only the original outer localization must have finite measure. -/
theorem splittingTrajectory_capacity_gradient_integral_le_of_finite_localization
    (g : SmoothRiemannianMetric I M) (f χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hrange : ∀ x, χ x ∈ Icc 0 1)
    (hzero : ∀ x, f x ≤ 0 → χ x = 0) (hone : ∀ x, 1 ≤ f x → χ x = 1)
    (ν : Measure M) {K : Set M} (hK : MeasurableSet K) (hfin : ν K < ⊤)
    {A : ℝ} (hgrad : ∀ x, Real.sqrt (normGradSqFun g χ x) ≤ A) :
    (∫ x in K, Real.sqrt (normGradSqFun g χ x) ∂ν) ≤
      A * ν.real (K ∩ {x | 0 < f x ∧ f x < 1}) := by
  let S := {x | 0 < f x ∧ f x < 1}
  have hrestrict : (∫ x in K, Real.sqrt (normGradSqFun g χ x) ∂ν) =
      ∫ x in K ∩ S, Real.sqrt (normGradSqFun g χ x) ∂ν := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK inter_subset_left
    intro x hx
    have hxS : x ∉ S := fun h => hx.2 ⟨hx.1,h⟩
    have hz := splittingTrajectory_capacity_gradient_zero_off_shell g f χ hχ hrange
      hzero hone hxS
    change Real.sqrt (g.inner x (gradientFun g χ x) (gradientFun g χ x)) = 0
    rw [hz]
    simp
  rw [hrestrict]
  have hbound := norm_setIntegral_le_of_norm_le_const
    (f := fun x => Real.sqrt (normGradSqFun g χ x)) (C := A)
    (lt_of_le_of_lt (measure_mono inter_subset_left) hfin)
    (fun x (_hx : x ∈ K ∩ S) => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hgrad x)
  have hnonneg : 0 ≤ ∫ x in K ∩ S, Real.sqrt (normGradSqFun g χ x) ∂ν :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound

/-- The actual gradient integral is bounded by the mass of the original shell,
with a linear capacity cost. The measure may be any finite kernel restriction. -/
theorem splittingTrajectory_capacity_gradient_integral_le
    (g : SmoothRiemannianMetric I M) (f χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hrange : ∀ x, χ x ∈ Icc 0 1)
    (hzero : ∀ x, f x ≤ 0 → χ x = 0) (hone : ∀ x, 1 ≤ f x → χ x = 1)
    (ν : Measure M) [IsFiniteMeasure ν] {K : Set M} (hK : MeasurableSet K)
    {A : ℝ} (hgrad : ∀ x, Real.sqrt (normGradSqFun g χ x) ≤ A) :
    (∫ x in K, Real.sqrt (normGradSqFun g χ x) ∂ν) ≤
      A * ν.real (K ∩ {x | 0 < f x ∧ f x < 1}) := by
  exact splittingTrajectory_capacity_gradient_integral_le_of_finite_localization
    g f χ hχ hrange hzero hone ν hK (measure_lt_top ν K) hgrad

end RicciFlow.VolumeDichotomy.Closing
