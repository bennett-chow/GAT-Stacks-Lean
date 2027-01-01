/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallExteriorGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallHessianGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.NormalizedHessianEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Normed.Ring.ScaleGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientComparison
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientBounds
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientComparison
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Unified quantitative growth estimates for actual local splitting maps.
Source: CN15 published Section 3.2, Claim 1, (3.54). -/
noncomputable section
namespace Real

private theorem one_add_pow_bound {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) :
    (1 + ε) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hs : ε ^ 2 ≤ ε := by nlinarith
    calc
      (1 + ε) ^ (k + 1) = (1 + ε) ^ k * (1 + ε) := pow_succ _ _
      _ ≤ (1 + ((2 : ℝ) ^ k - 1) * ε) * (1 + ε) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ 1 + ((2 : ℝ) ^ (k + 1) - 1) * ε := by
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hs)]

private theorem growth_constant_bounds (k : ℕ) {α ε r : ℝ}
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 1 ≤ r) :
    let C := 1 + (2 : ℝ) ^ k + k + ((k : ℝ) + 2) * α
    0 < C ∧ r ^ (α * ε) ≤ r ^ (C * ε) ∧
      (1 + ε) * r ^ (α * ε) ≤ (1 + C * ε) * r ^ (C * ε) ∧
      (1 + ε) ^ k * r ^ ((k : ℝ) * (α * ε)) ≤
        (1 + C * ε) * r ^ (C * ε) ∧
      (k : ℝ) * ε ^ 2 * r ^ (2 * (α * ε)) ≤ C * ε * r ^ (C * ε) := by
  let C := 1 + (2 : ℝ) ^ k + k + ((k : ℝ) + 2) * α
  change 0 < C ∧ _
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hka : 0 ≤ (k : ℝ) * α := mul_nonneg hk hα
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  have hCk : (k : ℝ) ≤ C := by dsimp [C]; nlinarith
  have hCp : (2 : ℝ) ^ k - 1 ≤ C := by dsimp [C]; nlinarith
  have hCα : α ≤ C := by dsimp [C]; nlinarith
  have hCkα : (k : ℝ) * α ≤ C := by dsimp [C]; nlinarith
  have hC2α : 2 * α ≤ C := by dsimp [C]; nlinarith
  have hr0 : 0 ≤ r := by linarith
  have hp {b : ℝ} (hb : b ≤ C) : r ^ (b * ε) ≤ r ^ (C * ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (mul_le_mul_of_nonneg_right hb hε)
  refine ⟨lt_of_lt_of_le (by norm_num) hC1, hp hCα, ?_, ?_, ?_⟩
  · exact mul_le_mul (by nlinarith) (hp hCα) (Real.rpow_nonneg hr0 _) (by positivity)
  · have he : (1 + ε) ^ k ≤ 1 + C * ε :=
      (one_add_pow_bound hε hε1 k).trans (by nlinarith)
    have hrp : r ^ ((k : ℝ) * (α * ε)) ≤ r ^ (C * ε) := by
      rw [← mul_assoc]
      exact hp hCkα
    exact mul_le_mul he hrp (Real.rpow_nonneg hr0 _) (by positivity)
  · have he : (k : ℝ) * ε ^ 2 ≤ C * ε := by
      have hs : ε ^ 2 ≤ ε := by nlinarith
      exact (mul_le_mul_of_nonneg_left hs hk).trans
        (mul_le_mul_of_nonneg_right hCk hε)
    have hrp : r ^ (2 * (α * ε)) ≤ r ^ (C * ε) := by
      rw [← mul_assoc]
      exact hp hC2α
    exact mul_le_mul he hrp (Real.rpow_nonneg hr0 _) (by positivity)
end Real

namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory Set
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
open Integral.Measure Tensor0SBundle
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- CN's matrix, gradient, exterior-product and invariant Hessian growth bounds
hold with one explicit constant depending only on the dimensions and Ricci parameter. -/
theorem normalization_and_splitting_growth_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a R₀ ρ ε : ℝ}
    (ha : 0 ≤ a) (hRρ : R₀ < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R₀) (-a / R₀ ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf g p ρ))
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : (k : ℝ) * (doublingConstant (Module.finrank ℝ E) a * ε) ≤ 1 / 2)
    (A : ℝ → Matrix (Fin k) (Fin k) ℝ) (hA₂ : A 2 = 1)
    (hAt : ∀ r ∈ Icc (2 : ℝ) R₀, (A r).IsLowerTriangular)
    (hAp : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i, 0 < A r i i)
    (hA : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ b, A r i b * u b y) x)
      (gradFun g (fun y => ∑ b, A r j b * u b y) x) - if i = j then 1 else 0|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε)
    (hgrad : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ x ∈ riemannianBallOf g p r, ∀ j,
      Real.sqrt (g.inner x (gradFun g (fun y => ∑ b, A r j b * u b y) x)
        (gradFun g (fun y => ∑ b, A r j b * u b y) x)) ≤ 1 + ε)
    (henergy : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ j, r ^ 2 *
      (∫ x, normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A r j b * u b y) x)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε ^ 2)
    {r : ℝ} (hr : r ∈ Icc (2 : ℝ) R₀) :
    let α := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
      doublingConstant (Module.finrank ℝ E) a / Real.log 2
    let C := 1 + (2 : ℝ) ^ k + k + ((k : ℝ) + 2) * α
    0 < C ∧ ‖A r‖ ≤ r ^ (C * ε) ∧ ‖(A r)⁻¹‖ ≤ r ^ (C * ε) ∧
      (∀ x ∈ riemannianBallOf g p r, ∀ i,
        Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤
          (1 + C * ε) * r ^ (C * ε)) ∧
      (∀ x ∈ riemannianBallOf g p r,
        letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
        let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
        ‖exteriorPower.ιMulti ℝ k du‖ ≤ (1 + C * ε) * r ^ (C * ε)) ∧
      (∀ i, r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g (u i) x)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
          C * ε * r ^ (C * ε)) := by
  let α := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
    doublingConstant (Module.finrank ℝ E) a / Real.log 2
  let C := 1 + (2 : ℝ) ^ k + k + ((k : ℝ) + 2) * α
  have hα : 0 ≤ α := by
    have hD := (doublingConstant_pos (Module.finrank ℝ E) a hn ha).le
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [α]
    positivity
  have hnumerical := Real.growth_constant_bounds k hα hε hε1 (by linarith [hr.1] : 1 ≤ r)
  have hβ :
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (doublingConstant (Module.finrank ℝ E) a * ε) / Real.log 2 = α * ε := by
    dsimp [α]
    ring
  have hu₁ (i : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u i) (riemannianBallOf g p ρ) :=
    (hu i).of_le (by simp)
  have hmatrix := linfty_norm_gradient_normalizations_le_rpow_of_ricci_lower
    g hg p hn ha hRρ hRic u hu₁ hε hsmall A hA₂ hAt hAp hA hr
  dsimp only at hmatrix
  rw [hβ] at hmatrix
  refine ⟨hnumerical.1, hmatrix.1.trans hnumerical.2.1,
    hmatrix.2.trans hnumerical.2.1, ?_, ?_, ?_⟩
  · intro x hx i
    have h := sqrt_inner_gradFun_le_rpow_of_ricci_lower g hg p hn ha hRρ hRic
      u hu₁ hε hsmall A hA₂ hAt hAp hA hgrad hr hx i
    dsimp only at h
    rw [hβ] at h
    exact h.trans hnumerical.2.2.1
  · intro x hx
    have h := norm_exterior_mfderiv_le_rpow_of_ricci_lower g hg p hn ha hRρ hRic
      u hu₁ hε hsmall A hA₂ hAt hAp hA hgrad hr hx
    dsimp only at h
    rw [hβ] at h
    exact h.trans hnumerical.2.2.2.1
  · intro i
    have h := integral_cond_hessian_energy_le_rpow_of_ricci_lower g hg p hn ha hRρ hRic
      u hu hε hsmall A hA₂ hAt hAp hA henergy hr i
    dsimp only at h
    rw [hβ] at h
    exact h.trans hnumerical.2.2.2.2
end DifferentialGeometry
