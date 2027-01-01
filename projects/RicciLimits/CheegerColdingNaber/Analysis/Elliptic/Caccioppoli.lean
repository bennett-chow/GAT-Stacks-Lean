/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.GreenCompactTest
import CheegerColdingNaber.Geometry.Metric.GradientIntegrability
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Localized Dirichlet energy and Caccioppoli estimates on boundaryless manifolds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The localized Dirichlet-energy identity for the compact test χ²u. -/
theorem integral_cutoff_gradient_energy_identity
    (g : SmoothRiemannianMetric I M) {u χ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) :
    (∫ x, χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x)
      ∂riemannianVolumeMeasure I M g) +
      2 * (∫ x, χ x * u x * g.inner x (gradFun g u x) (gradFun g χ x)
        ∂riemannianVolumeMeasure I M g) =
      -(∫ x, χ x ^ 2 * u x * ΔG g ⟨u, hu⟩ x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
      Continuous (fun x => g.inner x (gradFun g f x) (gradFun g h x)) :=
    continuous_iff_continuousAt.mpr fun x => continuousAt_inner_gradFun g
      (hf.contMDiffAt.of_le (by simp)) (hh.contMDiffAt.of_le (by simp))
  have hχsqc : HasCompactSupport (fun x => χ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hχc.mul_right (f' := χ)
  have hE : Integrable (fun x => χ x ^ 2 *
      g.inner x (gradFun g u x) (gradFun g u x)) μ :=
    ((hχ.continuous.pow 2).mul (hc hu hu)).integrable_of_hasCompactSupport hχsqc.mul_right
  have hX : Integrable (fun x => χ x * u x *
      g.inner x (gradFun g u x) (gradFun g χ x)) μ :=
    ((hχ.continuous.mul hu.continuous).mul (hc hu hχ)).integrable_of_hasCompactSupport
      hχc.mul_right.mul_right
  have hid := integral_inner_gradFun_eq_neg_integral_test_laplacian g hu
    ((hχ.pow 2).mul hu) hχsqc.mul_right
  have hp (x : M) :
      g.inner x (gradFun g u x) (gradFun g (fun y => χ y ^ 2 * u y) x) =
      χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) +
        2 * (χ x * u x * g.inner x (gradFun g u x) (gradFun g χ x)) := by
    have hm := gradientFun_mul g ((hχ.mdifferentiable (by simp) x).pow 2)
      (hu.mdifferentiable (by simp) x)
    have hs := gradientFun_pow g 1 (hχ.mdifferentiable (by simp) x)
    change gradFun g (fun y => χ y ^ 2 * u y) x =
      χ x ^ 2 • gradFun g u x + u x • gradFun g (fun y => χ y ^ 2) x at hm
    norm_num only [Nat.cast_add, Nat.cast_one, pow_one] at hs
    change gradFun g (fun y => χ y ^ 2) x = (2 * χ x) • gradFun g χ x at hs
    rw [hm, hs]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  change (∫ x, g.inner x (gradFun g u x)
    (gradFun g (fun y => χ y ^ 2 * u y) x) ∂μ) =
      -(∫ x, χ x ^ 2 * u x * ΔG g ⟨u, hu⟩ x ∂μ) at hid
  simp_rw [hp] at hid
  rw [integral_add hE (hX.const_mul 2), integral_const_mul] at hid
  exact hid


/-- Caccioppoli's inequality with the signed Laplacian source term. It needs
only a compactly supported smooth cutoff, even on a noncompact manifold. -/
theorem integral_cutoff_gradient_energy_le
    (g : SmoothRiemannianMetric I M) {u χ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) :
    (∫ x, χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x)
      ∂riemannianVolumeMeasure I M g) ≤
      4 * (∫ x, u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x)
        ∂riemannianVolumeMeasure I M g) -
      2 * (∫ x, χ x ^ 2 * u x * ΔG g ⟨u, hu⟩ x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
      Continuous (fun x => g.inner x (gradFun g f x) (gradFun g h x)) :=
    continuous_iff_continuousAt.mpr fun x => continuousAt_inner_gradFun g
      (hf.contMDiffAt.of_le (by simp)) (hh.contMDiffAt.of_le (by simp))
  have hχsqc : HasCompactSupport (fun x => χ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hχc.mul_right (f' := χ)
  have hE : Integrable (fun x => χ x ^ 2 *
      g.inner x (gradFun g u x) (gradFun g u x)) μ :=
    ((hχ.continuous.pow 2).mul (hc hu hu)).integrable_of_hasCompactSupport hχsqc.mul_right
  have hX : Integrable (fun x => χ x * u x *
      g.inner x (gradFun g u x) (gradFun g χ x)) μ :=
    ((hχ.continuous.mul hu.continuous).mul (hc hu hχ)).integrable_of_hasCompactSupport
      hχc.mul_right.mul_right
  have hBc : HasCompactSupport (fun x =>
      g.inner x (gradFun g χ x) (gradFun g χ x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hχc
    intro x hx
    apply support_gradFun_subset g χ
    intro hz
    apply hx
    change g.inner x (gradFun g χ x) (gradFun g χ x) = 0
    rw [show gradFun g χ x = 0 from hz]
    exact map_zero (g.inner x 0)
  have hB : Integrable (fun x => u x ^ 2 *
      g.inner x (gradFun g χ x) (gradFun g χ x)) μ :=
    ((hu.continuous.pow 2).mul (hc hχ hχ)).integrable_of_hasCompactSupport hBc.mul_left
  have hp (x : M) : 0 ≤
      χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) +
        4 * (χ x * u x * g.inner x (gradFun g u x) (gradFun g χ x)) +
        4 * (u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x)) := by
    have h := metric_inner_self_nonneg g x
      (χ x • gradFun g u x + (2 * u x) • gradFun g χ x)
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
    rw [g.symm x (gradFun g χ x) (gradFun g u x)] at h
    nlinarith [h]
  have hpos : 0 ≤ ∫ x,
      χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) +
        4 * (χ x * u x * g.inner x (gradFun g u x) (gradFun g χ x)) +
        4 * (u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x)) ∂μ :=
    MeasureTheory.integral_nonneg hp
  have hEX : Integrable (fun x =>
      χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) +
        4 * (χ x * u x * g.inner x (gradFun g u x) (gradFun g χ x))) μ :=
    hE.add (hX.const_mul 4)
  rw [integral_add hEX (hB.const_mul 4),
    integral_add hE (hX.const_mul 4), integral_const_mul, integral_const_mul] at hpos
  have hid := integral_cutoff_gradient_energy_identity g hu hχ hχc
  change (∫ x, χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) ∂μ) ≤ _
  change (∫ x, χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) ∂μ) +
    2 * (∫ x, χ x * u x * g.inner x (gradFun g u x) (gradFun g χ x) ∂μ) = _ at hid
  linarith

/-- Local harmonicity on the cutoff support removes the source term in Caccioppoli. -/
theorem integral_cutoff_gradient_energy_le_of_harmonic
    (g : SmoothRiemannianMetric I M) {u χ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hχc : HasCompactSupport χ)
    (hhar : ∀ x ∈ tsupport χ, ΔG g ⟨u, hu⟩ x = 0) :
    (∫ x, χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x)
      ∂riemannianVolumeMeasure I M g) ≤
      4 * (∫ x, u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x)
        ∂riemannianVolumeMeasure I M g) := by
  have h := integral_cutoff_gradient_energy_le g hu hχ hχc
  have hz (x : M) : χ x ^ 2 * u x * ΔG g ⟨u, hu⟩ x = 0 := by
    by_cases hx : x ∈ tsupport χ
    · rw [hhar x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      ring
  simpa only [hz, integral_zero, mul_zero, sub_zero] using h


/-- A cutoff equal to one on A bounds the actual energy on A by the L² norm
on its compact support buffer. The cutoff's gradient bound is squared energy. -/
theorem setIntegral_gradient_energy_le_of_harmonic_cutoff
    (g : SmoothRiemannianMetric I M) {u χ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {A K : Set M} (hA : MeasurableSet A) (hK : IsCompact K)
    (hχK : tsupport χ ⊆ K) (hχone : EqOn χ (fun _ => 1) A)
    {L : ℝ} (hgrad : ∀ x ∈ K, g.inner x (gradFun g χ x) (gradFun g χ x) ≤ L)
    (hhar : ∀ x ∈ tsupport χ, ΔG g ⟨u, hu⟩ x = 0) :
    (∫ x in A, g.inner x (gradFun g u x) (gradFun g u x)
      ∂riemannianVolumeMeasure I M g) ≤
      4 * L * ∫ x in K, u x ^ 2 ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hχc : HasCompactSupport χ :=
    hK.of_isClosed_subset (isClosed_tsupport χ) hχK
  have hc {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
      Continuous (fun x => g.inner x (gradFun g f x) (gradFun g h x)) :=
    continuous_iff_continuousAt.mpr fun x => continuousAt_inner_gradFun g
      (hf.contMDiffAt.of_le (by simp)) (hh.contMDiffAt.of_le (by simp))
  have hχsqc : HasCompactSupport (fun x => χ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hχc.mul_right (f' := χ)
  have hE : Integrable (fun x => χ x ^ 2 *
      g.inner x (gradFun g u x) (gradFun g u x)) μ :=
    ((hχ.continuous.pow 2).mul (hc hu hu)).integrable_of_hasCompactSupport hχsqc.mul_right
  have hcut := integral_cutoff_gradient_energy_le_of_harmonic g hu hχ hχc hhar
  have hB : (∫ x, u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x) ∂μ) =
      ∫ x in K, u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x) ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : gradFun g χ x = 0 := by
      by_contra hn
      exact hx (hχK (support_gradFun_subset g χ hn))
    rw [hz, map_zero, mul_zero]
  have hbound : (∫ x in K, u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x) ∂μ) ≤
      L * ∫ x in K, u x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on
      (((hu.continuous.pow 2).mul (hc hχ hχ)).continuousOn.integrableOn_compact hK)
      ((continuous_const.mul (hu.continuous.pow 2)).continuousOn.integrableOn_compact hK)
      hK.measurableSet
    intro x hx
    change u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x) ≤ L * u x ^ 2
    simpa only [mul_comm L] using mul_le_mul_of_nonneg_left (hgrad x hx) (sq_nonneg (u x))
  calc
    (∫ x in A, g.inner x (gradFun g u x) (gradFun g u x) ∂μ) =
        ∫ x in A, χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) ∂μ := by
      apply setIntegral_congr_fun hA
      intro x hx
      change g.inner x (gradFun g u x) (gradFun g u x) =
        χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x)
      rw [hχone hx, one_pow, one_mul]
    _ ≤ ∫ x, χ x ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) ∂μ :=
      setIntegral_le_integral hE (Filter.Eventually.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _))
    _ ≤ 4 * (∫ x, u x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x) ∂μ) := hcut
    _ ≤ 4 * (L * ∫ x in K, u x ^ 2 ∂μ) := by rw [hB]; linarith
    _ = _ := by ring

end DifferentialGeometry
