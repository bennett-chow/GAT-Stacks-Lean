/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.PositivePowerEnergy
import CheegerColdingNaber.Analysis.Integration.GreenCentered

/-! Compact-test power-energy estimates on noncompact manifolds. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's identity gives the exact power-energy coefficient with a compact
nonnegative test; the scalar function needs no global integrability. -/
theorem integral_cutoff_rpow_gradient_le
    (g : SmoothRiemannianMetric I M) {f φ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {p κ : ℝ} (hp : 1 ≤ p)
    (hsub : ∀ x ∈ tsupport φ, -κ * f x ≤ laplacian (LeviCivita g) g f x) :
    (4 * (p - 1) / p) * (∫ x, φ x * normGradSqFun g (fun y => f y ^ (p / 2)) x
      ∂riemannianVolumeMeasure I M g) ≤
      (∫ x, ΔG g ⟨φ, hφ⟩ x * f x ^ p ∂riemannianVolumeMeasure I M g) +
      p * κ * (∫ x, φ x * f x ^ p ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hpow (q : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ q) := by
    intro x
    exact (Real.contDiffAt_rpow_const_of_ne (p := q) (hpos x).ne').comp_contMDiffAt (hf x)
  let v := fun x => f x ^ (p / 2)
  let w := fun x => f x ^ p
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := hpow _
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := hpow _
  have hE : Integrable (fun x => φ x * normGradSqFun g v x) μ :=
    (hφ.continuous.mul (normGradSqFun_contMDiff g hv).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have hΔ : Integrable (fun x => φ x * ΔG g ⟨w, hw⟩ x) μ :=
    (hφ.continuous.mul (Δ_g_contMDiff g ⟨w, hw⟩).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have hW : Integrable (fun x => φ x * w x) μ :=
    (hφ.continuous.mul hw.continuous).integrable_of_hasCompactSupport hφc.mul_right
  have hpoint (x : M) : (4 * (p - 1) / p) * (φ x * normGradSqFun g v x) ≤
      φ x * ΔG g ⟨w, hw⟩ x + (p * κ) * (φ x * w x) := by
    by_cases hx : x ∈ tsupport φ
    · have hh := normGradSq_rpow_half_le_laplacian_rpow g isOpen_univ hf.contMDiffOn
        (mem_univ x) (hpos x) hp (hsub x hx)
      rw [laplacian_levi_eq g hw x] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh (hφ0 x)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero, add_zero, le_refl]
  have hi := integral_mono (hE.const_mul _) (hΔ.add (hW.const_mul _)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hΔ (hW.const_mul _), integral_const_mul,
    integral_test_laplacian_eq_integral_laplacian_test_sub_const g hw hφ hφc 0] at hi
  simpa only [sub_zero] using hi

/-- A cutoff equal to one on A gives a power-energy estimate on A from the
power mass in its compact support buffer. This is valid without ambient compactness. -/
theorem setIntegral_rpow_gradient_le_of_cutoff
    (g : SmoothRiemannianMetric I M) {f φ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {A K : Set M}
    (hA : MeasurableSet A) (hK : IsCompact K) (hφK : tsupport φ ⊆ K)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) A)
    {p κ D : ℝ} (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hsub : ∀ x ∈ tsupport φ, -κ * f x ≤ laplacian (LeviCivita g) g f x)
    (hΔφ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D) :
    (∫ x in A, normGradSqFun g (fun y => f y ^ (p / 2)) x
      ∂riemannianVolumeMeasure I M g) ≤
      (D + p * κ) * ∫ x in K, f x ^ p ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hpow (q : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ q) := by
    intro x
    exact (Real.contDiffAt_rpow_const_of_ne (p := q) (hpos x).ne').comp_contMDiffAt (hf x)
  let v := fun x => f x ^ (p / 2)
  let w := fun x => f x ^ p
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := hpow _
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := hpow _
  have hw0 (x) : 0 ≤ w x := Real.rpow_nonneg (hpos x).le _
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hφK
  have hE : Integrable (fun x => φ x * normGradSqFun g v x) μ :=
    (hφ.continuous.mul (normGradSqFun_contMDiff g hv).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have hzero (x : M) (hx : x ∉ K) : φ x = 0 ∧ ΔG g ⟨φ, hφ⟩ x = 0 := by
    have hxφ : x ∉ tsupport φ := fun hh => hx (hφK hh)
    refine ⟨image_eq_zero_of_notMem_tsupport hxφ, ?_⟩
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [Δ_g_congr_of_eventuallyEq g hφ contMDiff_const hev]
    exact Δ_g_const g 0 x
  have hΔbound : (∫ x, ΔG g ⟨φ, hφ⟩ x * w x ∂μ) ≤ D * ∫ x in K, w x ∂μ := by
    have heq : (∫ x, ΔG g ⟨φ, hφ⟩ x * w x ∂μ) =
        ∫ x in K, ΔG g ⟨φ, hφ⟩ x * w x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hzero x hx).2, zero_mul]
    rw [heq, ← integral_const_mul]
    apply setIntegral_mono_on
      (((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.mul
        hw.continuous).continuousOn.integrableOn_compact hK)
      ((continuous_const.mul hw.continuous).continuousOn.integrableOn_compact hK) hK.measurableSet
    intro x hx
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΔφ x hx)) (hw0 x)
  have hWbound : (∫ x, φ x * w x ∂μ) ≤ ∫ x in K, w x ∂μ := by
    have heq : (∫ x, φ x * w x ∂μ) = ∫ x in K, φ x * w x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hzero x hx).1, zero_mul]
    rw [heq]
    apply setIntegral_mono_on
      ((hφ.continuous.mul hw.continuous).continuousOn.integrableOn_compact hK)
      (hw.continuous.continuousOn.integrableOn_compact hK) hK.measurableSet
    intro x _
    exact mul_le_of_le_one_left (hw0 x) (hφ1 x)
  have hcoef : 1 ≤ 4 * (p - 1) / p := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hcut := integral_cutoff_rpow_gradient_le g hf hpos hφ hφc hφ0
    (by linarith : 1 ≤ p) hsub
  calc
    _ = ∫ x in A, φ x * normGradSqFun g v x ∂μ := by
      apply setIntegral_congr_fun hA
      intro x hx
      change _ = φ x * _
      rw [hφone hx, one_mul]
    _ ≤ ∫ x, φ x * normGradSqFun g v x ∂μ := setIntegral_le_integral hE
      (Eventually.of_forall (fun x => mul_nonneg (hφ0 x) (normGradSqFun_nonneg g v x)))
    _ ≤ (4 * (p - 1) / p) * ∫ x, φ x * normGradSqFun g v x ∂μ :=
      le_mul_of_one_le_left (integral_nonneg fun x =>
        mul_nonneg (hφ0 x) (normGradSqFun_nonneg g v x)) hcoef
    _ ≤ _ := hcut.trans (by
      have hh := mul_le_mul_of_nonneg_left hWbound (mul_nonneg (by linarith : 0 ≤ p) hκ)
      nlinarith only [hΔbound, hh])
end DifferentialGeometry
