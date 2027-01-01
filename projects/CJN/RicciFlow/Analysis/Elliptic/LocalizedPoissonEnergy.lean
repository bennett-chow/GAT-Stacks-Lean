/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.CompactProductEnergy
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Localized elliptic energy estimates for actual smooth functions and compact
cutoffs.  The convergence theorem permits varying smooth manifolds but does not
construct or identify a function on a singular limit. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Caccioppoli's inequality from the actual compact-product Green identity.
Only the smooth cutoff must be compactly supported. -/
theorem integral_sq_mul_normGradSq_le (g : SmoothRiemannianMetric I M)
    {u φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x ^ 2 * normGradSqFun g u x ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x, φ x ^ 2 * |u x * laplacian (LeviCivita g) g u x|
        ∂riemannianVolumeMeasure I M g) +
      4 * ∫ x, u x ^ 2 * normGradSqFun g φ x ∂riemannianVolumeMeasure I M g := by
  simp_rw [laplacian_levi_eq g hu]
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hcsq : HasCompactSupport (fun x => φ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hc.mul_right (f' := φ)
  have hAi : Integrable (fun x => φ x ^ 2 * normGradSqFun g u x) μ :=
    ((hφ.continuous.pow 2).mul (normGradSqFun_contMDiff g hu).continuous)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hBi : Integrable (fun x => u x ^ 2 * normGradSqFun g φ x) μ :=
    ((hu.continuous.pow 2).mul (normGradSqFun_contMDiff g hφ).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_normGradSqFun g hc).mul_left
  have hPi : Integrable (fun x => normGradSqFun g (fun y => φ y * u y) x) μ :=
    (normGradSqFun_contMDiff g (hφ.mul hu)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hc.mul_right)
  have hCi : Integrable (fun x => φ x ^ 2 * u x * ΔG g ⟨u, hu⟩ x) μ :=
    (((hφ.continuous.pow 2).mul hu.continuous).mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous)
      |>.integrable_of_hasCompactSupport hcsq.mul_right.mul_right
  have hJi : Integrable (fun x => φ x ^ 2 * |u x * ΔG g ⟨u, hu⟩ x|) μ :=
    ((hφ.continuous.pow 2).mul
      (hu.continuous.mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous).abs)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hpoint (x : M) : φ x ^ 2 * normGradSqFun g u x ≤
      2 * normGradSqFun g (fun y => φ y * u y) x +
        2 * (u x ^ 2 * normGradSqFun g φ x) := by
    have hprod := gradientFun_mul g (hφ.mdifferentiableAt (by simp) (x := x))
      (hu.mdifferentiableAt (by simp) (x := x))
    simp only [gradient_eq_gradFun] at hprod
    have hp := metric_inner_self_nonneg g x
      (φ x • gradFun g u x + (2 * u x) • gradFun g φ x)
    simp only [normGradSqFun_def, hprod, map_add, add_apply, map_smul, smul_apply,
      smul_eq_mul] at hp ⊢
    nlinarith only [hp]
  have hi := integral_mono hAi ((hPi.const_mul 2).add (hBi.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (hPi.const_mul 2) (hBi.const_mul 2), integral_const_mul,
    integral_const_mul] at hi
  have hneg : -(∫ x, φ x ^ 2 * u x * ΔG g ⟨u, hu⟩ x ∂μ) ≤
      ∫ x, φ x ^ 2 * |u x * ΔG g ⟨u, hu⟩ x| ∂μ := by
    rw [← integral_neg]
    apply integral_mono hCi.neg hJi
    intro x
    change -(φ x ^ 2 * u x * ΔG g ⟨u, hu⟩ x) ≤ φ x ^ 2 * |u x * ΔG g ⟨u, hu⟩ x|
    nlinarith only [mul_le_mul_of_nonneg_left (neg_le_abs (u x * ΔG g ⟨u, hu⟩ x))
      (sq_nonneg (φ x))]
  have he := integral_normGradSq_mul_eq g hu hφ hc
  change (∫ x, normGradSqFun g (fun y => φ y * u y) x ∂μ) = _ at he
  change (∫ x, φ x ^ 2 * normGradSqFun g u x ∂μ) ≤ _
  linarith only [hi, hneg, he]

/-- The localized gradient energy is small when the scalar itself is small on the
cutoff support, with a weighted `L¹` Laplacian term and the actual cutoff energy. -/
theorem integral_sq_mul_normGradSq_le_of_abs_le (g : SmoothRiemannianMetric I M)
    {u φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {ε : ℝ} (hε : ∀ x ∈ tsupport φ, |u x| ≤ ε) :
    (∫ x, φ x ^ 2 * normGradSqFun g u x ∂riemannianVolumeMeasure I M g) ≤
      2 * ε * (∫ x, φ x ^ 2 * |laplacian (LeviCivita g) g u x|
        ∂riemannianVolumeMeasure I M g) +
      4 * ε ^ 2 * ∫ x, normGradSqFun g φ x ∂riemannianVolumeMeasure I M g := by
  have hbase := integral_sq_mul_normGradSq_le g hu hφ hc
  simp_rw [laplacian_levi_eq g hu] at hbase ⊢
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hcsq : HasCompactSupport (fun x => φ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hc.mul_right (f' := φ)
  have hBi : Integrable (fun x => u x ^ 2 * normGradSqFun g φ x) μ :=
    ((hu.continuous.pow 2).mul (normGradSqFun_contMDiff g hφ).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_normGradSqFun g hc).mul_left
  have hJi : Integrable (fun x => φ x ^ 2 * |u x * ΔG g ⟨u, hu⟩ x|) μ :=
    ((hφ.continuous.pow 2).mul
      (hu.continuous.mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous).abs)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hDi : Integrable (fun x => φ x ^ 2 * |ΔG g ⟨u, hu⟩ x|) μ :=
    ((hφ.continuous.pow 2).mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous.abs)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hGi : Integrable (normGradSqFun g φ) μ :=
    (normGradSqFun_contMDiff g hφ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hc)
  have hJ : (∫ x, φ x ^ 2 * |u x * ΔG g ⟨u, hu⟩ x| ∂μ) ≤
      ε * ∫ x, φ x ^ 2 * |ΔG g ⟨u, hu⟩ x| ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hJi (hDi.const_mul ε)
    intro x
    change φ x ^ 2 * |u x * ΔG g ⟨u, hu⟩ x| ≤ ε * (φ x ^ 2 * |ΔG g ⟨u, hu⟩ x|)
    by_cases hx : x ∈ tsupport φ
    · have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hε x hx) (abs_nonneg (ΔG g ⟨u, hu⟩ x)))
        (sq_nonneg (φ x))
      rw [abs_mul]
      nlinarith only [hh]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, le_refl]
  have hB : (∫ x, u x ^ 2 * normGradSqFun g φ x ∂μ) ≤
      ε ^ 2 * ∫ x, normGradSqFun g φ x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hBi (hGi.const_mul (ε ^ 2))
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((hε x hx).trans (le_abs_self ε))) (normGradSqFun_nonneg g φ x)
    · have hz : normGradSqFun g φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh => hx (tsupport_normGradSqFun_subset g φ hh))
      simp only [hz, mul_zero, le_refl]
  change (∫ x, φ x ^ 2 * normGradSqFun g u x ∂μ) ≤ _
  change (∫ x, φ x ^ 2 * normGradSqFun g u x ∂μ) ≤ _ at hbase
  linarith only [hbase, hJ, hB]

/-- Small scalar errors give small localized gradient energies on varying smooth
manifolds, provided the actual weighted Laplacian and cutoff energies stay bounded.
No identification with a singular limit function is part of this assertion. -/
theorem tendsto_integral_sq_mul_normGradSq_zero_of_abs_le
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)] [∀ i, SigmaCompactSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i)) (u φ : ∀ i, N i → ℝ)
    (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i))
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i)) (hc : ∀ i, HasCompactSupport (φ i))
    {ε : ι → ℝ} (hε0 : ∀ i, 0 ≤ ε i) (hε : ∀ i x, x ∈ tsupport (φ i) → |u i x| ≤ ε i)
    {l : Filter ι} (hεlim : Tendsto ε l (𝓝 0)) {D G : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, (∫ x, φ i x ^ 2 * |laplacian (LeviCivita (g i)) (g i) (u i) x|
      ∂riemannianVolumeMeasure I (N i) (g i)) ≤ D) →
    (∀ i, (∫ x, normGradSqFun (g i) (φ i) x ∂riemannianVolumeMeasure I (N i) (g i)) ≤ G) →
    Tendsto (fun i => ∫ x, φ i x ^ 2 * normGradSqFun (g i) (u i) x
      ∂riemannianVolumeMeasure I (N i) (g i)) l (𝓝 0) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hD hG
  have hlim : Tendsto (fun i => 2 * ε i * D + 4 * ε i ^ 2 * G) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using
      ((hεlim.const_mul 2).mul_const D).add (((hεlim.pow 2).const_mul 4).mul_const G)
  apply squeeze_zero (fun i => integral_nonneg (fun x =>
    mul_nonneg (sq_nonneg (φ i x)) (normGradSqFun_nonneg (g i) (u i) x))) _ hlim
  intro i
  have hb := integral_sq_mul_normGradSq_le_of_abs_le (g i) (hu i) (hφ i) (hc i) (hε i)
  have hd := mul_le_mul_of_nonneg_left (hD i) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hε0 i))
  have hg := mul_le_mul_of_nonneg_left (hG i) (by positivity : 0 ≤ 4 * ε i ^ 2)
  exact hb.trans (add_le_add hd hg)

end RicciFlow.Analysis.Elliptic
