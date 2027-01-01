/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy

/-! A local Green estimate for a nonnegative energy controlled by a scalar Laplacian. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem green_on_compact_buffer (g : SmoothRiemannianMetric I M)
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {H φ : M → ℝ} (hH : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ H U) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hsupp : tsupport φ ⊆ K) :
    let μ := riemannianVolumeMeasure I M g
    IntegrableOn (fun x => φ x * laplacian (LeviCivita g) g H x) K μ ∧
      (∫ x in K, φ x * laplacian (LeviCivita g) g H x ∂μ) = ∫ x in K, ΔG g ⟨φ, hφ⟩ x * H x ∂μ := by
  intro μ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨F, hF, hFH⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU hH
  have hφc := hK.of_isClosed_subset (isClosed_tsupport φ) hsupp
  have hcmp (x : M) (hx : x ∈ K) : ΔG g ⟨F, hF⟩ x = laplacian (LeviCivita g) g H x :=
    (laplacian_levi_eq g hF x).symm.trans (laplacian_congr_of_eventuallyEq _ _
      hF.contMDiffAt (hH.contMDiffAt (hU.mem_nhds (hKU hx))) (hFH x hx))
  have heq : EqOn (fun x => φ x * ΔG g ⟨F, hF⟩ x)
      (fun x => φ x * laplacian (LeviCivita g) g H x) K := fun x hx => congrArg _ (hcmp x hx)
  have hI : ContinuousOn (fun x => φ x * ΔG g ⟨F, hF⟩ x) K :=
    (hφ.continuous.mul (Δ_g_contMDiff g ⟨F, hF⟩).continuous).continuousOn
  refine ⟨(hI.integrableOn_compact hK).congr_fun heq hK.measurableSet, ?_⟩
  have hz (x : M) (hx : x ∉ K) : φ x = 0 ∧ ΔG g ⟨φ, hφ⟩ x = 0 := by
    have hout : x ∉ tsupport φ := fun h => hx (hsupp h)
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hout] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact ⟨image_eq_zero_of_notMem_tsupport hout,
      (Δ_g_congr_of_eventuallyEq g hφ contMDiff_const hev).trans (Δ_g_const g 0 x)⟩
  have hgreen := integral_test_laplacian_eq_integral_laplacian_test_sub_const g hF hφ hφc 0
  simp only [sub_zero] at hgreen
  calc
    _ = ∫ x in K, φ x * ΔG g ⟨F, hF⟩ x ∂μ := setIntegral_congr_fun hK.measurableSet heq.symm
    _ = ∫ x, φ x * ΔG g ⟨F, hF⟩ x ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [(hz x hx).1, zero_mul])
    _ = ∫ x, ΔG g ⟨φ, hφ⟩ x * F x ∂μ := hgreen
    _ = ∫ x in K, ΔG g ⟨φ, hφ⟩ x * F x ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [(hz x hx).2, zero_mul])).symm
    _ = _ := setIntegral_congr_fun hK.measurableSet fun x hx => congrArg _ (hFH x hx).eq_of_nhds

/-- A genuine compact cutoff localizes a pointwise bound F ≤ ΔH/2+κe. The scalar H
and the energies need only be defined smoothly or continuously inside the buffer. -/
theorem setIntegral_le_of_laplacian_cutoff (g : SmoothRiemannianMetric I M)
    {A K U : Set M} (hA : MeasurableSet A) (hAK : A ⊆ K) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {H F e φ : M → ℝ}
    (hH : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ H U) (hF : ContinuousOn F K) (he : ContinuousOn e K)
    (hF0 : ∀ x ∈ K, 0 ≤ F x) (he0 : ∀ x ∈ K, 0 ≤ e x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hsupp : tsupport φ ⊆ K)
    (hband : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hone : EqOn φ (fun _ => 1) A)
    {κ D : ℝ} (hκ : 0 ≤ κ) (hD : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (hsub : ∀ x ∈ K, F x ≤ (1 / 2 : ℝ) * laplacian (LeviCivita g) g H x + κ * e x) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x in A, F x ∂μ) ≤ (D / 2) * (∫ x in K, |H x| ∂μ) + κ * ∫ x in K, e x ∂μ := by
  intro μ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨hLi, hgr⟩ := green_on_compact_buffer g hK hU hKU hH hφ hsupp
  have hFi := (hφ.continuous.continuousOn.mul hF).integrableOn_compact (μ := μ) hK
  have hei := he.integrableOn_compact (μ := μ) hK
  have hHi := (hH.continuousOn.mono hKU).abs.integrableOn_compact (μ := μ) hK
  have hphi : (∫ x in A, F x ∂μ) ≤ ∫ x in K, φ x * F x ∂μ := by
    rw [show (∫ x in A, F x ∂μ) = ∫ x in A, φ x * F x ∂μ from setIntegral_congr_fun hA
      (fun x hx => by rw [hone hx, one_mul])]
    apply setIntegral_mono_set hFi _ (Eventually.of_forall hAK)
    exact (ae_restrict_mem hK.measurableSet).mono fun x hx => mul_nonneg (hband x).1 (hF0 x hx)
  have htest : (∫ x in K, φ x * F x ∂μ) ≤ ∫ x in K,
      (1 / 2 : ℝ) * (φ x * laplacian (LeviCivita g) g H x) + κ * e x ∂μ := by
    apply setIntegral_mono_on hFi ((hLi.const_mul _).add (hei.const_mul _)) hK.measurableSet
    intro x hx
    have hh := mul_le_mul_of_nonneg_left (hsub x hx) (hband x).1
    have hl := mul_le_of_le_one_left (mul_nonneg hκ (he0 x hx)) (hband x).2
    change φ x * F x ≤ 1 / 2 * (φ x * laplacian _ _ H x) + κ * e x
    linarith only [hh, hl]
  have hr : (∫ x in K, ΔG g ⟨φ, hφ⟩ x * H x ∂μ) ≤ D * ∫ x in K, |H x| ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on
      (((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.continuousOn.mul
        (hH.continuousOn.mono hKU)).integrableOn_compact hK) (hHi.const_mul _) hK.measurableSet
    intro x hx
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hD x hx) (abs_nonneg _)))
  rw [integral_add (hLi.const_mul _) (hei.const_mul _), integral_const_mul, integral_const_mul,
    hgr] at htest
  linarith only [hphi, htest, hr]

end DifferentialGeometry
