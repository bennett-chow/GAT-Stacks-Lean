/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.BochnerEstimate
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.BoundedGradientGramIntegrability

/-! # A measured interior Hessian estimate from bounded gradient and Laplacian -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem setIntegral_hessian_energy_le_of_contMDiffOn_poisson_cutoff
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    {A K U : Set M} (hA : MeasurableSet A) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφK : tsupport φ ⊆ K) (hφrange : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hφA : EqOn φ (fun _ => 1) A)
    {κ D G L P : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hG : 0 ≤ G) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hΔφ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D) (hgφ : ∀ x ∈ K, normGradSqFun g φ x ≤ G ^ 2)
    (hΔu : ∀ x ∈ K, |laplacian (LeviCivita g) g u x| ≤ P)
    (hgu : ∀ x ∈ K, normGradSqFun g u x ≤ L ^ 2) (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ)) :
    (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g) ≤
      ((D / 2 + κ) * L ^ 2 + P ^ 2 + P * L * G) * (riemannianVolumeMeasure I M g).real K := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨w, hw, hwu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU hu
  let F := ΔG g ⟨w, hw⟩
  let e := normGradSqFun g w
  let H (x : M) := normSq0S g x 2 (hessTensorAt g w x)
  let S (x : M) := g.inner x (gradFun g w x) (gradFun g φ x)
  have hF : Continuous F := (Δ_g_contMDiff g _).continuous
  have he : Continuous e := (normGradSqFun_contMDiff g hw).continuous
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hw.contMDiffOn (mem_univ x)
  have hS : Continuous S := (contMDiffOn_univ.mp (contMDiffOn_inner_gradFun g isOpen_univ
    hw.contMDiffOn hφ.contMDiffOn)).continuous
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hφK
  have hFbound (x : M) (hx : x ∈ K) : |F x| ≤ P := by
    dsimp only [F]
    rw [← laplacian_levi_eq g hw x, laplacian_congr_of_eventuallyEq (LeviCivita g) g
      hw.contMDiffAt (hu.contMDiffAt (hU.mem_nhds (hKU hx))) (hwu x hx)]
    exact hΔu x hx
  have hebound (x : M) (hx : x ∈ K) : e x ≤ L ^ 2 := by
    have hd : gradFun g w x = gradFun g u x := by
      simp only [gradFun_def]
      rw [(hwu x hx).mfderiv_eq]
      rfl
    change g.inner x (gradFun g w x) (gradFun g w x) ≤ _
    rw [hd]
    exact hgu x hx
  have hzero (x : M) (hx : x ∉ K) : φ x = 0 ∧ ΔG g ⟨φ, hφ⟩ x = 0 ∧ gradFun g φ x = 0 := by
    have hxφ : x ∉ tsupport φ := fun ht => hx (hφK ht)
    have hz : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hxφ
    refine ⟨image_eq_zero_of_notMem_tsupport hxφ, ?_, gradFun_eq_zero_of_eventuallyEq_zero g hz⟩
    rw [Δ_g_congr_of_eventuallyEq g hφ contMDiff_const hz]
    exact Δ_g_const g 0 x
  have bound {f : M → ℝ} {C : ℝ} (hf : Continuous f) (hz : ∀ x ∉ K, f x = 0)
      (hb : ∀ x ∈ K, f x ≤ C) : (∫ x, f x ∂μ) ≤ C * μ.real K := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have h := setIntegral_mono_on (μ := μ) (hf.continuousOn.integrableOn_compact hK)
      ((continuous_const (y := C)).continuousOn.integrableOn_compact hK) hK.measurableSet hb
    simpa only [setIntegral_const, smul_eq_mul, mul_comm C] using h
  have h1 := bound ((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.mul he)
    (fun x hx => by simp only [Pi.mul_apply, (hzero x hx).2.1, zero_mul])
    (fun x hx => show _ ≤ D * L ^ 2 from
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΔφ x hx))
        (normGradSqFun_nonneg g w x)).trans
        (mul_le_mul_of_nonneg_left (hebound x hx) hD))
  have h2 := bound (hφ.continuous.mul he)
    (fun x hx => by simp only [Pi.mul_apply, (hzero x hx).1, zero_mul])
    (fun x hx => (mul_le_of_le_one_left (normGradSqFun_nonneg g w x) (hφrange x).2).trans
      (hebound x hx))
  have h3 := bound (hφ.continuous.mul (hF.pow 2))
    (fun x hx => by simp only [Pi.mul_apply, (hzero x hx).1, zero_mul])
    (fun x hx => (mul_le_of_le_one_left (sq_nonneg _) (hφrange x).2).trans
      ((sq_le_sq₀ (abs_nonneg _) hP).mpr (hFbound x hx) |>.trans_eq' (sq_abs _)))
  have h4 := bound (hF.mul hS)
    (fun x hx => by simp only [Pi.mul_apply, S, (hzero x hx).2.2, map_zero, mul_zero])
    (fun x hx => show F x * S x ≤ P * (L * G) from (le_abs_self _).trans (by
      rw [abs_mul]
      apply mul_le_mul (hFbound x hx) _ (abs_nonneg _) hP
      exact (Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g x _ _).trans (mul_le_mul
        ((Real.sqrt_le_iff).mpr ⟨hL, hebound x hx⟩) ((Real.sqrt_le_iff).mpr ⟨hG, hgφ x hx⟩)
        (Real.sqrt_nonneg _) hL)))
  have hleft : (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) ∂μ) ≤ ∫ x, φ x * H x ∂μ := by
    calc
      _ = ∫ x in A, φ x * H x ∂μ := by
        apply setIntegral_congr_fun hA
        intro x hx
        have hxK : x ∈ K := hφK (subset_tsupport φ (show φ x ≠ 0 by rw [hφA hx]; norm_num))
        have hh : hessTensorAt g w x = hessTensorAt g u x := by
          ext a
          have ha : a = vec2 (I := I) (a 0) (a 1) := by funext i; fin_cases i <;> rfl
          rw [ha, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g (hwu x hxK)]
        simp only [H, hh, hφA hx, one_mul]
      _ ≤ _ := setIntegral_le_integral
        ((hφ.continuous.mul hH).integrable_of_hasCompactSupport hφc.mul_right)
        (.of_forall fun x => mul_nonneg (hφrange x).1 (normSq0S_nonneg g x 2 _))
  have hb := integral_cutoff_hessian_energy_le_of_poisson g hw hφ hφc (fun x => (hφrange x).1) hRic
  change (∫ x, φ x * H x ∂μ) ≤ (1 / 2 : ℝ) * (∫ x, ΔG g ⟨φ, hφ⟩ x * e x ∂μ) +
    κ * (∫ x, φ x * e x ∂μ) + (∫ x, φ x * (F x) ^ 2 ∂μ) + ∫ x, F x * S x ∂μ at hb
  simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h3 h4
  exact hleft.trans (hb.trans (by
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 hκ, h3, h4]))

end DifferentialGeometry
