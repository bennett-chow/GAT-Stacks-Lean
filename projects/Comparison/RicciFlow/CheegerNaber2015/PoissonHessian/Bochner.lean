/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.Cutoff

/-! # Integrated Poisson Bochner inequality with a measured Dirichlet energy -/

noncomputable section

open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PoissonHessian

open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

theorem setIntegral_hessian_le_dirichlet [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {A K : Set M}
    (hA : MeasurableSet A) (hK : IsCompact K) (hs : tsupport φ ⊆ K)
    (hφrange : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hφone : EqOn φ (fun _ => 1) A)
    {κ D : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ))
    (hΔφ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D) (hgφ : ∀ x ∈ K, normGradSqFun g φ x ≤ D)
    (hΔ : ∀ x ∈ K, |ΔG g ⟨u, hu⟩ x| ≤ 1) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) ∂μ) ≤
      (D/2+κ+1/2) * (∫ x in K, normGradSqFun g u x ∂μ) + (1+D/2) * μ.real K := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let e := normGradSqFun g u
  let F := ΔG g ⟨u, hu⟩
  let H (x : M) := normSq0S g x 2 (hessTensorAt g u x)
  let S (x : M) := g.inner x (gradFun g u x) (gradFun g φ x)
  have he : Continuous e := (normGradSqFun_contMDiff g hu).continuous
  have hF : Continuous F := (Δ_g_contMDiff g _).continuous
  have hH : Continuous H := continuous_iff_continuousAt.mpr (fun x =>
    continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hu.contMDiffOn (mem_univ x))
  have hS : Continuous S := (contMDiffOn_univ.mp (contMDiffOn_inner_gradFun g isOpen_univ
    hu.contMDiffOn hφ.contMDiffOn)).continuous
  have hc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hs
  have h0 := setIntegral_le_cutoff (μ := μ) hA hH (fun x => normSq0S_nonneg g x 2 _) hφ.continuous
    hc (fun x => (hφrange x).1) hφone
  have h1 := integral_le_setIntegral_compact (μ := μ) hK
    ((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.mul he)
    (continuous_const.mul he) (fun x hx => by simp [(cutoff_zero_off (g := g) hφ hs hx).2.1])
    (fun x hx => show _ ≤ D*e x from mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hΔφ x hx)) (normGradSqFun_nonneg g u x))
  have h2 := integral_le_setIntegral_compact (μ := μ) hK (hφ.continuous.mul he)
    he (fun x hx => by simp [(cutoff_zero_off (g := g) hφ hs hx).1])
    (fun x _ => mul_le_of_le_one_left (normGradSqFun_nonneg g u x) (hφrange x).2)
  have h3 := integral_le_compact_volume (μ := μ) hK (hφ.continuous.mul (hF.pow 2))
    (fun x hx => by simp [(cutoff_zero_off (g := g) hφ hs hx).1]) (C := 1) (fun x hx => by
      change φ x * (F x)^2 ≤ 1
      apply (mul_le_of_le_one_left (sq_nonneg _) (hφrange x).2).trans
      exact (sq_le_one_iff_abs_le_one _).mpr (hΔ x hx))
  have h4 := integral_le_setIntegral_compact (μ := μ) hK (hF.mul hS)
    ((he.add continuous_const).div_const 2) (fun x hx => by
      change F x * (g.inner x (gradFun g u x) (gradFun g φ x)) = 0
      rw [(cutoff_zero_off (g := g) hφ hs hx).2.2,map_zero,mul_zero])
    (fun x hx => show F x*S x ≤ (e x + D)/2 from by
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (hΔ x hx)).trans
      apply (Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g x _ _).trans
      change Real.sqrt (e x)*Real.sqrt (normGradSqFun g φ x) ≤ _
      nlinarith [Real.sq_sqrt (normGradSqFun_nonneg g u x),
        Real.sq_sqrt (normGradSqFun_nonneg g φ x),hgφ x hx,
        sq_nonneg (Real.sqrt (e x)-Real.sqrt (normGradSqFun g φ x))])
  have hb := integral_cutoff_hessian_energy_le_of_poisson g hu hφ hc (fun x => (hφrange x).1) hRic
  change (∫ x, φ x*H x ∂μ) ≤ (1/2:ℝ)*(∫ x, ΔG g ⟨φ, hφ⟩ x*e x ∂μ) +
    κ*(∫ x, φ x*e x ∂μ) + (∫ x, φ x*(F x)^2 ∂μ) + ∫ x, F x*S x ∂μ at hb
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,integral_const_mul] at h1 h2 h3 h4
  change (∫ x, F x*S x ∂μ) ≤ ∫ x in K, (e x+D)/2 ∂μ at h4
  rw [integral_div,integral_add (he.continuousOn.integrableOn_compact hK)
    (continuous_const.continuousOn.integrableOn_compact hK),setIntegral_const,smul_eq_mul] at h4
  apply (h0.trans hb).trans
  nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hκ,h3,h4]

end DifferentialGeometry.PoissonHessian
