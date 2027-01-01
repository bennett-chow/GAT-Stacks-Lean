/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-!
# Interior Hessian energy for the Poisson equation

A smooth right hand side enters the bound through its value. Green's first
identity removes its derivative from Bochner's formula. This gives the
local L² estimate needed for the range of moments in Theorem 1.8.
-/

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

omit [SigmaCompactSpace M] in
theorem hessTensorAt_normSq_eq_chartHessFrobeniusSq (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    normSq0S g x 2 (hessTensorAt g f x) = chartHessFrobeniusSq g f x := by
  have heq : hessTensorAt g f x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) f hf x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by funext a; fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
      (leviCivitaConnectionOfMetric_isLeviCivita g).1, hessFun_eq_cov_grad g hf]
    rfl
  rw [heq]
  exact hessSec_normSq g hf x

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integral_cutoff_hessian_energy_le_of_poisson [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) {κ : ℝ}
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ)) :
    let μ := riemannianVolumeMeasure I M g
    let F := ΔG g ⟨u, hu⟩
    (∫ x, φ x * normSq0S g x 2 (hessTensorAt g u x) ∂μ) ≤
      (1/2 : ℝ) * (∫ x, ΔG g ⟨φ, hφ⟩ x * normGradSqFun g u x ∂μ) +
      κ * (∫ x, φ x * normGradSqFun g u x ∂μ) + (∫ x, φ x * (F x)^2 ∂μ) +
      ∫ x, F x * g.inner x (gradFun g u x) (gradFun g φ x) ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let F := ΔG g ⟨u, hu⟩
  let e := normGradSqFun g u
  let H (x : M) := normSq0S g x 2 (hessTensorAt g u x)
  let P (f : M → ℝ) (x : M) := g.inner x (gradFun g u x) (gradFun g f x)
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := Δ_g_contMDiff g _
  have he : ContMDiff I 𝓘(ℝ) ∞ e := normGradSqFun_contMDiff g hu
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hu.contMDiffOn (mem_univ x)
  have hP {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) : Continuous (P f) :=
    (contMDiffOn_univ.mp (contMDiffOn_inner_gradFun g isOpen_univ hu.contMDiffOn
      hf.contMDiffOn)).continuous
  have hPφ : HasCompactSupport (P φ) := by
    apply hφc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra ho
    have hz : φ =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds ho] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (by simp only [P, gradFun_eq_zero_of_eventuallyEq_zero g hz, map_zero])
  have hint {w : M → ℝ} (hw : Continuous w) : Integrable (fun x => φ x * w x) μ :=
    (hφ.continuous.mul hw).integrable_of_hasCompactSupport hφc.mul_right
  have hC : Integrable (fun x => F x * P φ x) μ :=
    (hF.continuous.mul (hP hφ)).integrable_of_hasCompactSupport hPφ.mul_left
  have hI (x : M) : φ x * H x ≤
      (1/2:ℝ) * (φ x * ΔG g ⟨e, he⟩ x) + κ * (φ x * e x) - φ x * P F x := by
    by_cases hx : x ∈ tsupport φ
    · have h := bochner_pointwise_concrete_metric g hu x
      rw [← hessTensorAt_normSq_eq_chartHessFrobeniusSq g hu x] at h
      change ΔG g ⟨e, he⟩ x = 2 * H x + 2 * _ + 2 * P F x at h
      have hr := hRic x hx (gradFun g u x)
      change -κ * e x ≤ _ at hr
      have hh : H x ≤ (1/2:ℝ) * ΔG g ⟨e, he⟩ x + κ * e x - P F x := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh (hφ0 x)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero, add_zero, sub_zero,
        le_refl]
  have hD := hint (Δ_g_contMDiff g ⟨e, he⟩).continuous
  have h := integral_mono (hint hH)
    (((hD.const_mul (1/2:ℝ)).add ((hint he.continuous).const_mul κ)).sub (hint (hP hF))) hI
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub ((hD.const_mul _).fun_add ((hint he.continuous).const_mul _)) (hint (hP hF)),
    integral_add (hD.const_mul _) ((hint he.continuous).const_mul _), integral_const_mul,
    integral_const_mul] at h
  have hswap := integral_test_laplacian_eq_integral_laplacian_test_sub_const g he hφ hφc 0
  simp only [sub_zero] at hswap
  rw [hswap] at h
  have hprod (x : M) : P (fun y => φ y * F y) x = φ x * P F x + F x * P φ x := by
    have hgrad := gradientFun_mul g (hφ.mdifferentiableAt (by simp) (x := x))
      (hF.mdifferentiableAt (by simp) (x := x))
    simp only [gradient_eq_gradFun] at hgrad
    simp only [P, hgrad, map_add, map_smul, smul_eq_mul]
  have hgreen := integral_inner_gradFun_eq_neg_integral_test_laplacian g hu (hφ.mul hF)
    hφc.mul_right
  change (∫ x, P (fun y => φ y * F y) x ∂μ) = -∫ x, (φ x * F x) * F x ∂μ at hgreen
  simp_rw [hprod, mul_assoc, ← sq] at hgreen
  rw [integral_add (hint (hP hF)) hC] at hgreen
  change (∫ x, φ x * H x ∂μ) ≤
    (1/2:ℝ) * (∫ x, ΔG g ⟨φ, hφ⟩ x * e x ∂μ) + κ * (∫ x, φ x * e x ∂μ) +
    (∫ x, φ x * (F x)^2 ∂μ) + ∫ x, F x * P φ x ∂μ
  linarith only [h, hgreen]

end DifferentialGeometry
