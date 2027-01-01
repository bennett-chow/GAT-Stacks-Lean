/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.BochnerEstimate
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift

/-! The radial Poisson Bochner inequality for the intrinsic difference Hess b − 2g. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The squared invariant error in the radial Hessian differs from the usual Hessian
energy by a constant on each constant-Laplacian region. -/
theorem normSq_radial_hessian_error_eq (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {b : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U)
    {c : ℝ} {x : M} (hx : x ∈ U) (hΔ : laplacian (LeviCivita g) g b x = c) :
    normSq0S g x 2 (hessTensorAt g b x - (2 : ℝ) • metricTensor0S g x) =
      normSq0S g x 2 (hessTensorAt g b x) - 4 * c + 4 * (Module.finrank ℝ E : ℝ) := by
  rw [normSq0S_sub_smul_metricTensor0S, ← lap_eq_hess_on g hU hb hx, hΔ]
  ring

private theorem smooth_poisson_bochner [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    {U : Set M} (hU : IsOpen U) {c κ : ℝ} (hΔ : ∀ y ∈ U, laplacian (LeviCivita g) g b y = c)
    (hc : 2 * (Module.finrank ℝ E : ℝ) ≤ c) (hRic : ricciBoundedBelowOn g U (-κ))
    {x : M} (hx : x ∈ U) :
    normSq0S g x 2 (hessTensorAt g b x - (2 : ℝ) • metricTensor0S g x) ≤
      (1 / 2 : ℝ) * laplacian (LeviCivita g) g (fun y => normGradSqFun g b y - 4 * b y) x +
      κ * normGradSqFun g b x := by
  let e := normGradSqFun g b
  have he := normGradSqFun_contMDiff g hb
  have hloc : ΔG g ⟨b, hb⟩ =ᶠ[𝓝 x] fun _ => c :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun y hy =>
      (laplacian_levi_eq g hb y).symm.trans (hΔ y hy)
  have hh : gradFun g (ΔG g ⟨b, hb⟩) x = 0 := by
    have hcc : gradFun g (ΔG g ⟨b, hb⟩) x = gradFun g (fun _ => c) x := by
      simp only [gradFun_def]
      rw [hloc.mfderiv_eq]
      rfl
    rw [hcc, Geometry.Operator.gradFun_const]
  have hB := bochner_pointwise_concrete_metric g hb x
  rw [hh, map_zero, mul_zero, add_zero, ← hessTensorAt_normSq_eq_chartHessFrobeniusSq g hb,
    ← laplacian_levi_eq g he x] at hB
  have hr := hRic x hx (gradFun g b x)
  change -κ * e x ≤ _ at hr
  have hscale := laplacian_smul_at (LeviCivita g) g 4
    (Eventually.of_forall (hb.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g (hb.contMDiffAt (x := x))).mdifferentiableAt (by simp))
  have hE : laplacian (LeviCivita g) g (fun y => e y - 4 * b y) x =
      laplacian (LeviCivita g) g e x - 4 * c := by
    have he' : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := he
    have hmul : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => 4 * b y) := contMDiff_const.mul hb
    rw [laplacian_sub_at_of_contMDiffAt _ _ he'.contMDiffAt hmul.contMDiffAt]
    change _ - laplacian _ _ ((4 : ℝ) • b) _ = _
    rw [hscale, hΔ x hx]
  rw [normSq_radial_hessian_error_eq g hU hb.contMDiffOn hx (hΔ x hx)]
  change _ ≤ 1 / 2 * laplacian _ _ (fun y => e y - 4 * b y) x + κ * e x
  rw [hE]
  change laplacian _ _ e x = _ at hB
  linarith only [hB, hr, hc]

/-- With Δb≥2n constant locally, the radial Hessian error is bounded by the Laplacian
of the scalar error |∇b|²−4b and the actual Ricci lower bound. -/
theorem radial_poisson_bochner_on [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {b : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U)
    {c κ : ℝ} (hΔ : ∀ y ∈ U, laplacian (LeviCivita g) g b y = c)
    (hc : 2 * (Module.finrank ℝ E : ℝ) ≤ c) (hRic : ricciBoundedBelowOn g U (-κ))
    {x : M} (hx : x ∈ U) :
    normSq0S g x 2 (hessTensorAt g b x - (2 : ℝ) • metricTensor0S g x) ≤
      (1 / 2 : ℝ) * laplacian (LeviCivita g) g (fun y => normGradSqFun g b y - 4 * b y) x +
      κ * normGradSqFun g b x := by
  obtain ⟨F, hF, heq⟩ := exists_smooth_germ hU hx hb
  let V := U ∩ interior {y | F y = b y}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hxV : x ∈ V := ⟨hx, mem_interior_iff_mem_nhds.mpr heq⟩
  have hloc (y : M) (hy : y ∈ V) : F =ᶠ[𝓝 y] b := mem_interior_iff_mem_nhds.mp hy.2
  have hΔF (y : M) (hy : y ∈ V) : laplacian (LeviCivita g) g F y = c :=
    (laplacian_congr_of_eventuallyEq _ _ hF.contMDiffAt
      (hb.contMDiffAt (hU.mem_nhds hy.1)) (hloc y hy)).trans (hΔ y hy.1)
  have H := smooth_poisson_bochner g hF hV hΔF hc (ricciBoundedBelowOn_mono inter_subset_left hRic)
    hxV
  have hgrad (y : M) (hy : y ∈ V) : gradFun g F y = gradFun g b y := by
    simp only [gradFun_def]
    rw [(hloc y hy).mfderiv_eq]
    rfl
  have hHess : hessTensorAt g F x = hessTensorAt g b x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g heq]
  have hE (y : M) (hy : y ∈ V) : normGradSqFun g F y = normGradSqFun g b y := by
    simp only [normGradSqFun_def, hgrad y hy]
  have hcal : (fun y => normGradSqFun g F y - 4 * F y) =ᶠ[𝓝 x]
      (fun y => normGradSqFun g b y - 4 * b y) := by
    filter_upwards [hV.mem_nhds hxV, heq] with y hy hfy
    rw [hE y hy, hfy]
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => normGradSqFun g F y - 4 * F y) :=
    (normGradSqFun_contMDiff g hF).sub (contMDiff_const.mul hF)
  rw [hHess, hE x hxV, laplacian_congr_of_eventuallyEq _ _ hsm.contMDiffAt
    (hsm.contMDiffAt.congr_of_eventuallyEq hcal.symm) hcal] at H
  exact H

end DifferentialGeometry
