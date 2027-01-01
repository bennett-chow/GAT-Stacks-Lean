/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalGradientKato

/-! The actual local harmonic-gradient energy is a Bochner subsolution. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Bochner's identity gives the squared-gradient subsolution using only
harmonicity and Ricci control on the open domain. -/
theorem laplacian_normGradSq_ge_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U) :
    -(2 * κ) * normGradSqFun g u x ≤
      laplacian (LeviCivita g) g (normGradSqFun g u) x := by
  have hzero : gradFun g (ΔG g ⟨u, hu⟩) x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← laplacian_levi_eq g hu]
      exact hharm y hy)
  have hb := bochner_pointwise_concrete_metric g hu x
  rw [hzero, map_zero, mul_zero, add_zero,
    ← laplacian_levi_eq g (normGradSqFun_contMDiff g hu)] at hb
  have hr := hRic x hx (gradFun g u x)
  change -κ * normGradSqFun g u x ≤ _ at hr
  have hH := chartHessFrobeniusSq_nonneg g hu x
  linarith only [hb, hr, hH]

/-- The same Bochner inequality needs no smoothness or harmonicity outside
the open domain, and applies at actual critical points. -/
theorem laplacian_normGradSq_ge_of_contMDiffOn_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U) :
    -(2 * κ) * normGradSqFun g u x ≤
      laplacian (LeviCivita g) g (normGradSqFun g u) x := by
  obtain ⟨F, hF, hFeq⟩ := exists_smooth_germ hU hx hu
  let V := U ∩ interior {y | F y = u y}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hxV : x ∈ V := ⟨hx, mem_interior_iff_mem_nhds.mpr hFeq⟩
  have hharmF (y : M) (hy : y ∈ V) : laplacian (LeviCivita g) g F y = 0 := by
    have he : F =ᶠ[𝓝 y] u := mem_interior_iff_mem_nhds.mp hy.2
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hy.1)) he]
    exact hharm y hy.1
  have heq : normGradSqFun g F =ᶠ[𝓝 x] normGradSqFun g u := by
    filter_upwards [hFeq.eventuallyEq_nhds] with y hy
    have hg : gradFun g F y = gradFun g u y := by
      simp only [gradFun_def]
      rw [hy.mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hg]
  have hh := laplacian_normGradSq_ge_of_harmonic g hF hV hharmF
    (fun y hy => hRic y hy.1) hxV
  rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g
    (normGradSqFun_contMDiff g hF).contMDiffAt
    ((contMDiffOn_inner_gradFun g hU hu hu).contMDiffAt (hU.mem_nhds hx)) heq,
    heq.self_of_nhds] at hh
  exact hh
end DifferentialGeometry
