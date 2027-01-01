/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientKato

/-! The regularized gradient-length subsolution uses only local harmonicity. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Positive regularization of an actual local gradient length is locally smooth. -/
theorem contMDiffOn_regularized_gradient_norm
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt (ε + normGradSqFun g u y)) U := by
  have he := contMDiffOn_inner_gradFun g hU hu hu
  intro x hx
  have hp : 0 < ε + normGradSqFun g u x :=
    add_pos_of_pos_of_nonneg hε (normGradSqFun_nonneg g u x)
  have hea : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => ε + normGradSqFun g u y) x :=
    contMDiffAt_const.add (he.contMDiffAt (hU.mem_nhds hx))
  exact ((Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp x hea).contMDiffWithinAt

/-- Kato's actual regularized gradient-length subsolution on an open domain,
with no smoothness or harmonicity assumption outside that domain. -/
theorem laplacian_regularized_gradient_norm_ge_of_contMDiffOn_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hRic : ricciBoundedBelowOn g U (-κ))
    {x : M} (hx : x ∈ U) :
    -κ * Real.sqrt (ε + normGradSqFun g u x) ≤
      laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + normGradSqFun g u y)) x := by
  obtain ⟨F, hF, hFeq⟩ := exists_smooth_germ hU hx hu
  let V := U ∩ interior {y | F y = u y}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hxV : x ∈ V := ⟨hx, mem_interior_iff_mem_nhds.mpr hFeq⟩
  have hharmF (y : M) (hy : y ∈ V) : laplacian (LeviCivita g) g F y = 0 := by
    have he : F =ᶠ[𝓝 y] u := mem_interior_iff_mem_nhds.mp hy.2
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hy.1)) he]
    exact hharm y hy.1
  have hqF := contMDiff_sqrt_pos_add (normGradSqFun g F) (normGradSqFun_contMDiff g hF)
    (normGradSqFun_nonneg g F) hε
  have hqu := contMDiffOn_regularized_gradient_norm g hU hu hε
  have hqeq : (fun y => Real.sqrt (ε + normGradSqFun g F y)) =ᶠ[𝓝 x]
      fun y => Real.sqrt (ε + normGradSqFun g u y) := by
    filter_upwards [hFeq.eventuallyEq_nhds] with y hy
    have hgrad : gradFun g F y = gradFun g u y := by
      simp only [gradFun_def]
      rw [hy.mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hgrad]
  have hh := laplacian_regularized_gradient_norm_ge_of_harmonic g hF hV hharmF
    hκ hε (fun y hy => hRic y hy.1) hxV
  have hvalue : Real.sqrt (ε + normGradSqFun g F x) =
      Real.sqrt (ε + normGradSqFun g u x) := hqeq.self_of_nhds
  rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hqF.contMDiffAt
    (hqu.contMDiffAt (hU.mem_nhds hx)) hqeq, hvalue] at hh
  exact hh
end DifferentialGeometry
