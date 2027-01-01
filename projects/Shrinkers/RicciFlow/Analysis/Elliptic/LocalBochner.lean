/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Local Bochner inequality for the actual reference metric -/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The actual gradient depends only on the germ of its scalar input. -/
theorem gradientFun_eq_of_eventuallyEq (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M} (heq : f =ᶠ[𝓝 x] h) :
    gradientFun g f x = gradientFun g h x := by
  have hd := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) heq
  unfold gradientFun metricSharp mvfderiv
  rw [hd, heq.eq_of_nhds]
  rfl

/-- Bochner's identity and the Hessian trace inequality under an actual
pointwise Ricci lower bound. The scalar function is globally smooth here;
the following local consumer removes that auxiliary restriction. -/
theorem bochner_inequality_of_ricci_lower
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) {κ : ℝ}
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    (2 / (Module.finrank ℝ E : ℝ)) * (laplacian (LeviCivita g) g f x) ^ 2 -
        2 * κ * g.inner x (gradientFun g f x) (gradientFun g f x) +
        2 * g.inner x (gradientFun g f x)
          (gradientFun g (laplacian (LeviCivita g) g f) x) ≤
      laplacian (LeviCivita g) g
        (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) x := by
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hb := bochner_pointwise_concrete_metric g hf x
  have ht := laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g hf x
  have hW : (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) =
      normGradSqFun g f := by
    funext y
    simp only [normGradSqFun_def, gradient_eq_gradFun]
  have hL : ΔG g ⟨f, hf⟩ = laplacian (LeviCivita g) g f := by
    funext y
    exact (laplacian_levi_eq g hf y).symm
  have hLW : ΔG g ⟨normGradSqFun g f, normGradSqFun_contMDiff g hf⟩ x =
      laplacian (LeviCivita g) g (normGradSqFun g f) x :=
    (laplacian_levi_eq g (normGradSqFun_contMDiff g hf) x).symm
  rw [hL] at ht hb
  rw [hLW] at hb
  have hH : (laplacian (LeviCivita g) g f x) ^ 2 /
      (Module.finrank ℝ E : ℝ) ≤ chartHessFrobeniusSq g f x :=
    (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using ht)
  have hR := hRic (gradFun g f x)
  rw [hW]
  simp only [gradient_eq_gradFun]
  have hH₂ : (2 / (Module.finrank ℝ E : ℝ)) *
      (laplacian (LeviCivita g) g f x) ^ 2 ≤ 2 * chartHessFrobeniusSq g f x := by
    calc
      _ = 2 * ((laplacian (LeviCivita g) g f x) ^ 2 /
          (Module.finrank ℝ E : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (by norm_num)
  linarith

/-- Local smoothness of the actual gradient energy, with no assumptions away
from the indicated open set. -/
theorem gradient_energy_contMDiffOn (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) U := by
  intro x hx
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  have hWF : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (gradientFun g F y) (gradientFun g F y)) := by
    apply (normGradSqFun_contMDiff g hF).congr
    intro y
    simp only [normGradSqFun_def, gradient_eq_gradFun]
  have heq : (fun y => g.inner y (gradientFun g F y) (gradientFun g F y)) =ᶠ[𝓝 x]
      (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) := by
    filter_upwards [hFf.eventuallyEq_nhds] with y hy
    rw [gradientFun_eq_of_eventuallyEq g hy]
  exact (hWF.contMDiffAt.congr_of_eventuallyEq heq.symm).contMDiffWithinAt

/-- The Ricci--Bochner inequality needs smoothness only on the given open set
and the Ricci lower bound only at the evaluation point. -/
theorem local_bochner_inequality_of_ricci_lower
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) {κ : ℝ}
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    (2 / (Module.finrank ℝ E : ℝ)) * (laplacian (LeviCivita g) g f x) ^ 2 -
        2 * κ * g.inner x (gradientFun g f x) (gradientFun g f x) +
        2 * g.inner x (gradientFun g f x)
          (gradientFun g (laplacian (LeviCivita g) g f) x) ≤
      laplacian (LeviCivita g) g
        (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  have hLF : laplacian (LeviCivita g) g F =ᶠ[𝓝 x] laplacian (LeviCivita g) g f := by
    filter_upwards [hFf.eventuallyEq_nhds, hU.mem_nhds hx] with y hy hyU
    exact laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hf.contMDiffAt (hU.mem_nhds hyU)) hy
  have hWF : (fun y => g.inner y (gradientFun g F y) (gradientFun g F y)) =ᶠ[𝓝 x]
      (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) := by
    filter_upwards [hFf.eventuallyEq_nhds] with y hy
    rw [gradientFun_eq_of_eventuallyEq g hy]
  have hWFsmooth := gradient_energy_contMDiffOn g isOpen_univ hF.contMDiffOn
  have hWfsmooth := gradient_energy_contMDiffOn g hU hf
  have hLW := laplacian_congr_of_eventuallyEq (LeviCivita g) g
    (hWFsmooth.contMDiffAt Filter.univ_mem)
    (hWfsmooth.contMDiffAt (hU.mem_nhds hx)) hWF
  have hb := bochner_inequality_of_ricci_lower g hF x hRic
  rwa [hLF.eq_of_nhds, gradientFun_eq_of_eventuallyEq g hFf,
    gradientFun_eq_of_eventuallyEq g hLF, hLW] at hb

/-- The actual local differential inequality for a logarithmic harmonic
potential. This is the Bochner step toward the local Cheng--Yau estimate;
no cutoff or Sobolev estimate is assumed. -/
theorem local_logarithmic_bochner_inequality
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hpde : ∀ y ∈ U, laplacian (LeviCivita g) g f y =
      -g.inner y (gradientFun g f y) (gradientFun g f y))
    {x : M} (hx : x ∈ U) {κ : ℝ}
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    let W := fun y => g.inner y (gradientFun g f y) (gradientFun g f y)
    (2 / (Module.finrank ℝ E : ℝ)) * W x ^ 2 - 2 * κ * W x ≤
      laplacian (LeviCivita g) g W x +
        2 * g.inner x (gradientFun g f x) (gradientFun g W x) := by
  let W := fun y => g.inner y (gradientFun g f y) (gradientFun g f y)
  have heq : laplacian (LeviCivita g) g f =ᶠ[𝓝 x] -W := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hpde y hy
  have hW := gradient_energy_contMDiffOn g hU hf
  have hgrad : gradientFun g (laplacian (LeviCivita g) g f) x =
      -gradientFun g W x := by
    rw [gradientFun_eq_of_eventuallyEq g heq]
    exact gradientFun_neg g ((hW.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hb := local_bochner_inequality_of_ricci_lower g hU hf hx hRic
  rw [hpde x hx, hgrad, map_neg] at hb
  dsimp only [W]
  nlinarith [hb]

end RicciFlow.Analysis.Elliptic
