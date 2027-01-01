/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.LocalBochner
import DifferentialGeometry.Topology.Manifold.ContMDiffLogarithm

/-! # Local logarithmic equation and Bochner estimate for positive harmonic functions -/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The logarithm of an actual positive harmonic function satisfies its
nonlinear elliptic equation on precisely the original open set. -/
theorem positive_harmonic_log_equation (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hpos : ∀ y ∈ U, 0 < u y)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0)
    {x : M} (hx : x ∈ U) :
    laplacian (LeviCivita g) g (fun y => Real.log (u y)) x =
      -g.inner x (gradientFun g (fun y => Real.log (u y)) x)
        (gradientFun g (fun y => Real.log (u y)) x) := by
  have hux := (hu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hun : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hu.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hlog : ∀ᶠ z in 𝓝 (u x), DifferentiableAt ℝ Real.log z := by
    filter_upwards [isOpen_Ioi.mem_nhds (hpos x hx)] with z hz
    exact (Real.hasDerivAt_log (ne_of_gt hz)).differentiableAt
  have hlog' : DifferentiableAt ℝ (deriv Real.log) (u x) := by
    simpa only [Real.deriv_log'] using differentiableAt_inv (ne_of_gt (hpos x hx))
  have hc := laplacian_comp_of_eventually_differentiable (LeviCivita g) g
    hlog hlog' hun (gradientFun_mdiffOn g hU hu hx)
  simp only [Real.deriv_log', deriv_inv, hharm x hx, mul_zero, zero_add] at hc
  rw [hc, gradientFun_log g hux (hpos x hx)]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The local Cheng--Yau Bochner differential inequality for the actual
positive harmonic function and actual Ricci tensor. No global positivity,
global curvature bound, completeness or Sobolev hypothesis is added. -/
theorem positive_harmonic_log_bochner_inequality
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hpos : ∀ y ∈ U, 0 < u y)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0)
    {x : M} (hx : x ∈ U) {κ : ℝ}
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    let f := fun y => Real.log (u y)
    let W := fun y => g.inner y (gradientFun g f y) (gradientFun g f y)
    (2 / (Module.finrank ℝ E : ℝ)) * W x ^ 2 - 2 * κ * W x ≤
      laplacian (LeviCivita g) g W x +
        2 * g.inner x (gradientFun g f x) (gradientFun g W x) := by
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (u y)) U :=
    hu.log (fun y hy => (hpos y hy).ne')
  exact local_logarithmic_bochner_inequality g hU hf
    (fun y hy => positive_harmonic_log_equation g hU hu hpos hharm hy) hx hRic

end RicciFlow.Analysis.Elliptic
