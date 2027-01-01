/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Inverse.ScalarSubmersion
import DifferentialGeometry.Analysis.Calculus.Inverse.CoordinateDerivativeEquiv

/-! # Actual differentials of smooth scalar coordinates -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis

/-- Smoothness of both directions makes the actual derivative invertible at
every source point, not just at the center used to construct the chart. -/
theorem bijective_fderiv_of_smooth_partialHomeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E F)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) : Function.Bijective (fderiv ℝ e x) := by
  let c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he.contMDiffOn
      contMDiffOn_invFun := hei.contMDiffOn }
  exact DifferentialGeometry.Analysis.bijective_fderiv_of_partialDiffeomorph c hx

/-- In scalar-adapted coordinates the differential of the actual function,
composed with the actual inverse-chart derivative, is the first projection. -/
theorem fderiv_scalar_comp_inverse_chart {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))))
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoord : ∀ y ∈ e.target, f (e.symm y) = y 0)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ e.target)
    (hf : DifferentiableAt ℝ f (e.symm y)) :
    (fderiv ℝ f (e.symm y)).comp (fderiv ℝ e.symm y) =
      PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0 := by
  have hi := (hei.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hc : (f ∘ e.symm) =ᶠ[𝓝 y] (fun z => z 0) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact hcoord z hz
  exact ((hf.hasFDerivAt.comp y hi.hasFDerivAt).congr_of_eventuallyEq hc.symm).unique
    (PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt

end RicciFlow.Analysis
