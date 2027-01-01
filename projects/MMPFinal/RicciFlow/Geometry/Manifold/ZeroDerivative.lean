/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Zero manifold derivative and local constancy

A differentiable map from a boundaryless real manifold to a normed real vector
space with zero derivative is locally constant. No metric on the manifold,
compactness, finite dimension or completeness is needed.
-/

open Set Filter
open scoped Manifold Topology
open DifferentialGeometry

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vanishing of the actual vector-valued manifold derivative implies local constancy. -/
theorem isLocallyConstant_of_mvfderiv_eq_zero {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) (hdf : ∀ x, mvfderiv I f x = 0) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).2
  intro x
  let z0 : E := extChartAt I x x
  have htarget : (extChartAt I x).target ∈ 𝓝 z0 :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp htarget
  let B : Set E := Metric.ball z0 r
  let q : E → F := f ∘ (extChartAt I x).symm
  have hBtarget : B ⊆ (extChartAt I x).target := hball
  have hsymm {z : E} (hz : z ∈ B) :
      MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm (hBtarget hz)).mdifferentiableAt
      (by simp [I.range_eq_univ])
  have hqdiff : DifferentiableOn ℝ q B := by
    intro z hz
    exact ((hf _).comp z (hsymm hz)).differentiableAt.differentiableWithinAt
  have hqderiv : ∀ z ∈ B, fderiv ℝ q z = 0 := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro w
    let v : TangentSpace 𝓘(ℝ, E) z :=
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm w
    have hchain := mvfderiv_comp_apply z (hf _) (hsymm hz) v
    rw [hdf, zero_apply] at hchain
    have hmodel := mvfderiv_model_apply_eq_fderiv (f := q) v
    rw [hchain] at hmodel
    have hv : tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z v = w :=
      ContinuousLinearEquiv.apply_symm_apply _ w
    rw [hv] at hmodel
    exact hmodel.symm
  have hconst : ∀ z ∈ B, q z = q z0 := by
    intro z hz
    exact (convex_ball z0 r).is_const_of_fderivWithin_eq_zero hqdiff
      (fun y hy => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, hqderiv y hy]) hz
      (Metric.mem_ball_self hr)
  have hpre : (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' B ∈ 𝓝 x :=
    (isOpen_extChartAt_preimage' x Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  filter_upwards [hpre] with y hy
  have hyright : (extChartAt I x).symm (extChartAt I x y) = y :=
    (extChartAt I x).left_inv hy.1
  have hxright : (extChartAt I x).symm z0 = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  simpa only [q, Function.comp_apply, hyright, hxright] using hconst _ hy.2

/-- On a preconnected manifold, a differentiable map with zero derivative is constant. -/
theorem eq_of_mvfderiv_eq_zero [PreconnectedSpace M] {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) (hdf : ∀ x, mvfderiv I f x = 0) (x y : M) :
    f x = f y :=
  (isLocallyConstant_of_mvfderiv_eq_zero hf hdf).apply_eq_of_preconnectedSpace x y

end Manifold
