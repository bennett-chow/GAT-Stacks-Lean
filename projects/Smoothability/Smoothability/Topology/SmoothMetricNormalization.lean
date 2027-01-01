/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Smoothability.Topology.VectorBundleFiberTopology

/-! # Smooth normalization with the given original bundle metric

The scalar is evaluated from the given metric, without installing another fibre topology or
inner-product structure. Nonvanishing is required only on the indicated set. These statements
apply to genuine sections of the original total space, including the original tangent bundle.
-/

public section
noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff

namespace Smoothability

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞ω} {U : Set B} {v w : ∀ x, E x}

/-- Evaluation of the given smooth metric on two original smooth sections is smooth. -/
theorem contMDiffOn_metric_inner_apply (g : ContMDiffRiemannianMetric IB n F E)
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v x)) U)
    (hw : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (w x)) U) :
    ContMDiffOn IB 𝓘(ℝ) n (fun x => g.inner x (v x) (w x)) U := by
  intro x hx
  have h : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ)) n
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) y
        (g.inner y (v y) (w y))) U x :=
    (g.contMDiff x).contMDiffWithinAt.clm_bundle_apply₂ (hv x hx) (hw x hx)
  simp only [contMDiffWithinAt_totalSpace] at h
  exact h.2

/-- The reciprocal normalization factor is smooth wherever the original section is nonzero.
Its denominator is positive by the positive-definiteness field of the given metric. -/
theorem contMDiffOn_metric_inverse_sqrt (g : ContMDiffRiemannianMetric IB n F E)
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v x)) U)
    (hv0 : ∀ x ∈ U, v x ≠ 0) :
    ContMDiffOn IB 𝓘(ℝ) n
      (fun x => (Real.sqrt (g.inner x (v x) (v x)))⁻¹) U := by
  have hi := contMDiffOn_metric_inner_apply g hv hv
  intro x hx
  have hp : 0 < g.inner x (v x) (v x) := g.pos x (v x) (hv0 x hx)
  have hs := (Real.contDiffAt_sqrt (ne_of_gt hp)).contMDiffAt.comp_contMDiffWithinAt
    x (hi x hx)
  exact hs.inv₀ (ne_of_gt (Real.sqrt_pos.2 hp))

/-- Normalizing a nonvanishing smooth section by the given metric is smooth as an exact
map to the ORIGINAL total space. No smooth frame, rank, or compactness premise is supplied. -/
theorem contMDiffOn_metric_normalize (g : ContMDiffRiemannianMetric IB n F E)
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v x)) U)
    (hv0 : ∀ x ∈ U, v x ≠ 0) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x
        ((Real.sqrt (g.inner x (v x) (v x)))⁻¹ • v x)) U := by
  let : ∀ x, IsTopologicalAddGroup (E x) :=
    fun x => vectorBundle_fiber_isTopologicalAddGroup ℝ F E x
  let : ∀ x, ContinuousSMul ℝ (E x) :=
    fun x => vectorBundle_fiber_continuousSMul ℝ F E x
  exact (contMDiffOn_metric_inverse_sqrt g hv hv0).smul_section hv

/-- The same normalization has squared length one for the given metric itself. -/
theorem metric_normalize_inner_self (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) (z : E x) (hz : z ≠ 0) :
    g.inner x ((Real.sqrt (g.inner x z z))⁻¹ • z)
      ((Real.sqrt (g.inner x z z))⁻¹ • z) = 1 := by
  have hp : 0 < g.inner x z z := g.pos x z hz
  let r := Real.sqrt (g.inner x z z)
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hs : r * r = g.inner x z z := Real.mul_self_sqrt hp.le
  change g.inner x (r⁻¹ • z) (r⁻¹ • z) = 1
  simp only [map_smul, smul_apply, smul_eq_mul]
  calc
    r⁻¹ * (r⁻¹ * g.inner x z z) = r⁻¹ * (r⁻¹ * (r * r)) :=
      congrArg (fun a : ℝ => r⁻¹ * (r⁻¹ * a)) hs.symm
    _ = 1 := by rw [inv_mul_cancel_left₀ hr, inv_mul_cancel₀ hr]

end Smoothability
