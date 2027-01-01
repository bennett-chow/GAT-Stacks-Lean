/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexBundleStructure
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.LinearAlgebra.Complex.Module
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Complex.Basic
public import Smoothability.Topology.VectorBundleFiberTopology

/-! # Complex scalar multiplication of smooth sections over a real base -/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace Smoothability

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]


local instance : VectorBundle ℝ F E := vectorBundle_restrictScalars ℝ ℂ F E

variable {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]

/-- Multiplication of a smooth section by a smooth complex coefficient is smooth in the
original real bundle charts, with the original complex scalar action. -/
theorem contMDiffOn_complex_smul_section {s : Set B} {f : B → ℂ} {v : ∀ x, E x}
    (hf : ContMDiffOn IB 𝓘(ℝ, ℂ) n f s)
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (v x)) s) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (f x • v x)) s := by
  let : ∀ x, IsTopologicalAddGroup (E x) :=
    vectorBundle_fiber_isTopologicalAddGroup ℂ F E
  let : ∀ x, ContinuousSMul ℝ (E x) := vectorBundle_fiber_continuousSMul ℝ F E
  have hJ := (contMDiff_complexBundleI (IB := IB) (F := F) (E := E)).contMDiffOn.clm_bundle_apply hv
  have hr := Complex.reCLM.contMDiff.comp_contMDiffOn hf
  have hi := Complex.imCLM.contMDiff.comp_contMDiffOn hf
  apply ((hr.smul_section hv).add_section (hi.smul_section hJ)).congr
  intro x _
  congr 1
  change f x • v x = (f x).re • v x + (f x).im • complexBundleI (F := F) x (v x)
  rw [complexBundleI_apply]
  exact (Complex.re_smul_add_im_smul (f x) (v x)).symm

end Smoothability
