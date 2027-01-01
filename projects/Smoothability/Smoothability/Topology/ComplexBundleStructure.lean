/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SmoothVectorBundleRestrictScalars
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Complex.Basic
public import Smoothability.Topology.VectorBundleFiberTopology

/-! # The smooth complex-structure endomorphism of a complex vector bundle -/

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
  [FiberBundle F E] [hV : VectorBundle ℂ F E]

include hV

local instance : VectorBundle ℝ F E := vectorBundle_restrictScalars ℝ ℂ F E

/-- Multiplication by the original complex unit as an endomorphism of the real fibre. -/
@[expose] def complexBundleI (x : B) : E x →L[ℝ] E x :=
  let e := (trivializationAt F E x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt F E x)
  (e.symm.toContinuousLinearMap.comp
    ((Complex.I • ContinuousLinearMap.id ℂ F).comp e.toContinuousLinearMap)).restrictScalars ℝ

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
/-- This map is exactly multiplication by the original complex scalar, on the same fibre. -/
theorem complexBundleI_apply (x : B) (v : E x) :
    complexBundleI (F := F) (E := E) x v = Complex.I • v := by
  let e := (trivializationAt F E x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt F E x)
  change e.symm (Complex.I • e v) = Complex.I • v
  rw [map_smul, e.symm_apply_apply]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
/-- The original complex structure squares to minus the identity on each original fibre. -/
theorem complexBundleI_sq (x : B) (v : E x) :
    complexBundleI (F := F) (E := E) x (complexBundleI (F := F) (E := E) x v) = -v := by
  rw [complexBundleI_apply, complexBundleI_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

variable {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]

/-- The complex-structure endomorphism is smooth in the original scalar-restricted bundle atlas. -/
theorem contMDiff_complexBundleI :
    let _ : ∀ x, IsTopologicalAddGroup (E x) :=
      vectorBundle_fiber_isTopologicalAddGroup ℂ F E
    let _ : ∀ x, ContinuousSMul ℝ (E x) := vectorBundle_fiber_continuousSMul ℝ F E
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x : B => TotalSpace.mk' (F →L[ℝ] F) x (complexBundleI (F := F) (E := E) x)) := by
  let : ∀ x, IsTopologicalAddGroup (E x) :=
    vectorBundle_fiber_isTopologicalAddGroup ℂ F E
  let : ∀ x, ContinuousSMul ℝ (E x) := vectorBundle_fiber_continuousSMul ℝ F E
  dsimp only
  intro x
  let e := trivializationAt F E x
  have hlocal : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun y : B => TotalSpace.mk' (F →L[ℝ] F) y (complexBundleI (F := F) (E := E) y))
      e.baseSet := by
    rw [Trivialization.contMDiffOn_section_iff (F := F →L[ℝ] F)
      (E := fun y => E y →L[ℝ] E y) (trivializationAt _ _ x)
      e.open_baseSet (by simp [e, hom_trivializationAt_baseSet])]
    refine (contMDiffOn_const (c :=
      (Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ)).congr fun y hy => ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_apply, ContinuousLinearMap.id_apply, complexBundleI_apply]
    change e.continuousLinearMapAt ℝ y (Complex.I • e.symmL ℝ y v) = Complex.I • v
    have heq (w : E y) : e.continuousLinearMapAt ℝ y w =
        e.continuousLinearMapAt ℂ y w := by
      rw [e.continuousLinearMapAt_apply_of_mem ℝ hy,
        e.continuousLinearMapAt_apply_of_mem ℂ hy]
    rw [heq]
    have hsymm : e.symmL ℝ y v = e.symmL ℂ y v := by
      rw [e.symmL_apply hy, e.symmL_apply hy]
    rw [hsymm]
    rw [map_smul]
    congr 1
    exact e.continuousLinearMapAt_symmL hy v
  exact hlocal.contMDiffAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x))

end Smoothability
