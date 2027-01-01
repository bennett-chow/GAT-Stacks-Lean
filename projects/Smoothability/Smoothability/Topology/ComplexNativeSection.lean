/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexBundleSection
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Complex scalars on native smooth sections over a real base

The carrier, atlas, total-space topology, addition, and real scalar action are
the original ones. Complex multiplication preserves native smoothness by the
accepted original bundle-section theorem. No norm or completion is introduced.
-/

public section
noncomputable section
open Bundle
open scoped Bundle Manifold ContDiff

namespace Smoothability.ComplexNativeSection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]

/-- Pointwise complex multiplication on the same native real-base section type. -/
instance complexSMul : SMul ℂ (ContMDiffSection I F n V) where
  smul z s := ⟨fun x => z • s x, by
    apply contMDiffOn_univ.mp
    exact contMDiffOn_complex_smul_section (IB := I) (F := F) (E := V)
      (s := Set.univ) (contMDiffOn_const (c := z)) s.contMDiff.contMDiffOn⟩

/-- The complex action evaluates to the original complex action on each fibre. -/
@[simp] theorem complex_smul_apply (z : ℂ) (s : ContMDiffSection I F n V) (x : B) :
    (z • s) x = z • s x := rfl

/-- The native additive group becomes a complex module, with unchanged sections. -/
instance complexModule : Module ℂ (ContMDiffSection I F n V) :=
  ContMDiffSection.coe_injective.module ℂ (ContMDiffSection.coeAddHom I F n V)
    (fun _ _ => rfl)

/-- Restricting the new complex action recovers the existing real action. -/
instance realComplexScalarTower : IsScalarTower ℝ ℂ (ContMDiffSection I F n V) where
  smul_assoc a z s := by
    apply ContMDiffSection.ext
    intro x
    exact smul_assoc a z (s x)

/-- Evaluation of an original native section is complex linear. -/
@[expose] def evaluation (x : B) : ContMDiffSection I F n V →ₗ[ℂ] V x where
  toFun := fun s => s x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

end Smoothability.ComplexNativeSection
