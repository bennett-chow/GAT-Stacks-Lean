/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.GramSchmidtBundle
public import Smoothability.LinearAlgebra.GramSchmidtOrientation
public import TauCeti.Topology.VectorBundle.Orientation.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-! # Continuous local orthonormal bases with the given original bundle orientation -/

public section
noncomputable section

open Bundle Filter Topology TopologicalSpace Module
open scoped Topology

namespace Smoothability

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
  {n : ℕ} [NeZero n]

local notation "ι" => Fin n

/-- A continuous oriented Riemannian bundle of positive finite rank has genuine local
orthonormal frames, continuous in its original total space and with its given orientation. -/
theorem exists_local_oriented_orthonormalBasis
    (hF : Module.finrank ℝ F = n)
    (o : TauCeti.VectorBundleOrientation F E ι) (x : B) :
    ∃ (U : Opens B), x ∈ U ∧
      ∃ (b : ∀ y : U, OrthonormalBasis ι ℝ (E y)),
        (∀ i, Continuous (fun y : U => TotalSpace.mk' F y.val (b y i))) ∧
        ∀ y : U, (b y).toBasis.orientation = o y := by
  classical
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; exact NeZero.pos n)
  have hι : Fintype.card ι = Module.finrank ℝ F := by simpa using hF.symm
  let e := trivializationAt F E x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have ho := o.eventually_mapOrientation_eq hι e hx
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp
    (ho.and (e.open_baseSet.mem_nhds hx))
  let b₀ := ((Module.finBasis ℝ F).reindex (Fintype.equivFinOfCardEq hι).symm).adjustToOrientation
    (e.mapOrientation ι hx (o x))
  have hUe : U ⊆ e.baseSet := fun y hy => (hUsub hy).2
  let r (y : B) (hy : y ∈ U) : Basis ι ℝ (E y) :=
    b₀.map (e.linearEquivAt ℝ y (hUe hy)).symm
  let v : ι → ∀ y, E y := fun i y => e.symm y (b₀ i)
  have hvr (y : B) (hy : y ∈ U) : (fun i => v i y) = r y hy := by
    funext i
    exact (e.linearEquivAt_symm_apply (R := ℝ) y (hUe hy) (b₀ i)).symm
  have hv (i : ι) : ContinuousOn (fun y => TotalSpace.mk' F y (v i y)) U :=
    e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy => ⟨hUe hy, Set.mem_univ _⟩)
  have hli (y : B) (hy : y ∈ U) : LinearIndependent ℝ (fun i => v i y) := by
    rw [hvr y hy]
    exact (r y hy).linearIndependent
  let : ∀ y, FiniteDimensional ℝ (E y) := fun y => VectorBundle.finiteDimensional ℝ F E y
  let b (y : (⟨U, hUopen⟩ : Opens B)) : OrthonormalBasis ι ℝ (E y) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis (r y y.property))
      (r y y.property)
  have hb (y : (⟨U, hUopen⟩ : Opens B)) (i : ι) :
      b y i = InnerProductSpace.gramSchmidtNormed ℝ (fun j => v j y) i := by
    rw [hvr y y.property]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_apply _
      (LinearIndependent.ne_zero i
        (InnerProductSpace.gramSchmidtNormed_linearIndependent (r y y.property).linearIndependent))
  refine ⟨⟨U, hUopen⟩, hxU, b, ?_, ?_⟩
  · intro i
    apply (continuousOn_gramSchmidtNormed_bundle hv hli i).domRestrict.congr
    intro y
    exact congrArg (TotalSpace.mk' F y.val) (hb y i).symm
  · intro y
    rw [show b y = InnerProductSpace.gramSchmidtOrthonormalBasis
      (Module.finrank_eq_card_basis (r y y.property)) (r y y.property) from rfl,
      InnerProductSpace.gramSchmidtOrthonormalBasis_orientation]
    change (b₀.map (e.linearEquivAt ℝ y (hUe y.property)).symm).orientation = o y
    rw [Basis.orientation_map, Basis.orientation_adjustToOrientation,
      ← (hUsub y.property).1 (hUe y.property)]
    rw [Trivialization.mapOrientation_apply, ← Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _

end Smoothability
