/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SmoothGramSchmidtBundle
public import Smoothability.Topology.VectorBundleFiberTopology
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Smoothability.LinearAlgebra.GramSchmidtOrientation
public import TauCeti.Topology.VectorBundle.Orientation.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-! # Smooth local orthonormal bases with the given original bundle orientation -/

public section
noncomputable section

open Bundle Filter Topology TopologicalSpace Module
open scoped Topology Manifold ContDiff

namespace Smoothability

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] {k : ℕ∞ω} [ContMDiffVectorBundle k F E IB]
  [IsContMDiffRiemannianBundle IB k F E]
  {n : ℕ} [NeZero n]

local notation "ι" => Fin n

/-- A smooth oriented Riemannian bundle of positive finite rank has genuine local
orthonormal frames, smooth in its original total space and with its given orientation. -/
theorem exists_local_smooth_oriented_orthonormalBasis
    (hF : Module.finrank ℝ F = n)
    (o : TauCeti.VectorBundleOrientation F E ι) (x : B) :
    ∃ (U : Opens B), x ∈ U ∧
      ∃ (b : ∀ y : U, OrthonormalBasis ι ℝ (E y)),
        (∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) k
          (fun y : U => TotalSpace.mk' F y.val (b y i))) ∧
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
  let v : ι → ∀ y, E y := e.localFrame b₀
  have hvr (y : B) (hy : y ∈ U) : (fun i => v i y) = r y hy := by
    funext i
    exact e.localFrame_apply_of_mem_baseSet b₀ (hUe hy)
  have hv (i : ι) : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) k
      (fun y => TotalSpace.mk' F y (v i y)) U :=
    (e.contMDiffOn_localFrame_baseSet (I := IB) k b₀ i).mono hUe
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
    have hs : ContMDiff IB (IB.prod 𝓘(ℝ, F)) k
        (fun y : (⟨U, hUopen⟩ : Opens B) => TotalSpace.mk' F y.val
          (InnerProductSpace.gramSchmidtNormed ℝ (fun j => v j y) i)) := by
      intro y
      exact contMDiffAt_subtype_iff.mpr
        ((contMDiffOn_gramSchmidtNormed_bundle hv hli i y.val y.property).contMDiffAt
          (hUopen.mem_nhds y.property))
    apply hs.congr
    intro y
    exact congrArg (TotalSpace.mk' F y.val) (hb y i)
  · intro y
    rw [show b y = InnerProductSpace.gramSchmidtOrthonormalBasis
      (Module.finrank_eq_card_basis (r y y.property)) (r y y.property) from rfl,
      InnerProductSpace.gramSchmidtOrthonormalBasis_orientation]
    change (b₀.map (e.linearEquivAt ℝ y (hUe y.property)).symm).orientation = o y
    rw [Basis.orientation_map, Basis.orientation_adjustToOrientation,
      ← (hUsub y.property).1 (hUe y.property)]
    rw [Trivialization.mapOrientation_apply, ← Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _

section ExplicitMetric

variable {E' : B → Type*} [TopologicalSpace (TotalSpace F E')]
  [∀ y, TopologicalSpace (E' y)] [∀ y, AddCommGroup (E' y)] [∀ y, Module ℝ (E' y)]
  [FiberBundle F E'] [VectorBundle ℝ F E'] [ContMDiffVectorBundle k F E' IB]

/-- The supplied smooth metric and orientation admit local smooth bases orthonormal for that
very metric, without changing either the fibre topology or the original total-space topology. -/
theorem exists_local_smooth_oriented_metricBasis
    (hF : Module.finrank ℝ F = n) (g : Bundle.ContMDiffRiemannianMetric IB k F E')
    (o : TauCeti.VectorBundleOrientation F E' ι) (x : B) :
    ∃ U : Opens B, x ∈ U ∧ ∃ b : ∀ y : U, Basis ι ℝ (E' y.val),
      (∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) k
        (fun y : U => TotalSpace.mk' F y.val (b y i))) ∧
      (∀ y : U, ∀ i j, g.inner y.val (b y i) (b y j) = if i = j then 1 else 0) ∧
      ∀ y : U, (b y).orientation = o y.val := by
  let : ∀ y, IsTopologicalAddGroup (E' y) :=
    fun y => vectorBundle_fiber_isTopologicalAddGroup ℝ F E' y
  let : ∀ y, ContinuousSMul ℝ (E' y) :=
    fun y => vectorBundle_fiber_continuousSMul ℝ F E' y
  let : ∀ y, ContinuousConstSMul ℝ (E' y) := fun y => inferInstance
  let : Bundle.RiemannianBundle E' := ⟨g.toRiemannianMetric⟩
  let : ∀ y, NormedAddCommGroup (E' y) := fun y => inferInstance
  let : ∀ y, InnerProductSpace ℝ (E' y) := fun y => inferInstance
  let : IsContMDiffRiemannianBundle IB k F E' := inferInstance
  obtain ⟨U, hx, b, hb, hbo⟩ :=
    exists_local_smooth_oriented_orthonormalBasis (IB := IB) (k := k) hF o x
  refine ⟨U, hx, fun y => (b y).toBasis, hb, ?_, hbo⟩
  intro y i j
  exact orthonormal_iff_ite.mp (b y).orthonormal i j

end ExplicitMetric
end Smoothability
