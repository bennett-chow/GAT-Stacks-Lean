/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularLocus
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

/-! # Smooth sheets of the regular orbifold locus

The projection of every chart is a local diffeomorphism over the regular locus.
For regular centered charts the normal coordinates also give an inverse on the
entire image of the chart.
-/

noncomputable section
open Set Filter Manifold Topology DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.Atlas
variable {X : Type*} [TopologicalSpace X] (A : Atlas X)

/-- The inverse of the centered regular parametrization in Euclidean coordinates
is a partial diffeomorphism. -/
def regularCoordinates (p : A.regularOpen) :
    PartialDiffeomorph model model A.regularOpen V ∞ where
  toPartialEquiv := (A.regularChart p).toPartialEquiv
  open_source := (A.regularChart p).open_source
  open_target := (A.regularChart p).open_target
  contMDiffOn_toFun := contMDiffOn_chart (x := p)
  contMDiffOn_invFun := contMDiffOn_chart_symm (x := p)

theorem regularParam_local (p : A.regularOpen) :
    IsLocalDiffeomorph model model ∞ (A.regularParam p) := by
  intro z
  let U := ballOpen (A.chart p.val).radius
  have hz : z.val ∈ (A.regularCoordinates p).target := by
    change z.val ∈ (A.regularChart p).target
    rw [A.regularChart_target]
    exact z.property
  have h₁ := isLocalDiffeomorph_subtype_val (I := model) U z
  have h₂ := (A.regularCoordinates p).symm.isLocalDiffeomorphAt model model ∞ hz
  apply IsLocalDiffeomorphAt.of_eventuallyEq _ (h₁.comp model A.regularOpen h₂)
  exact .of_forall fun u => (A.regularChart_symm_val p u).symm

/-- The regular part of an arbitrary ball. For a singular centered chart
this is its punctured ball. -/
def regularSheet (p : X) : TopologicalSpace.Opens (A.chart p).Domain :=
  ⟨(A.chart p).project ⁻¹' A.regularOpen, A.isOpen_regular.preimage (A.chart p).continuous_project⟩

/-- Projection of the regular part of an arbitrary ball. -/
def sheetMap (p : X) (z : A.regularSheet p) : A.regularOpen :=
  ⟨(A.chart p).project z.val, z.property⟩

/-- Each sheet projects by an ordinary local diffeomorphism at every regular lift.
The local change used here exists also when the ball is centered at a singularity. -/
theorem sheetMap_local (p : X) : IsLocalDiffeomorph model model ∞ (A.sheetMap p) := by
  intro z
  let q := A.sheetMap p z
  obtain ⟨T⟩ := A.compatible p q.val z.val (A.chart q.val).origin (A.center q.val).symm
  have h₁ := isLocalDiffeomorph_subtype_val (I := model) (A.regularSheet p) z
  have h₂ := T.lift.isLocalDiffeomorphAt model model ∞ T.source
  have hT := h₁.comp model (A.chart q.val).Domain h₂
  have hπ := hT.comp model A.regularOpen (A.regularParam_local q (T.lift z.val))
  apply IsLocalDiffeomorphAt.of_eventuallyEq _ hπ
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (T.lift.open_source.mem_nhds T.source)] with y hy
  exact Subtype.ext (T.over_base y.val hy).symm

/-- The ordinary manifold image of an injective centered chart. -/
def regularWindow (p : A.regularOpen) : TopologicalSpace.Opens A.regularOpen :=
  ⟨range (A.regularParam p), (A.isOpenEmbedding_regularParam p).isOpen_range⟩

/-- The centered parametrization regarded as a bijective smooth map to its image. -/
def paramToWindow (p : A.regularOpen) (z : (A.chart p.val).Domain) : A.regularWindow p :=
  ⟨A.regularParam p z, mem_range_self z⟩

theorem paramToWindow_local (p : A.regularOpen) :
    IsLocalDiffeomorph model model ∞ (A.paramToWindow p) := by
  intro z
  let U := A.regularWindow p
  let D := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph model U
    ⟨A.paramToWindow p z⟩
  have hx : A.regularParam p z ∈ D.target := by
    have htarget : D.target = U :=
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target ..
    rw [htarget]
    exact mem_range_self z
  have h := (A.regularParam_local p z).comp model U (D.symm.isLocalDiffeomorphAt _ _ _ hx)
  apply IsLocalDiffeomorphAt.of_eventuallyEq _ h
  exact .of_forall fun u => (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply
    model U _ (show A.regularParam p u ∈ U from mem_range_self u)).symm

/-- Genuine smooth coordinates between a regular centered ball and its image. -/
def windowDiffeomorph (p : A.regularOpen) :
    (A.chart p.val).Domain ≃ₘ⟮model, model⟯ A.regularWindow p :=
  (A.paramToWindow_local p).diffeomorphOfBijective ⟨fun _ _ h =>
    (A.isOpenEmbedding_regularParam p).injective (congrArg Subtype.val h),
    fun z => by obtain ⟨y, hy⟩ := z.property; exact ⟨y, Subtype.ext hy⟩⟩

@[simp] theorem windowDiffeomorph_apply (p : A.regularOpen) (z : (A.chart p.val).Domain) :
    A.windowDiffeomorph p z = A.paramToWindow p z := rfl

end BryantOrbifold.Atlas
