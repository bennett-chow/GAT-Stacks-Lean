/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.EndChart

/-! # The smooth manifold consisting of all regular orbifold points

A centered chart at a regular point projects injectively onto an open set
of regular points. The resulting ordinary manifold charts have smooth
transition maps because they agree locally with the given orbifold changes.
-/

noncomputable section
open Set Filter Manifold Topology
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.Atlas
variable {X : Type*} [TopologicalSpace X] (A : Atlas X)

/-- The open set of points with trivial isotropy. -/
def regularOpen : TopologicalSpace.Opens X := ⟨{x | A.Regular x}, A.isOpen_regular⟩

/-- Every point in a chart centered at a regular point is regular. -/
theorem regular_image (p : A.regularOpen) (z : (A.chart p.val).Domain) :
    A.Regular ((A.chart p.val).project z) := by
  by_cases h : (A.chart p.val).project z = p.val
  · rw [h]
    exact p.property
  · exact A.regular_away_from_center p.val z h

/-- The centered parametrization taking values in the whole regular locus. -/
def regularParam (p : A.regularOpen) (z : (A.chart p.val).Domain) : A.regularOpen :=
  ⟨(A.chart p.val).project z, A.regular_image p z⟩

theorem isOpenEmbedding_regularParam (p : A.regularOpen) :
    IsOpenEmbedding (A.regularParam p) :=
  .of_continuous_injective_isOpenMap ((A.chart p.val).continuous_project.subtype_mk _)
    (fun _ _ h => A.injective_project_of_regular p.val p.property (congrArg Subtype.val h))
    ((A.chart p.val).open_project.codRestrict _)

/-- The ordinary Euclidean chart at a regular point, using its entire
uniformizing ball. -/
def regularChart (p : A.regularOpen) : OpenPartialHomeomorph A.regularOpen V := by
  let _ : Nonempty (A.chart p.val).Domain := ⟨(A.chart p.val).origin⟩
  exact ((A.isOpenEmbedding_regularParam p).toOpenPartialHomeomorph _).symm.trans
    ((ballOpen (A.chart p.val).radius).openPartialHomeomorphSubtypeCoe inferInstance)

@[simp] theorem regularChart_param (p : A.regularOpen) (u : (A.chart p.val).Domain) :
    A.regularChart p (A.regularParam p u) = u.val := by
  simp only [regularChart, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]

@[simp] theorem regularChart_symm_val (p : A.regularOpen) (u : (A.chart p.val).Domain) :
    (A.regularChart p).symm u.val = A.regularParam p u := by
  simp only [regularChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_symm]
  let _ : Nonempty (A.chart p.val).Domain := ⟨(A.chart p.val).origin⟩
  exact congrArg (A.regularParam p)
    (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv (f := Subtype.val)
      (ballOpen (A.chart p.val).radius).isOpen.isOpenEmbedding_subtypeVal (x := u))

@[simp] theorem regularChart_source (p : A.regularOpen) :
    (A.regularChart p).source = range (A.regularParam p) := by
  simp [regularChart]

@[simp] theorem regularChart_target (p : A.regularOpen) :
    (A.regularChart p).target = ballOpen (A.chart p.val).radius := by
  simp [regularChart]

/-- Ordinary manifold coordinate atlas on the regular locus. -/
instance regularCharted : ChartedSpace V A.regularOpen where
  atlas := range A.regularChart
  chartAt := A.regularChart
  mem_chart_source p := by
    rw [A.regularChart_source]
    exact ⟨(A.chart p.val).origin, Subtype.ext (A.center p.val)⟩
  chart_mem_atlas p := mem_range_self p

/-- In regular charts the coordinate change agrees locally with the given
smooth change of uniformizing balls. -/
theorem regular_transition (p q : A.regularOpen) :
    ContDiffOn ℝ ∞ ((A.regularChart p).symm.trans (A.regularChart q))
      ((A.regularChart p).symm.trans (A.regularChart q)).source := by
  intro x hx
  change x ∈ (A.regularChart p).target ∧
    (A.regularChart p).symm x ∈ (A.regularChart q).source at hx
  have hdom : x ∈ ballOpen (A.chart p.val).radius := by
    change x ∈ (ballOpen (A.chart p.val).radius : Set V)
    rw [← A.regularChart_target]
    exact hx.1
  let z : (A.chart p.val).Domain := ⟨x, hdom⟩
  have hreg : A.regularParam p z ∈ range (A.regularParam q) := by
    rw [← A.regularChart_source, ← A.regularChart_symm_val]
    exact hx.2
  obtain ⟨w, hw⟩ := hreg
  obtain ⟨T⟩ := A.compatible p.val q.val z w (congrArg Subtype.val hw.symm)
  apply ContDiffAt.contDiffWithinAt
  apply ContMDiffAt.contDiffAt
  change ContMDiffAt model model ∞ _ z.val
  apply contMDiffAt_subtype_iff.mp
  have hT := T.lift.contMDiffOn_toFun.contMDiffAt (T.lift.open_source.mem_nhds T.source)
  have hval := contMDiff_subtype_val (I := model) (n := ∞) (U := ballOpen (A.chart q.val).radius)
  apply (hval.contMDiffAt.comp z hT).congr_of_eventuallyEq
  filter_upwards [T.lift.open_source.mem_nhds T.source] with u hu
  have h : A.regularParam q (T.lift u) = A.regularParam p u := Subtype.ext (T.over_base u hu)
  change A.regularChart q ((A.regularChart p).symm u.val) = (T.lift u).val
  rw [A.regularChart_symm_val, ← h, A.regularChart_param]

instance regularManifold : IsManifold model ∞ A.regularOpen := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, range_id, inter_univ, id_eq] using A.regular_transition p q

end BryantOrbifold.Atlas
