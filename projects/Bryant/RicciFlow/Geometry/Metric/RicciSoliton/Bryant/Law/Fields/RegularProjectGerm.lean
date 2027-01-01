/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.SheetField
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Differentiating orbifold chart projections at regular lifts -/

noncomputable section
open Set Filter Bundle Manifold Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
local notation "RV" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯

/-- The projection to the smooth manifold, with an arbitrary fixed value on
singular lifts. Its germ at each regular lift is independent of that value. -/
def Atlas.regularProject (base : A.regularOpen) (p : X) (z : (A.chart p).Domain) :
    A.regularOpen := by
  classical
  exact if h : A.Regular ((A.chart p).project z) then ⟨(A.chart p).project z, h⟩ else base

@[simp] theorem Atlas.regularProject_of_regular (base : A.regularOpen) (p : X)
    (z : (A.chart p).Domain) (h : A.Regular ((A.chart p).project z)) :
    A.regularProject base p z = ⟨(A.chart p).project z, h⟩ := dite_eq_left h

theorem Atlas.regularProject_local (base : A.regularOpen) (p : X) (z : A.regularSheet p) :
    IsLocalDiffeomorphAt model model ∞ (A.regularProject base p) z.val := by
  let i : A.regularSheet p → (A.chart p).Domain := Subtype.val
  have he : A.regularProject base p ∘ i = A.sheetMap p :=
    funext fun w => A.regularProject_of_regular base p w.val w.property
  apply isLocalDiffeomorphAt_of_comp (f := i) _ (isLocalDiffeomorph_subtype_val _ z)
  rw [he]
  exact A.sheetMap_local p z

theorem Atlas.regularProject_derivative (base : A.regularOpen) (p : X) (z : A.regularSheet p)
    (a : V) : mfderiv model model (A.regularProject base p) z.val a =
      mfderiv model model (A.sheetMap p) z a := by
  let i : A.regularSheet p → (A.chart p).Domain := Subtype.val
  have he : A.regularProject base p ∘ i = A.sheetMap p :=
    funext fun w => A.regularProject_of_regular base p w.val w.property
  have H := mfderiv_comp_apply z ((A.regularProject_local base p z).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_subtype_val (I := model) (A.regularSheet p) z).mdifferentiableAt
      (by simp)) a
  change mfderiv model model (A.regularProject base p ∘ i) z a =
    mfderiv model model (A.regularProject base p) z.val (mfderiv model model i z a) at H
  rw [he] at H
  exact (congrArg (mfderiv model model (A.regularProject base p) z.val)
    (mfderiv_subtype_val_apply (I := model) (A.regularSheet p) z a).symm).trans H.symm

theorem Atlas.map_rawChartField (base : A.regularOpen) (p : X) (W : RV) (z : A.regularSheet p) :
    mfderiv model model (A.regularProject base p) z.val (A.rawChartField p W z.val) =
      W (A.sheetMap p z) :=
  (A.regularProject_derivative base p z _).trans
    ((congrArg (mfderiv model model (A.sheetMap p) z) (A.rawChartField_sheet p W z)).trans
      (mfderiv_pullTangent _ _ _ _))

/-- On overlapping sheets the inverse differential defines the same vector
in both uniformizing charts at each regular lift. -/
theorem Atlas.rawChartField_change (p q : X) (u v) (T : Change (A.chart p) (A.chart q) u v)
    (z : (A.chart p).Domain) (hz : z ∈ T.lift.source) (hr : A.Regular ((A.chart p).project z))
    (W : RV) : mfderiv model model T.lift z (A.rawChartField p W z) =
      A.rawChartField q W (T.lift z) := by
  let base : A.regularOpen := ⟨(A.chart p).project z, hr⟩
  let tz := T.lift z
  have hb := T.over_base z hz
  have hr' : A.Regular ((A.chart q).project tz) := hb ▸ hr
  have hc : A.regularProject base q ∘ T.lift =ᶠ[𝓝 z] A.regularProject base p := by
    filter_upwards [(A.regularSheet p).isOpen.mem_nhds (show z ∈ A.regularSheet p from hr),
      T.lift.open_source.mem_nhds hz] with w hw ht
    have hh := T.over_base w ht
    have hw' : A.Regular ((A.chart q).project (T.lift w)) := hh ▸ hw
    exact (A.regularProject_of_regular base q (T.lift w) hw').trans
      ((Subtype.ext hh).trans (A.regularProject_of_regular base p w hw).symm)
  let zq : A.regularSheet q := ⟨tz, hr'⟩
  let zp : A.regularSheet p := ⟨z, hr⟩
  have hdiff := hc.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp z ((A.regularProject_local base q zq).mdifferentiableAt (by simp))
    (T.lift.mdifferentiableAt (by simp) hz)] at hdiff
  let a := A.rawChartField p W z
  have he : mfderiv model model (A.regularProject base q) tz (mfderiv model model T.lift z a) =
      mfderiv model model (A.regularProject base p) z a := congrArg (fun L : V →L[ℝ] V => L a) hdiff
  apply ((A.regularProject_local base q zq).mfderivToContinuousLinearEquiv (by simp)).injective
  exact he.trans ((A.map_rawChartField base p W zp).trans
    ((congrArg (fun b : A.regularOpen => (W b : V)) (Subtype.ext hb.symm)).trans
      (A.map_rawChartField base q W zq).symm))

end BryantOrbifold
