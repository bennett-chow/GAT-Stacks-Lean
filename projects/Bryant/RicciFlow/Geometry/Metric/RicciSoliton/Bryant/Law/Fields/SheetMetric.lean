/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularSoliton
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LocalVectorTransport

/-! # Local isometry of every regular orbifold sheet -/

noncomputable section
open Set Filter Bundle Manifold Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [T2Space X] {A : Atlas X} (g : RiemannianMetric A)

/-- The regular sheet of an arbitrary chart pulls the metric on the regular
locus back to the original metric, including when the chart center is singular. -/
theorem RiemannianMetric.regularMetric_sheet (p : X) (z : A.regularSheet p) (a b : V) :
    (g.lift p).inner z.val a b = g.regularMetric.inner (A.sheetMap p z)
      (mfderiv model model (A.sheetMap p) z a) (mfderiv model model (A.sheetMap p) z b) := by
  let q := A.sheetMap p z
  obtain ⟨T⟩ := A.compatible p q.val z.val (A.chart q.val).origin (A.center q.val).symm
  let incl : A.regularSheet p → (A.chart p).Domain := Subtype.val
  have he : A.sheetMap p =ᶠ[𝓝 z] A.regularParam q ∘ T.lift ∘ incl := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (T.lift.open_source.mem_nhds T.source)] with y hy
    exact Subtype.ext (T.over_base y.val hy).symm
  have hT := (T.lift.isLocalDiffeomorphAt _ _ _ T.source).mdifferentiableAt (by simp)
  have hi := (isLocalDiffeomorph_subtype_val (I := model) (A.regularSheet p) z).mdifferentiableAt
    (by simp)
  have hd := he.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp z ((A.regularParam_local q _).mdifferentiableAt (by simp))
    (hT.comp z hi), mfderiv_comp z hT hi] at hd
  have ha (v : V) : mfderiv model model (A.sheetMap p) z v =
      mfderiv model model (A.regularParam q) (T.lift z.val)
        (mfderiv model model T.lift z.val v) := by
    have h := congrArg (fun R : V →L[ℝ] V => R v) hd
    change mfderiv model model (A.sheetMap p) z v =
      mfderiv model model (A.regularParam q) (T.lift z.val) (mfderiv model model T.lift z.val
        (mfderiv model model (Subtype.val : A.regularSheet p → (A.chart p).Domain) z v)) at h
    exact h.trans (congrArg (fun w : V => mfderiv model model (A.regularParam q) (T.lift z.val)
      (mfderiv model model T.lift z.val w)) (mfderiv_subtype_val_apply (I := model)
        (A.regularSheet p) z v))
  have hm := g.regularMetric_param q (T.lift z.val)
    (mfderiv model model T.lift z.val a) (mfderiv model model T.lift z.val b)
  have hq : A.regularParam q (T.lift z.val) = A.sheetMap p z :=
    Subtype.ext (T.over_base z.val T.source)
  let pair (q : A.regularOpen) (v w : V) : ℝ := g.regularMetric.inner q v w
  change pair (A.regularParam q (T.lift z.val)) _ _ = _ at hm
  rw [hq] at hm
  change _ = pair (A.sheetMap p z) _ _
  rw [ha, ha]
  exact (g.change_inner p q.val z.val (A.chart q.val).origin T z.val T.source a b).trans hm.symm

/-- The equation for a smooth field on the regular orbifold locus pulls back
to the chart over its entire regular sheet. -/
theorem RiemannianMetric.weightedVector_sheet (f : SmoothFunction A) (p : X)
    (W : Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯)
    (z : A.regularSheet p) :
    let F := A.sheetMap p
    let gₛ := (g.lift p).restrictOpen (A.regularSheet p)
    let fₛ : C^∞⟮model, A.regularSheet p; ℝ⟯ :=
      ⟨f.regularPotential ∘ F, f.regularPotential.contMDiff.comp (A.sheetMap_local p).contMDiff⟩
    mfderiv model model F z (weightedVectorLaplacian gₛ (-fₛ)
      (pullTangent F (A.sheetMap_local p) W) z) =
      weightedVectorLaplacian g.regularMetric (-f.regularPotential) W (F z) := by
  apply local_isometry_weightedVector _ _ _ (A.sheetMap_local p)
    (fun y a b => g.regularMetric_sheet p y a b) _ _ (fun _ => rfl)
  exact mfderiv_pullTangent _ _ W

end BryantOrbifold
