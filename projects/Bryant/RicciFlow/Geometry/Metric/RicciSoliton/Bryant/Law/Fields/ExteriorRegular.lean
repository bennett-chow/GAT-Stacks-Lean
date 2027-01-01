/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.SheetMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.FieldRestriction
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Isometric identification of the given exterior with a regular open submanifold -/

noncomputable section
open Set Filter Bundle Manifold Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.SmoothExterior
variable {X : Type*} [TopologicalSpace X] [T2Space X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  (E : SmoothExterior g f N)

/-- The ordinary exterior as an open submanifold of the full regular locus. -/
def toRegular (y : N) : A.regularOpen :=
  ⟨E.project y, E.regular _ (E.project.map_source (E.mem_source y))⟩

omit [T2Space X] in
theorem toRegular_injective : Function.Injective E.toRegular := fun _ _ h =>
  E.project.injOn (E.mem_source _) (E.mem_source _) (congrArg Subtype.val h)

omit [T2Space X] in
theorem mem_range_toRegular (x : A.regularOpen) :
    x ∈ range E.toRegular ↔ E.threshold < f x.val := by
  constructor
  · rintro ⟨y, rfl⟩
    have H := E.project.map_source (E.mem_source y)
    rwa [E.target_eq] at H
  · intro h
    have hx : x.val ∈ E.project.target := E.target_eq ▸ h
    exact ⟨E.project.symm x.val, Subtype.ext (E.project.right_inv hx)⟩

omit [T2Space X] in
private theorem comp_param (q : A.regularOpen) (z : (A.chart q.val).Domain)
    (hz : (A.chart q.val).project z ∈ E.project.target) :
    E.toRegular ∘ (E.project.symm ∘ (A.chart q.val).project) =ᶠ[𝓝 z] A.regularParam q := by
  filter_upwards [(A.chart q.val).continuous_project.continuousAt.preimage_mem_nhds
    (E.project.open_target.mem_nhds hz)] with w hw
  exact Subtype.ext (E.project.right_inv hw)

omit [T2Space X] in
theorem toRegular_local : IsLocalDiffeomorph model model ∞ E.toRegular := by
  intro y
  let q := E.toRegular y
  let z := (A.chart q.val).origin
  have hz : (A.chart q.val).project z ∈ E.project.target := by
    rw [A.center]
    exact E.project.map_source (E.mem_source y)
  let F := E.project.symm ∘ (A.chart q.val).project
  have he : F z = y := (congrArg E.project.symm (A.center q.val)).trans
    (E.project.left_inv (E.mem_source y))
  rw [← he]
  exact isLocalDiffeomorphAt_of_comp (IsLocalDiffeomorphAt.of_eventuallyEq
    (E.comp_param q z hz) (A.regularParam_local q z)) (E.coordinates q.val z hz)

/-- The given exterior metric equals the pullback of the metric on the whole
regular locus under the actual coordinate identification. -/
theorem toRegular_metric (y : N) (a b : V) : E.metric.inner y a b =
    g.regularMetric.inner (E.toRegular y) (mfderiv model model E.toRegular y a)
      (mfderiv model model E.toRegular y b) := by
  let q := E.toRegular y
  let z := (A.chart q.val).origin
  let F := E.project.symm ∘ (A.chart q.val).project
  have hz : (A.chart q.val).project z ∈ E.project.target := by
    rw [A.center]
    exact E.project.map_source (E.mem_source y)
  have hF := E.coordinates q.val z hz
  have he : F z = y := (congrArg E.project.symm (A.center q.val)).trans
    (E.project.left_inv (E.mem_source y))
  let B := hF.mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨v, hv⟩ := B.surjective a
  obtain ⟨w, hw⟩ := B.surjective b
  let dF := mfderiv model model F z
  change dF v = a at hv
  change dF w = b at hw
  have hD := (E.comp_param q z hz).mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp z ((E.toRegular_local _).mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp))] at hD
  have hlin (t : V) : mfderiv model model E.toRegular (F z) (dF t) =
      mfderiv model model (A.regularParam q) z t := congrArg (fun L : V →L[ℝ] V => L t) hD
  have left := E.inner q.val z hz v w
  let P (y : N) (u v : V) := E.metric.inner y u v
  change _ = P (F z) (dF v) (dF w) at left
  have left' := left.trans ((congrArg (fun n : N => P n (dF v) (dF w)) he).trans
    (congrArg₂ (P y) (show (dF v : V) = a from hv) (show (dF w : V) = b from hw)))
  let R (y : A.regularOpen) (u v : V) := g.regularMetric.inner y u v
  have right := g.regularMetric_param q z v w
  change R (A.regularParam q z) _ _ = _ at right
  have hg : A.regularParam q z = E.toRegular (F z) := (E.comp_param q z hz).self_of_nhds.symm
  let D (n : N) (v : V) : V := mfderiv model model E.toRegular n v
  let B' (q : N) (u v : V) := R (E.toRegular q) (D q u) (D q v)
  have right' : B' (F z) (dF v) (dF w) = (g.lift q.val).inner z v w :=
    ((congrArg₂ (R (E.toRegular (F z))) (hlin v) (hlin w)).trans
      ((congrArg (fun q' => R q' (mfderiv model model (A.regularParam q) z v)
        (mfderiv model model (A.regularParam q) z w)) hg.symm).trans right))
  exact left'.symm.trans (right'.symm.trans ((congrArg (fun n : N => B' n (dF v) (dF w)) he).trans
    (congrArg₂ (B' y) (show (dF v : V) = a from hv) (show (dF w : V) = b from hw))))

end BryantOrbifold.SmoothExterior
