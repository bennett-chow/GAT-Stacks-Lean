/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Product

/-! Joint levels of horizontal coordinates and squared distance on the model in Theorem 5.12. -/

noncomputable section

open Set WithLp

namespace Metric.SplitCone

variable {k : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]

/-- A level of the Euclidean projection and the actual squared vertex distance. -/
def jointLevel (s : EuclideanSpace ℝ (Fin k)) (a : ℝ) : Set (SplitCone k Z) :=
  {x | x.fst = s ∧ dist x vertex ^ 2 = a}

omit [CompactSpace Z] in
theorem isClosed_jointLevel (s : EuclideanSpace ℝ (Fin k)) (a : ℝ) :
    IsClosed (jointLevel (Z := Z) s a) :=
  (isClosed_eq (WithLp.continuous_fst ..) continuous_const).inter
    (isClosed_eq ((continuous_id.dist continuous_const).pow 2) continuous_const)

/-- On each positive transverse level, the full joint level is a copy of the link. -/
def jointLevelHomeomorph (s : EuclideanSpace ℝ (Fin k)) (a : ℝ) (ha : ‖s‖ ^ 2 < a) :
    Z ≃ₜ jointLevel (Z := Z) s a := by
  let r : Ioi (0 : ℝ) := ⟨Real.sqrt (a - ‖s‖ ^ 2), Real.sqrt_pos.mpr (sub_pos.mpr ha)⟩
  have hr : r.val ^ 2 = a - ‖s‖ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ha.le)
  let e := EuclideanCone.sphereHomeomorph (Y := Z) r
  let f : Z → jointLevel (Z := Z) s a := fun z =>
    ⟨toLp 2 (s, (e z).val), rfl, by
      rw [dist_vertex_sq]
      change ‖s‖ ^ 2 + (e z).val.radius ^ 2 = a
      have h := (e z).property
      rw [mem_sphere, EuclideanCone.dist_vertex_right] at h
      rw [h, hr]
      ring⟩
  have hi : Function.Injective f := by
    intro z w h
    apply e.injective
    exact Subtype.ext (congrArg (fun x : jointLevel (Z := Z) s a => x.val.snd) h)
  have hs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨hxs, hxa⟩ := hx
    rw [dist_vertex_sq, hxs] at hxa
    have he : x.snd.radius = r.val := (sq_eq_sq₀ x.snd.radius_nonneg r.property.le).mp (by linarith)
    let z : sphere (EuclideanCone.vertex : EuclideanCone Z) r.val :=
      ⟨x.snd, by simpa [mem_sphere] using he⟩
    refine ⟨e.symm z, Subtype.ext ?_⟩
    apply WithLp.ofLp_injective
    exact Prod.ext hxs.symm (congrArg Subtype.val (e.apply_symm_apply z))
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
  exact ((prod_continuous_toLp ..).comp
    (continuous_const.prodMk (continuous_subtype_val.comp e.continuous))).subtype_mk _

end Metric.SplitCone
