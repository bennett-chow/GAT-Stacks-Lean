/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.PositiveRescaling
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-! Simultaneous positive homotheties multiply compact Gromov–Hausdorff distance. -/

noncomputable section

open Set GromovHausdorff

namespace Metric

/-- Positive distance rescaling on a separate type, retaining the original topology. -/
def RescaledSpace (_c : Ioi (0 : ℝ)) (X : Type*) := X

namespace RescaledSpace

variable {X : Type*} (c : Ioi (0 : ℝ))

instance [m : MetricSpace X] : MetricSpace (RescaledSpace c X) := m.rescale c c.property

instance [MetricSpace X] [CompactSpace X] : CompactSpace (RescaledSpace c X) :=
  inferInstanceAs (CompactSpace X)

instance [m : MetricSpace X] [ProperSpace X] : ProperSpace (RescaledSpace c X) :=
  PseudoMetricSpace.properSpace_rescale m.toPseudoMetricSpace c c.property

instance [Nonempty X] : Nonempty (RescaledSpace c X) := inferInstanceAs (Nonempty X)

/-- The identity on points from the original metric to the rescaled one. -/
def ofOriginal (x : X) : RescaledSpace c X := x

/-- The underlying bijection of the global homothety. -/
def equiv (X : Type*) : X ≃ RescaledSpace c X := Equiv.refl _

theorem dist_ofOriginal [MetricSpace X] (x y : X) :
    dist (ofOriginal c x) (ofOriginal c y) = c.val * dist x y := rfl

end RescaledSpace

section Compact

variable {X Y A B : Type*} [MetricSpace X] [Nonempty X] [CompactSpace X]
  [MetricSpace Y] [Nonempty Y] [CompactSpace Y] [MetricSpace A] [Nonempty A] [CompactSpace A]
  [MetricSpace B] [Nonempty B] [CompactSpace B]

private theorem match_optimal_embeddings {D : Type*} [MetricSpace D] {f : X → D} {g : Y → D}
    (hf : Isometry f) (hg : Isometry g) (x : X) :
    ∃ y, dist (f x) (g y) ≤ hausdorffDist (range f) (range g) := by
  have hb := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty f) (range_nonempty g)
    (isCompact_range hf.continuous).isBounded (isCompact_range hg.continuous).isBounded
  obtain ⟨_, ⟨y, rfl⟩, he⟩ := (isCompact_range hg.continuous).exists_infDist_eq_dist
    (range_nonempty g) (f x)
  exact ⟨y, he ▸ infDist_le_hausdorffDist_of_mem (mem_range_self x) hb⟩

private theorem ghDist_le_of_similarities {c : ℝ} (hc : 0 < c) (e : X ≃ A) (j : Y ≃ B)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hj : ∀ x y, dist (j x) (j y) = c * dist x y) : ghDist A B ≤ c * ghDist X Y := by
  obtain ⟨f, g, hf, hg, h⟩ := ghDist_eq_hausdorffDist X Y
  let a : Ioi (0 : ℝ) := ⟨c, hc⟩
  let U (x : A) := RescaledSpace.ofOriginal a (f (e.symm x))
  let V (y : B) := RescaledSpace.ofOriginal a (g (j.symm y))
  have hU : Isometry U := Isometry.of_dist_eq fun x y => by
    change c * dist (f (e.symm x)) (f (e.symm y)) = dist x y
    rw [hf.dist_eq, ← he, e.apply_symm_apply, e.apply_symm_apply]
  have hV : Isometry V := Isometry.of_dist_eq fun x y => by
    change c * dist (g (j.symm x)) (g (j.symm y)) = dist x y
    rw [hg.dist_eq, ← hj, j.apply_symm_apply, j.apply_symm_apply]
  refine (ghDist_le_hausdorffDist hU hV).trans ?_
  rw [h]
  apply hausdorffDist_le_of_mem_dist (mul_nonneg hc.le hausdorffDist_nonneg)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := match_optimal_embeddings hf hg (e.symm x)
    exact ⟨_, ⟨j y, rfl⟩, by
      simpa only [U, V, j.symm_apply_apply, RescaledSpace.dist_ofOriginal, a] using
        mul_le_mul_of_nonneg_left hy hc.le⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := match_optimal_embeddings hg hf (j.symm y)
    rw [hausdorffDist_comm] at hx
    exact ⟨_, ⟨e x, rfl⟩, by
      simpa only [U, V, e.symm_apply_apply, RescaledSpace.dist_ofOriginal, a] using
        mul_le_mul_of_nonneg_left hx hc.le⟩

theorem dist_equiv_symm_of_similarity {P Q : Type*} [MetricSpace P] [MetricSpace Q]
    {c : ℝ} (hc : 0 < c) (f : P ≃ Q) (hf : ∀ x y, dist (f x) (f y) = c * dist x y)
    (x y : Q) : dist (f.symm x) (f.symm y) = c⁻¹ * dist x y := by
  have h := hf (f.symm x) (f.symm y)
  rw [f.apply_symm_apply, f.apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ hc.ne']

/-- Exact scaling of compact GH distance for any two simultaneous surjective similarities.
The ratio is prescribed explicitly and may be arbitrary on singleton spaces. -/
theorem ghDist_eq_of_similarities {c : ℝ} (hc : 0 < c) (e : X ≃ A) (j : Y ≃ B)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hj : ∀ x y, dist (j x) (j y) = c * dist x y) : ghDist A B = c * ghDist X Y := by
  apply le_antisymm (ghDist_le_of_similarities hc e j he hj)
  have h := ghDist_le_of_similarities (inv_pos.mpr hc) e.symm j.symm
    (dist_equiv_symm_of_similarity hc e he) (dist_equiv_symm_of_similarity hc j hj)
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le

end Compact
end Metric
