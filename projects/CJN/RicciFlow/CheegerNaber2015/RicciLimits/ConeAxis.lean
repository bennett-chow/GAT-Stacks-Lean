/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.RegularPoints
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Group.AddTorsor

/-! The Hausdorff dimension contradiction for the split model in the proof of Theorem 6.1. -/

noncomputable section

open Set Filter WithLp
open scoped Topology ENNReal

namespace Metric.SplitCone

variable {k : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)

/-- The distinguished Euclidean axis consists of transverse cone vertices. -/
def axis (a : Axes) : SplitCone k Z := toLp 2 (a, EuclideanCone.vertex)

theorem dist_axis (a b : Axes) : dist (axis a : SplitCone k Z) (axis b) = dist a b := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [prod_dist_sq_eq_of_L2]
  simp [axis]

theorem isometry_axis : Isometry (axis (k := k) (Z := Z)) := Isometry.of_dist_eq dist_axis

private def translate (a : Axes) : SplitCone k Z ≃ᵢ SplitCone k Z :=
  IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.vaddConst a) (IsometryEquiv.refl _)

private theorem translate_vertex (a : Axes) : translate (Z := Z) a vertex = axis a := by
  apply WithLp.ofLp_injective
  exact Prod.ext (zero_add a) rfl

/-- An axis point has the entire model cone, based at the vertex, as a tangent,
regardless of its Euclidean coordinate. -/
theorem isTangentCone_axis_vertex (a : Axes) :
    IsTangentCone (axis a : SplitCone k Z) (vertex : SplitCone k Z) := by
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; positivity
  refine ⟨r, hr, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  let c := fun i => (r i)⁻¹
  have hc : ∀ i, 0 < c i := fun i => inv_pos.mpr (hr i)
  let e := translate (Z := Z) a
  apply @tendstoPointedGromovHausdorff_of_isometries (fun _ => SplitCone k Z)
    (fun i => (inferInstance : PseudoMetricSpace _).rescale (c i) (hc i))
    (fun _ => axis a) (SplitCone k Z) inferInstance vertex (fun i => dilate (c i) (hc i) ∘ e.symm)
  · intro i
    apply (@isometry_iff_dist_eq _ _ ((inferInstance : PseudoMetricSpace _).rescale (c i) (hc i))
      inferInstance _).mpr
    intro x y
    change dist (dilate (c i) (hc i) (e.symm x)) (dilate (c i) (hc i) (e.symm y)) =
      c i * dist x y
    rw [dist_dilate, e.symm.dist_eq]
  · intro i
    change dilate (c i) (hc i) (e.symm (axis a)) = _
    rw [← translate_vertex (Z := Z) a, show translate a vertex = e vertex from rfl,
      e.symm_apply_apply, dilate_vertex]
  · exact fun i => (surjective_dilate (c i) (hc i)).comp e.symm.surjective

/-- In any neighborhood of the vertex of a non-Euclidean model, its singular set
contains an isometric Euclidean k-ball and has Hausdorff dimension at least k. -/
theorem le_dimH_singularLocus_ball_of_not_euclidean [CompactSpace Z]
    (n : ℕ) (h : ¬ Nonempty (SplitCone k Z ≃ᵢ EuclideanSpace ℝ (Fin n)))
    {R : ℝ} (hR : 0 < R) :
    (k : ℝ≥0∞) ≤ dimH (singularLocus n (SplitCone k Z) ∩ ball vertex R) := by
  have hincl : axis (Z := Z) '' ball (0 : Axes) R ⊆
      singularLocus n (SplitCone k Z) ∩ ball vertex R := by
    rintro y ⟨a, ha, rfl⟩
    refine ⟨fun hreg => h (hreg _ _ (isTangentCone_axis_vertex a)), ?_⟩
    change dist (axis a) (axis 0 : SplitCone k Z) < R
    rwa [dist_axis]
  have hd := (isometry_axis (Z := Z)).dimH_image (ball (0 : Axes) R)
  have hrank : dimH (ball (0 : Axes) R) = (k : ℝ≥0∞) := by
    simpa using Real.dimH_of_mem_nhds (ball_mem_nhds (0 : Axes) hR)
  rw [← hrank, ← hd]
  exact dimH_mono hincl

/-- The local strict dimension bound forces the modeled tangent in Section 6 to be
pointed Euclidean. This applies with k = n−3 and dim S ≤ n−4 when n ≥ 4. -/
theorem exists_pointed_euclidean_of_dimH_singularLocus_lt [CompactSpace Z]
    (n : ℕ) {R : ℝ} (hR : 0 < R)
    (hd : dimH (singularLocus n (SplitCone k Z) ∩ ball vertex R) < k) :
    ∃ e : SplitCone k Z ≃ᵢ EuclideanSpace ℝ (Fin n), e vertex = 0 := by
  have he : Nonempty (SplitCone k Z ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
    by_contra h
    exact hd.not_ge (le_dimH_singularLocus_ball_of_not_euclidean n h hR)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (IsometryEquiv.vaddConst (e vertex)).symm, sub_self _⟩

end Metric.SplitCone
