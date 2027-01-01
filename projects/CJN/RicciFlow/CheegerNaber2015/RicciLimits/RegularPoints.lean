/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Product
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! Regular points and the singular set from Section 2.1, using all proper pointed tangents. -/

noncomputable section

open Set Filter
open scoped Topology

universe u

namespace Metric

/-- Regularity in Section 2.1 tests every proper pointed blowup. -/
def IsEuclideanRegularPoint {X : Type u} [MetricSpace X] (n : ℕ) (x : X) : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] (y : Y), IsTangentCone x y →
    Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin n))

/-- The intrinsic singular set in (1.5). -/
def singularLocus (n : ℕ) (X : Type u) [MetricSpace X] : Set X :=
  {x | ¬ IsEuclideanRegularPoint n x}

theorem mem_singularLocus_iff {n : ℕ} {X : Type u} [MetricSpace X] {x : X} :
    x ∈ singularLocus n X ↔ ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      IsTangentCone x y ∧ ¬ Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  classical
  simp only [singularLocus, mem_ofPred_eq, IsEuclideanRegularPoint, not_forall, exists_prop]

/-- Positive rescalings of a normed vector space at an arbitrary center converge to
the original vector space based at zero along any prescribed sequence. -/
theorem tendstoPointedGromovHausdorff_normed_dilations {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : E) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) :
    @TendstoPointedGromovHausdorff (fun _ => E)
      (fun i => (inferInstance : PseudoMetricSpace E).rescale (c i) (hc i))
      (fun _ => p) E inferInstance 0 := by
  apply @tendstoPointedGromovHausdorff_of_isometries (fun _ => E)
    (fun i => (inferInstance : PseudoMetricSpace E).rescale (c i) (hc i))
    (fun _ => p) E inferInstance 0 (fun i x => c i • (x - p))
  · intro i
    apply (@isometry_iff_dist_eq _ _
      ((inferInstance : PseudoMetricSpace E).rescale (c i) (hc i)) inferInstance _).mpr
    intro x y
    change dist (c i • (x - p)) (c i • (y - p)) = c i * dist x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (hc i), dist_sub_right]
  · intro i
    simp
  · intro i z
    exact ⟨(c i)⁻¹ • z + p, by simp [smul_smul, (hc i).ne']⟩

/-- Every proper tangent of Euclidean space is pointed-isometric to the original model. -/
theorem exists_pointed_isometry_of_euclidean_tangent {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {y : Y} (h : IsTangentCone x y) :
    ∃ e : Y ≃ᵢ EuclideanSpace ℝ (Fin n), e y = 0 := by
  obtain ⟨r, hr, _, hlim⟩ := h
  exact @TendstoPointedGromovHausdorff.exists_isometryEquiv (fun _ => EuclideanSpace ℝ (Fin n))
    (fun i => (inferInstance : PseudoMetricSpace _).rescale (r i)⁻¹ (inv_pos.mpr (hr i)))
    (fun _ => x) Y _ _ _ _ _ _ _ hlim
    (tendstoPointedGromovHausdorff_normed_dilations x _ (fun i => inv_pos.mpr (hr i)))

@[simp] theorem singularLocus_euclidean (n : ℕ) :
    singularLocus n (EuclideanSpace ℝ (Fin n)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hx (fun Y _ _ y hy => ⟨(exists_pointed_isometry_of_euclidean_tangent x hy).choose⟩)

/-- At the vertex of a product cone the test on all proper tangents reduces to a
single global isometry test on the product cone itself. -/
theorem SplitCone.vertex_mem_singularLocus_iff (k n : ℕ) {Z : Type u}
    [MetricSpace Z] [CompactSpace Z] :
    (SplitCone.vertex : SplitCone k Z) ∈ singularLocus n _ ↔
      ¬ Nonempty (SplitCone k Z ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  constructor
  · intro hs he
    apply hs
    intro Y mY pY y hy
    obtain ⟨r, hr, _, hlim⟩ := hy
    obtain ⟨e, _⟩ := @TendstoPointedGromovHausdorff.exists_isometryEquiv (fun _ => SplitCone k Z)
      (fun i => (inferInstance : PseudoMetricSpace _).rescale (r i)⁻¹ (inv_pos.mpr (hr i)))
      (fun _ => SplitCone.vertex) Y _ _ _ _ _ _ _ hlim
      (SplitCone.tendstoPointedGromovHausdorff_dilations _ (fun i => inv_pos.mpr (hr i)))
    exact he.map fun f => e.trans f
  · intro hn hr
    exact hn (hr _ _ SplitCone.isTangentCone_vertex)

end Metric
