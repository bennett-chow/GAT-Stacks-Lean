import DifferentialGeometry.Analysis.Convex.ExtremeTopology
import DifferentialGeometry.Analysis.Convex.Polyhedral
import Mathlib.Analysis.Convex.Exposed

open Set Filter Topology

namespace DifferentialGeometry.IsConvexPolyhedron

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem exists_active_constraint {s : Set E} {A : Set (E →ᴬ[ℝ] ℝ)}
    (hA : A.Finite) (hrep : s = {x | ∀ a ∈ A, a x ≤ 0}) {x : E}
    (hx : x ∈ intrinsicFrontier ℝ s) :
    ∃ a ∈ A, a x = 0 ∧ ¬EqOn a (fun _ => 0) s := by
  have hs : IsConvexPolyhedron s := ⟨A, hA, hrep⟩
  have hxs : x ∈ s := intrinsicFrontier_subset hs.isClosed hx
  have hxle : ∀ a ∈ A, a x ≤ 0 := by rwa [hrep] at hxs
  by_contra! hno
  let x' : affineSpan ℝ s := ⟨x, subset_affineSpan ℝ s hxs⟩
  have hxnot : x' ∉ interior (Subtype.val ⁻¹' s) := by
    obtain ⟨y, hy, hyx⟩ := hx
    have heq : y = x' := Subtype.ext hyx
    simpa only [heq] using hy.2
  apply hxnot
  apply mem_interior_iff_mem_nhds.mpr
  have hneigh : ∀ᶠ y : affineSpan ℝ s in 𝓝 x', ∀ a ∈ A, a (y : E) ≤ 0 := by
    apply hA.eventually_all.mpr
    intro a ha
    by_cases hax : a x = 0
    · have heq : EqOn a.toAffineMap (AffineMap.const ℝ E 0) s := hno a ha hax
      have hspan := AffineMap.eqOn_affineSpan heq
      exact Eventually.of_forall fun y => (hspan y.property).le
    · have hlt : a x < 0 := (hxle a ha).lt_of_ne hax
      have hc : Continuous (fun y : affineSpan ℝ s => a (y : E)) :=
        a.continuous.comp continuous_subtype_val
      exact (hc.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun _ hy => hy.le
  exact hneigh.mono fun _ hy => hrep.symm.subset hy

variable [IsTopologicalAddGroup E]

private theorem isExposed_zero_face {s : Set E} (a : E →ᴬ[ℝ] ℝ)
    (ha : ∀ x ∈ s, a x ≤ 0) : IsExposed ℝ s (s ∩ {x | a x = 0}) := by
  rintro ⟨z, hzs, haz⟩
  change a z = 0 at haz
  have hl (x : E) : a.contLinear x = a x - a 0 :=
    congrFun a.toAffineMap.decomp' x
  refine ⟨a.contLinear, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, hl, sub_le_sub_iff_right]
  constructor
  · rintro ⟨hxs, hax⟩
    exact ⟨hxs, fun y hy => hax ▸ ha y hy⟩
  · rintro ⟨hxs, hmax⟩
    refine ⟨hxs, le_antisymm (ha x hxs) ?_⟩
    simpa only [haz] using hmax z hzs

variable [ContinuousSMul ℝ E]

theorem exists_finite_intrinsicFrontier_cover {s : Set E} (hs : IsConvexPolyhedron s) :
    ∃ F : Set (Set E), F.Finite ∧
      (∀ t ∈ F, IsConvexPolyhedron t ∧ IsExtreme ℝ s t ∧ t ≠ s) ∧
      intrinsicFrontier ℝ s = ⋃₀ F := by
  obtain ⟨A, hA, hrep⟩ := hs
  let P (a : E →ᴬ[ℝ] ℝ) : Set E := s ∩ {x | a x = 0}
  let B : Set (E →ᴬ[ℝ] ℝ) := {a ∈ A | ¬EqOn a (fun _ => 0) s}
  have hs : IsConvexPolyhedron s := ⟨A, hA, hrep⟩
  have hface : ∀ a ∈ B, IsConvexPolyhedron (P a) ∧ IsExtreme ℝ s (P a) ∧ P a ≠ s := by
    intro a ha
    have hale : ∀ x ∈ s, a x ≤ 0 := by
      intro x hx
      rw [hrep] at hx
      exact hx a ha.1
    have hzero : IsConvexPolyhedron {x : E | a x = 0} := by
      convert (halfSpace_le a 0).inter (halfSpace_le (-a) 0) using 1
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.neg_apply, neg_nonpos,
        le_antisymm_iff]
    refine ⟨hs.inter hzero, (isExposed_zero_face a hale).isExtreme, ?_⟩
    intro heq
    apply ha.2
    intro x hx
    have : x ∈ P a := heq.symm ▸ hx
    exact this.2
  refine ⟨P '' B, (hA.sep _).image P, ?_, ?_⟩
  · rintro t ⟨a, ha, rfl⟩
    exact hface a ha
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hax, hnonzero⟩ := exists_active_constraint hA hrep hx
      exact mem_sUnion.mpr ⟨P a, ⟨a, ⟨ha, hnonzero⟩, rfl⟩,
        intrinsicFrontier_subset hs.isClosed hx, hax⟩
    · rintro x ⟨t, ⟨a, ha, rfl⟩, hx⟩
      exact (hface a ha).2.1.subset_intrinsicFrontier (hface a ha).2.2 hx

theorem exists_isExtreme_of_mem_intrinsicFrontier {s : Set E}
    (hs : IsConvexPolyhedron s) {x : E} (hx : x ∈ intrinsicFrontier ℝ s) :
    ∃ t : Set E, IsConvexPolyhedron t ∧ IsExtreme ℝ s t ∧ t ≠ s ∧ x ∈ t := by
  obtain ⟨F, _, hF, hcover⟩ := hs.exists_finite_intrinsicFrontier_cover
  rw [hcover] at hx
  obtain ⟨t, ht, hxt⟩ := hx
  exact ⟨t, (hF t ht).1, (hF t ht).2.1, (hF t ht).2.2, hxt⟩

end DifferentialGeometry.IsConvexPolyhedron
