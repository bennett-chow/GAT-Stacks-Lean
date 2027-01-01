import DifferentialGeometry.Analysis.Convex.Polyhedral
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open Set

theorem AffineBasis.convexHull_image_eq_nonneg_coord {ι R E : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup E] [Module R E]
    (b : AffineBasis ι R E) (s : Set ι) :
    convexHull R (b '' s) = {x | (∀ i, 0 ≤ b.coord i x) ∧ ∀ i ∉ s, b.coord i x = 0} := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have hx' := convexHull_mono (image_subset_range b s) hx
      rwa [b.convexHull_eq_nonneg_coord] at hx'
    · intro i hi
      apply convexHull_min (s := b '' s) (t := {y | b.coord i y = 0}) ?_
        ((convex_singleton (0 : R)).affine_preimage (b.coord i)) hx
      rintro _ ⟨j, hj, rfl⟩
      exact b.coord_apply_ne (fun hij => hi (hij ▸ hj))
  · rintro ⟨hpos, hzero⟩
    have hx : x ∈ convexHull R (range b) := by
      rwa [b.convexHull_eq_nonneg_coord]
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨t, w, hwpos, hwsum, hwx⟩ := hx
    have hwzero (i : ι) (hi : i ∈ t) (his : i ∉ s) : w i = 0 := by
      rw [← b.coord_apply_combination_of_mem hi hwsum, hwx]
      exact hzero i his
    have hsum : (t.filter (· ∈ s)).sum w = 1 := by
      rw [Finset.sum_subset (Finset.filter_subset _ _) ?_]
      · exact hwsum
      · intro i hi his
        exact hwzero i hi (by simpa only [Finset.mem_filter, hi, true_and] using his)
    have hcomb : (t.filter (· ∈ s)).affineCombination R b w = x := by
      rw [Finset.affineCombination_filter_of_ne, hwx]
      intro i hi hw
      exact not_imp_comm.mp (hwzero i hi) hw
    rw [← hcomb, affineCombination_eq_centerMass hsum]
    exact Finset.centerMass_mem_convexHull _
      (fun i hi => hwpos i (Finset.mem_filter.mp hi).1)
      (by rw [hsum]; exact zero_lt_one)
      (fun i hi => mem_image_of_mem b (Finset.mem_filter.mp hi).2)

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsConvexPolyhedron.convexHull_affineBasis_image {ι : Type*}
    (b : AffineBasis ι ℝ E) (s : Set ι) : IsConvexPolyhedron (convexHull ℝ (b '' s)) := by
  classical
  let : Finite ι := b.finite
  let a (i : ι) : E →ᴬ[ℝ] ℝ := ⟨b.coord i, continuous_barycentric_coord b i⟩
  have hpos : IsConvexPolyhedron {x | ∀ i, 0 ≤ b.coord i x} := by
    have h := IsConvexPolyhedron.iInter (fun i => IsConvexPolyhedron.halfSpace_le (-a i) 0)
    simpa only [ContinuousAffineMap.neg_apply, neg_nonpos, a,
      ContinuousAffineMap.coe_mk, Set.ofPred_forall] using h
  have hzero : IsConvexPolyhedron {x | ∀ i ∉ s, b.coord i x ≤ 0} := by
    have h := IsConvexPolyhedron.finite_biInter (Set.toFinite sᶜ)
      (fun i _ => IsConvexPolyhedron.halfSpace_le (a i) 0)
    simpa only [Set.mem_compl_iff, Set.ofPred_forall, a, ContinuousAffineMap.coe_mk] using h
  rw [b.convexHull_image_eq_nonneg_coord]
  convert hpos.inter hzero using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun ⟨hp, hz⟩ => ⟨hp, fun i hi => (hz i hi).le⟩,
    fun ⟨hp, hz⟩ => ⟨hp, fun i hi => le_antisymm (hz i hi) (hp i)⟩⟩

theorem isConvexPolyhedron_convexHull_of_affineIndependent {s : Set E}
    (hs : AffineIndependent ℝ (fun p : s => (p : E))) :
    IsConvexPolyhedron (convexHull ℝ s) := by
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ E :=
    ⟨Subtype.val, ht, by simpa only [Subtype.range_coe] using hspan⟩
  have heq : b '' {i | (i : E) ∈ s} = s := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, hst hx⟩, hx, rfl⟩
  rw [← heq]
  exact IsConvexPolyhedron.convexHull_affineBasis_image b _

end DifferentialGeometry
