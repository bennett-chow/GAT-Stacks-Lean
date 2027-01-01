/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineFiniteClassGluing
import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeUnivPullback

/-! # OrbitLineGlobalClassGluing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineGlobalClassGluing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitLineSmallPair OrbitLineMayerVietoris
open OrbitLineRegionCohomology OrbitLineFiniteClassUniqueness OrbitLineFiniteClassGluing
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Restriction of the original FULL native line-pair cohomology to a region. -/
def globalRestriction (k : ℕ) (n : ℤ) (U : Set (QuotientBase (X := X))) :
    integralRelativeCohomology k (puncturedTotal (X := X) n) →ₗ[ℤ] RegionGroup k n U :=
  IntegralRelativeUnivPullback.globalRestriction k (puncturedTotal n) (totalSet n U)

/-- The genuine universal-region pullback is an isomorphism on the same pair. -/
def univPull (k : ℕ) (n : ℤ) :
    integralRelativeCohomology k (puncturedTotal (X := X) n) →ₗ[ℤ]
      RegionGroup k n (univ : Set (QuotientBase (X := X))) :=
  IntegralRelativeUnivPullback.pullback k (puncturedTotal n)

theorem univPull_bijective (k : ℕ) (n : ℤ) : Function.Bijective (univPull (X := X) k n) :=
  IntegralRelativeUnivPullback.pullback_bijective k (puncturedTotal n)

theorem globalRestriction_univ (k : ℕ) (n : ℤ) (U : Set (QuotientBase (X := X))) :
    (restriction k n univ U (subset_univ U)).comp (univPull k n) = globalRestriction k n U :=
  IntegralRelativeUnivPullback.restriction_univ k (puncturedTotal n) (totalSet n U)

/-- A finite actual chart-refined open cover and pairwise whole-overlap
compatibility construct a UNIQUE class in the original FULL relative integral
H² of the native line. All carrier comparisons and vanishing inputs are proved. -/
theorem finite_original_existsUnique {ι : Type*} (n : ℤ)
    (U : ι → Set (QuotientBase (X := X))) (hU : ∀ i, IsOpen (U i))
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (hUe : ∀ i, U i ⊆ (e i).baseSet)
    (a : ∀ i, RegionGroup 2 n (U i)) (t : Finset ι) (hcover : unionSet U t = univ)
    (hab : ∀ i ∈ t, ∀ j ∈ t,
      restriction 2 n (U i) (U i ∩ U j) inter_subset_left (a i) =
        restriction 2 n (U j) (U i ∩ U j) inter_subset_right (a j)) :
    ∃! x : integralRelativeCohomology 2 (puncturedTotal (X := X) n),
      ∀ i ∈ t, globalRestriction 2 n (U i) x = a i := by
  have h := finite_existsUnique n U hU e hUe a t hab
  rw [hcover] at h
  obtain ⟨x, hx, hu⟩ := h
  obtain ⟨g, hg⟩ := (univPull_bijective 2 n).surjective x
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    have h := hx i hi (subset_univ (U i))
    rw [← hg] at h
    change ((restriction 2 n univ (U i) (subset_univ (U i))).comp (univPull 2 n)) g = a i at h
    rwa [globalRestriction_univ] at h
  · intro z hz
    apply (univPull_bijective 2 n).injective
    refine (hu (univPull 2 n z) ?_).trans hg.symm
    intro i hi hUi
    change ((restriction 2 n univ (U i) hUi).comp (univPull 2 n)) z = a i
    rw [globalRestriction_univ]
    exact hz i hi

/-- Pairwise compatibility on an entire actual chart-region family extends
the uniquely glued class to ALL family members, once any genuine finite
subcover is supplied. Independence of the chosen finite subcover follows. -/
theorem family_original_existsUnique {ι : Type*} (n : ℤ)
    (U : ι → Set (QuotientBase (X := X))) (hU : ∀ i, IsOpen (U i))
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (hUe : ∀ i, U i ⊆ (e i).baseSet)
    (a : ∀ i, RegionGroup 2 n (U i)) (t : Finset ι) (hcover : unionSet U t = univ)
    (hab : ∀ i j,
      restriction 2 n (U i) (U i ∩ U j) inter_subset_left (a i) =
        restriction 2 n (U j) (U i ∩ U j) inter_subset_right (a j)) :
    ∃! x : integralRelativeCohomology 2 (puncturedTotal (X := X) n),
      ∀ i, globalRestriction 2 n (U i) x = a i := by
  classical
  obtain ⟨x, hx, hu⟩ := finite_original_existsUnique n U hU e hUe a t hcover
    (fun i _ j _ => hab i j)
  refine ⟨x, ?_, ?_⟩
  · intro i
    have hc : unionSet U (insert i t) = univ := by
      have heq : unionSet U (insert i t) = U i ∪ unionSet U t := by
        ext q
        simp only [unionSet, mem_iUnion, Finset.mem_insert, mem_union]
        constructor
        · rintro ⟨j, hj, hq⟩
          rcases hj with rfl | hj
          · exact Or.inl hq
          · exact Or.inr ⟨j, hj, hq⟩
        · rintro (hq | ⟨j, hj, hq⟩)
          · exact ⟨i, Or.inl rfl, hq⟩
          · exact ⟨j, Or.inr hj, hq⟩
      rw [heq, hcover, union_univ]
    obtain ⟨y, hy, _⟩ := finite_original_existsUnique n U hU e hUe a (insert i t) hc
      (fun j _ k _ => hab j k)
    have hyx : y = x := hu y (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    rw [← hyx]
    exact hy i (Finset.mem_insert_self i t)
  · intro y hy
    exact hu y (fun i _ => hy i)

end IndexTheory.Index.OrbitLineGlobalClassGluing
