import Continuation.KirbySiebenmannStableCosets.Tower

/-! Original finite-stage representatives, their injectivity and the stable projection. -/
noncomputable section
open CategoryTheory Limits
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem familyOfSequence_injective (S : ℕ ⥤ SSet) (d : SimplexCategoryᵒᵖ)
    (hs : ∀ j : ℕ, Function.Injective ((S.map (homOfLE (j.le_add_right 1))).app d))
    {i j : ℕ} (f : i ⟶ j) : Function.Injective ((S.map f).app d) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  revert f
  induction r with
  | zero =>
    intro f
    obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
    intro x y h
    have hi : (S.map (𝟙 i)).app d = 𝟙 ((S.obj i).obj d) := NatTrans.congr_app (S.map_id i) d
    exact ((ConcreteCategory.congr_hom hi x).symm.trans h).trans
      (ConcreteCategory.congr_hom hi y)
  | succ r ih =>
    intro f
    let g : i ⟶ i + r := homOfLE (Nat.le_add_right i r)
    let s : i + r ⟶ i + r + 1 := homOfLE ((i + r).le_add_right 1)
    have he : f = g ≫ s := Subsingleton.elim _ _
    rw [he, Functor.map_comp]
    exact (hs (i + r)).comp (ih g)

/-- Every finite coset simplicial set injects degreewise into the genuine sequential colimit. -/
theorem stableTopPLCoset_stage_injective (k : ℕ) (d : SimplexCategory) :
    Function.Injective ((colimit.ι (topPLCosetTower F) k).app (.op d)) := by
  let S := topPLCosetTower F
  let ev := (evaluation SimplexCategoryᵒᵖ (Type _)).obj (.op d)
  have hs (j : ℕ) : Function.Injective ((S.map (homOfLE (j.le_add_right 1))).app (.op d)) := by
    change Function.Injective (((topPLCosetTower F).map (homOfLE (j.le_add_right 1))).app (.op d))
    rw [topPLCosetTower_succ F j]
    exact topPLCosetStabilization_injective ℝ d
  have ht := isColimitOfPreserves ev (colimit.isColimit S)
  intro x y h
  obtain ⟨j, f, he⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht x y).mp h
  exact familyOfSequence_injective S (.op d) hs f he

/-- Every stable simplex is the image of a finite-stage original topological
homeomorphism family, with the final simplex obtained from its own PL coset. -/
theorem stableTopPLCoset_exists_representative (d : SimplexCategory)
    (x : (stableTopPLCosetSSet F).obj (.op d)) :
    ∃ (k : ℕ)
      (g : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj d) (realAxisModel F k)),
      (colimit.ι (topPLCosetTower F) k).app (.op d) ((topPLProjection _).app (.op d) g) = x := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type _)).obj (.op d)
  have h := isColimitOfPreserves ev (colimit.isColimit (topPLCosetTower F))
  obtain ⟨k, q, hq⟩ := Types.jointly_surjective_of_isColimit h x
  obtain ⟨g, rfl⟩ := topPLProjection_surjective (realAxisModel F k) d q
  exact ⟨k, g, hq⟩

/-- The projection from the stable original topological families is degreewise onto. -/
theorem stableTopPLProjection_surjective (d : SimplexCategory) :
    Function.Surjective ((stableTopPLProjection F).app (.op d)) := by
  intro x
  obtain ⟨k, g, hg⟩ := stableTopPLCoset_exists_representative F d x
  refine ⟨(colimit.ι (topFamilyTower F) k).app (.op d) g, ?_⟩
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (stableTopPLProjection_stage F k)
    (.op d)) g
  exact he.trans hg

/-- Two stable cosets represented at the same finite stage agree precisely when
their original group difference already belongs to that stage's actual PL subgroup. -/
theorem stableTopPLCoset_same_stage_eq_iff (k : ℕ) (d : SimplexCategory)
    (e g : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj d) (realAxisModel F k)) :
    (colimit.ι (topPLCosetTower F) k).app (.op d) ((topPLProjection _).app (.op d) e) =
      (colimit.ι (topPLCosetTower F) k).app (.op d) ((topPLProjection _).app (.op d) g) ↔
        e⁻¹ * g ∈ simplexPLSubgroup (realAxisModel F k) d :=
  (stableTopPLCoset_stage_injective F k d).eq_iff.trans (topPLProjection_eq_iff _ d e g)

end Smoothability.TopologicalHomeomorphismFamily
