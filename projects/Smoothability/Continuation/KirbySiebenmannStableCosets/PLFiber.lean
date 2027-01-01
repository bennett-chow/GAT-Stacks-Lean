import Continuation.KirbySiebenmannStableCosets.Representatives
import Continuation.KirbySiebenmannCosets.Fiber

/-! The strict fiber of the stable simplicial projection on the original PL families. -/
noncomputable section
open CategoryTheory Limits
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original jointly PL family simplicial sets with the same fixed-real-axis embeddings. -/
def plFamilyTower : ℕ ⥤ SSet :=
  Functor.ofSequence (X := fun n => plSimplicial (realAxisModel F n) ⋙ forget GrpCat) fun n =>
    Functor.whiskerRight (plSimplicialStabilization (F := realAxisModel F n) ℝ) (forget GrpCat)

private theorem plFamilyTower_succ (k : ℕ) :
    (plFamilyTower F).map (homOfLE (k.le_add_right 1)) =
      Functor.whiskerRight (plSimplicialStabilization (F := realAxisModel F k) ℝ) (forget GrpCat) :=
  Functor.ofSequence_map_homOfLE_succ
    (X := fun n => plSimplicial (realAxisModel F n) ⋙ forget GrpCat)
    (fun n => Functor.whiskerRight (plSimplicialStabilization (F := realAxisModel F n) ℝ)
      (forget GrpCat)) k

/-- Stagewise inclusion of the actual PL families in the actual TOP families. -/
def plFamilyTowerInclusion : plFamilyTower F ⟶ topFamilyTower F :=
  NatTrans.ofSequence (fun k =>
    Functor.whiskerRight (plSimplicialInclusion (realAxisModel F k)) (forget GrpCat)) fun k => by
    rw [plFamilyTower_succ F k, topFamilyTower_succ F k]
    apply SSet.hom_ext
    intro n
    ext x
    rfl

/-- The map on stabilized PL simplices induced by degreewise subgroup inclusion. -/
def stablePLFamilyInclusion : colimit (plFamilyTower F) ⟶ stableTopFamilySSet F :=
  colimMap (plFamilyTowerInclusion F)

private theorem stage_PL_inclusion (k : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : simplexPLSubgroup (realAxisModel F k) d.unop) :
    (stablePLFamilyInclusion F).app d ((colimit.ι (plFamilyTower F) k).app d p) =
      (colimit.ι (topFamilyTower F) k).app d p.val :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap (plFamilyTowerInclusion F) k) d) p

private def identityCoset (k : ℕ) (d : SimplexCategory) :
    ((topPLCosetTower F).obj k).obj (.op d) :=
  (topPLProjection (realAxisModel F k)).app (.op d)
    (1 : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj d) (realAxisModel F k))

private theorem identityCoset_inclusion (k : ℕ) (d : SimplexCategory) :
    (colimit.ι (topPLCosetTower F) k).app (.op d) (identityCoset F k d) =
      (colimit.ι (topPLCosetTower F) 0).app (.op d) (identityCoset F 0 d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let t := homOfLE (k.le_add_right 1)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w (topPLCosetTower F) t)
      (.op d)) (identityCoset F k d)
    have hmap : (((topPLCosetTower F).map t).app (.op d)) (identityCoset F k d) =
        identityCoset F (k + 1) d := by
      rw [topPLCosetTower_succ F k]
      exact congrArg (QuotientGroup.mk (s := simplexPLSubgroup (realAxisModel F (k + 1)) d))
        ((stabilize (P := SimplexCategory.toTop₀.obj d) (F := realAxisModel F k) ℝ).map_one)
    change (colimit.ι (topPLCosetTower F) (k + 1)).app (.op d)
      ((((topPLCosetTower F).map t).app (.op d)) (identityCoset F k d)) = _ at h
    rw [hmap] at h
    exact h.trans ih

/-- The basepoint is the image of the actual finite-stage identity coset. -/
def stableTopPLIdentityVertex : (stableTopPLCosetSSet F) _⦋0⦌ :=
  (colimit.ι (topPLCosetTower F) 0).app _ (identityCoset F 0 ⦋0⦌)

private theorem stable_identity_map (k : ℕ) (d : SimplexCategory) (f : d ⟶ ⦋0⦌) :
    (stableTopPLCosetSSet F).map f.op (stableTopPLIdentityVertex F) =
      (colimit.ι (topPLCosetTower F) k).app (.op d) (identityCoset F k d) := by
  have h := ConcreteCategory.congr_hom ((colimit.ι (topPLCosetTower F) 0).naturality f.op)
    (identityCoset F 0 ⦋0⦌)
  have hm : (((topPLCosetTower F).obj 0).map f.op) (identityCoset F 0 ⦋0⦌) =
      identityCoset F 0 d := congrArg (QuotientGroup.mk (s := simplexPLSubgroup F d))
        ((pullback (F := F) (SimplexCategory.toTop₀.map f).hom).map_one)
  exact h.symm.trans ((congrArg ((colimit.ι (topPLCosetTower F) 0).app (.op d)) hm).trans
    (identityCoset_inclusion F k d).symm)

/-- A stable TOP simplex represented by e lies over the actual identity vertex exactly
when e already belongs to the true PL subgroup on its original finite model. -/
theorem mem_stableTopPLIdentityFiber_iff (k : ℕ) (d : SimplexCategory)
    (e : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj d) (realAxisModel F k)) :
    (colimit.ι (topFamilyTower F) k).app (.op d) e ∈
      ((SSet.Subcomplex.ofSimplex (stableTopPLIdentityVertex F)).preimage
        (stableTopPLProjection F)).obj (.op d) ↔ e ∈ simplexPLSubgroup (realAxisModel F k) d := by
  change (stableTopPLProjection F).app (.op d) ((colimit.ι (topFamilyTower F) k).app (.op d) e) ∈
    (SSet.Subcomplex.ofSimplex (stableTopPLIdentityVertex F)).obj (.op d) ↔ _
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).trans ?_
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (stableTopPLProjection_stage F k)
    (.op d)) e
  constructor
  · rintro ⟨f, hf⟩
    have h := (stableTopPLCoset_same_stage_eq_iff F k d 1 e).mp
      (((stable_identity_map F k d f).symm.trans hf).trans hp)
    simpa only [inv_one, one_mul] using h
  · intro he
    refine ⟨d.const _ 0, (stable_identity_map F k d _).trans (Eq.trans ?_ hp.symm)⟩
    apply (stableTopPLCoset_same_stage_eq_iff F k d 1 e).mpr
    simpa only [inv_one, one_mul] using he

/-- Inside the actual stable TOP simplicial set, the inverse image of the identity
subcomplex equals the range of the original stable PL-family inclusion. -/
theorem stableTopPLIdentityFiber_eq_range :
    (SSet.Subcomplex.ofSimplex (stableTopPLIdentityVertex F)).preimage (stableTopPLProjection F) =
      SSet.Subcomplex.range (stablePLFamilyInclusion F) := by
  apply le_antisymm
  · intro d x hx
    let ev := (evaluation SimplexCategoryᵒᵖ (Type _)).obj d
    have h := isColimitOfPreserves ev (colimit.isColimit (topFamilyTower F))
    obtain ⟨k, e, rfl⟩ := Types.jointly_surjective_of_isColimit h x
    have he := (mem_stableTopPLIdentityFiber_iff F k d.unop e).mp hx
    exact ⟨(colimit.ι (plFamilyTower F) k).app d (⟨e, he⟩ : simplexPLSubgroup _ d.unop),
      stage_PL_inclusion F k d ⟨e, he⟩⟩
  · rintro d _ ⟨p, rfl⟩
    let ev := (evaluation SimplexCategoryᵒᵖ (Type _)).obj d
    have h := isColimitOfPreserves ev (colimit.isColimit (plFamilyTower F))
    obtain ⟨k, u, rfl⟩ := Types.jointly_surjective_of_isColimit h p
    have hu : u.val ∈ simplexPLSubgroup (realAxisModel F k) d.unop := u.property
    exact (stage_PL_inclusion F k d u).symm ▸
      (mem_stableTopPLIdentityFiber_iff F k d.unop u.val).mpr hu

end Smoothability.TopologicalHomeomorphismFamily
