import Continuation.KirbySiebenmannStableActionFiber.Tower
import Continuation.KirbySiebenmannMappingPathFiber.Carrier

/-! A test for membership in the stabilized strict action fiber on actual finite representatives. -/
noncomputable section
open CategoryTheory Limits SSet Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The image of the original TOP bar vertex at stage zero. -/
def stableTopBarBaseVertex : (stableTopBar F) _⦋0⦌ :=
  (colimit.ι (topBarTower F) 0).app _ (topBarBaseVertex F)

omit [NormedSpace ℝ F] in
private theorem stage_vertex (k : ℕ) : (colimit.ι (topBarTower F) k).app _
    (topBarBaseVertex (realAxisModel F k)) = stableTopBarBaseVertex F := by
  let u : 0 ⟶ k := homOfLE (Nat.zero_le _)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w (topBarTower F) u) _)
    (topBarBaseVertex F)
  have hu : (((topBarTower F).map u).app _) (topBarBaseVertex F) =
      topBarBaseVertex (realAxisModel F k) := (diagonalBar_vertex_unique _).elim _ _
  exact (congrArg ((colimit.ι (topBarTower F) k).app _) hu).symm.trans h

omit [NormedSpace ℝ F] in
private theorem stage_degenerate (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    (colimit.ι (topBarTower F) k).app n
        ((topBar (realAxisModel F k)).map (n.unop.const _ 0).op (topBarBaseVertex _)) =
      (stableTopBar F).map (n.unop.const _ 0).op (stableTopBarBaseVertex F) :=
  (ConcreteCategory.congr_hom ((colimit.ι (topBarTower F) k).naturality (n.unop.const _ 0).op)
    (topBarBaseVertex _)).trans (congrArg ((stableTopBar F).map _) (stage_vertex F k))

private theorem map_vertex_degeneracy {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (h : f.app _ x = y) (n : SimplexCategoryᵒᵖ) :
    f.app n (X.map (n.unop.const _ 0).op x) = Y.map (n.unop.const _ 0).op y :=
  (ConcreteCategory.congr_hom (f.naturality (n.unop.const _ 0).op) x).trans
    (congrArg (Y.map (n.unop.const _ 0).op) h)

omit [NormedSpace ℝ F] in
private theorem map_degenerate {k l : ℕ} (u : k ⟶ l) (n : SimplexCategoryᵒᵖ) :
    (((topBarTower F).map u).app n)
      ((topBar (realAxisModel F k)).map (n.unop.const _ 0).op (topBarBaseVertex _)) =
      (topBar (realAxisModel F l)).map (n.unop.const _ 0).op (topBarBaseVertex _) :=
  map_vertex_degeneracy (X := topBar (realAxisModel F k)) (Y := topBar (realAxisModel F l))
    ((topBarTower F).map u) _ _
    ((diagonalBar_vertex_unique (simplicial (realAxisModel F l))).elim _ _) n

private theorem coset_proj (k : ℕ) (n : SimplexCategoryᵒᵖ) (q : ((topPLCosetTower F).obj k).obj n) :
    ((actionBarTowerProjection F).app k).app n (((cosetToActionTower F).app k).app n q) =
      (topBar (realAxisModel F k)).map (n.unop.const _ 0).op (topBarBaseVertex _) := by
  let e := actionCosetStrictFiberIso (realAxisModel F k)
  let p := actionBarProjection (realAxisModel F k)
  let b := topBarBaseVertex (realAxisModel F k)
  have h := equalizer.condition p (SSet.const b)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (actionCosetStrictFiberIso_hom_ι _) n) q
  exact (congrArg (p.app n) he.symm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h n) (e.hom.app n q))

/-- At a finite stage an action row over the degenerate TOP base simplex is represented
by a genuine coset. -/
private theorem find_coset (k : ℕ) (n : SimplexCategoryᵒᵖ) (a : ((actionBarTower F).obj k).obj n)
    (h : ((actionBarTowerProjection F).app k).app n a =
      (topBar (realAxisModel F k)).map (n.unop.const _ 0).op (topBarBaseVertex _)) :
    ∃ q, ((cosetToActionTower F).app k).app n q = a := by
  have hm : a ∈ ((Subcomplex.ofSimplex (topBarBaseVertex (realAxisModel F k))).preimage
      (actionBarProjection (realAxisModel F k))).obj n :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨_, h.symm⟩
  rw [actionBar_identityFiber_eq_range] at hm
  exact hm

/-- An action row represented at stage k projects to the stable base simplex exactly
when it becomes a genuine coset row at some later finite stage. -/
theorem stableAction_stage_fiber_iff (k : ℕ) (n : SimplexCategoryᵒᵖ)
    (x : ((actionBarTower F).obj k).obj n) :
    (stableActionBarProjection F).app n ((colimit.ι (actionBarTower F) k).app n x) =
      (stableTopBar F).map (n.unop.const _ 0).op (stableTopBarBaseVertex F) ↔
    ∃ (l : ℕ) (u : k ⟶ l) (q : ((topPLCosetTower F).obj l).obj n),
      ((cosetToActionTower F).app l).app n q = (((actionBarTower F).map u).app n) x := by
  let A := actionBarTower F
  let T := topBarTower F
  let p := actionBarTowerProjection F
  let z (m : ℕ) : (T.obj m).obj n :=
    (topBar (realAxisModel F m)).map (n.unop.const _ 0).op (topBarBaseVertex _)
  have hp (m : ℕ) (a : (A.obj m).obj n) :
      (stableActionBarProjection F).app n ((colimit.ι A m).app n a) =
        (colimit.ι T m).app n ((p.app m).app n a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap p m) n) a
  rw [hp, ← stage_degenerate F k n]
  let ev := (evaluation SimplexCategoryᵒᵖ (Type _)).obj n
  have ht := isColimitOfPreserves ev (colimit.isColimit T)
  change (colimit.ι T k).app n ((p.app k).app n x) = (colimit.ι T k).app n (z k) ↔ _
  refine (Types.FilteredColimit.isColimit_eq_iff' ht ((p.app k).app n x) (z k)).trans ?_
  constructor
  · rintro ⟨l, u, he⟩
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality u) n) x
    obtain ⟨q, hq⟩ := find_coset F l n (((A.map u).app n) x)
      (hn.trans (he.trans (map_degenerate F u n)))
    exact ⟨l, u, q, hq⟩
  · rintro ⟨l, u, q, hq⟩
    refine ⟨l, u, ?_⟩
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality u) n) x
    exact hn.symm.trans ((congrArg ((p.app l).app n) hq.symm).trans
      ((coset_proj F l n q).trans (map_degenerate F u n).symm))

end Smoothability.TopologicalHomeomorphismFamily
