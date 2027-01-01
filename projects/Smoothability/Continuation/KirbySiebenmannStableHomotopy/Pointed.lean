import Continuation.KirbySiebenmannCosetKan.Cosets
import Continuation.KirbySiebenmannStableCosets.PLFiber
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Finite-stage representatives of the actual stable pointed homotopy classes. -/
noncomputable section
open CategoryTheory Limits SSet Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every stage carries its actual finite-dimensional identity coset to the original
stable basepoint. -/
theorem stableCoset_stage_vertex (k : ℕ) :
    (colimit.ι (topPLCosetTower F) k).app _ (topPLIdentityVertex (realAxisModel F k)) =
      stableTopPLIdentityVertex F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let t := homOfLE (k.le_add_right 1)
    have ht : (((topPLCosetTower F).map t).app (op ⦋0⦌)) (topPLIdentityVertex (realAxisModel F k)) =
        topPLIdentityVertex (realAxisModel F (k + 1)) := by
      rw [topPLCosetTower_succ F k]
      exact congrArg (QuotientGroup.mk (s := simplexPLSubgroup (realAxisModel F (k + 1)) ⦋0⦌))
        ((stabilize (P := SimplexCategory.toTop₀.obj ⦋0⦌) (F := realAxisModel F k) ℝ).map_one)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w (topPLCosetTower F) t) _)
      (topPLIdentityVertex (realAxisModel F k))
    change (colimit.ι (topPLCosetTower F) (k + 1)).app _ (((topPLCosetTower F).map t).app _
      (topPLIdentityVertex (realAxisModel F k))) = _ at h
    rw [ht] at h
    exact h.trans ih

theorem stableCoset_stage_mono (k : ℕ) : Mono (colimit.ι (topPLCosetTower F) k) :=
  (NatTrans.mono_iff_mono_app _).mpr fun n => (CategoryTheory.mono_iff_injective _).mpr
    (stableTopPLCoset_stage_injective F k n.unop)

/-- All transition maps preserve the finite-dimensional identity cosets. -/
theorem cosetTower_map_vertex {k m : ℕ} (f : k ⟶ m) :
    ((topPLCosetTower F).map f).app _ (topPLIdentityVertex (realAxisModel F k)) =
      topPLIdentityVertex (realAxisModel F m) := by
  apply stableTopPLCoset_stage_injective F m ⦋0⦌
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w (topPLCosetTower F) f) _)
    (topPLIdentityVertex (realAxisModel F k))
  exact h.trans ((stableCoset_stage_vertex F k).trans (stableCoset_stage_vertex F m).symm)

/-- The actual map on relative-boundary homotopy classes induced by a stage inclusion. -/
def stableCosetStagePi (k d : ℕ) :
    KanComplex.π d ((topPLCosetTower F).obj k) (topPLIdentityVertex (realAxisModel F k)) →
      KanComplex.π d (stableTopPLCosetSSet F) (stableTopPLIdentityVertex F) :=
  KanComplex.π.map (colimit.ι (topPLCosetTower F) k) (stableCoset_stage_vertex F k)

/-- Every stable homotopy class has a finite-stage representative with the original
identity-coset boundary, in every dimension. -/
theorem stableCosetPi_exists_stage (d : ℕ)
    (a : KanComplex.π d (stableTopPLCosetSSet F) (stableTopPLIdentityVertex F)) :
    ∃ k b, stableCosetStagePi F k d b = a := by
  obtain ⟨p, rfl⟩ := KanComplex.π.mk_surjective a
  let Q := topPLCosetTower F
  obtain ⟨k, s, hs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Q) p.map
  let x : (Q.obj k) _⦋0⦌ := topPLIdentityVertex (realAxisModel F k)
  let j := colimit.ι Q k
  have hj : s ≫ j = p.map := hs
  have : Mono j := stableCoset_stage_mono F k
  have hp : (boundary d).ι ≫ p.map = SSet.const (stableTopPLIdentityVertex F) :=
    p.comm.trans (SSet.const_comp _ _)
  let q : (Q.obj k).PtSimplex d x := {
    map := s
    comm := by
      rw [SSet.const_comp]
      apply (cancel_mono j).mp
      change ((boundary d).ι ≫ s) ≫ j = SSet.const x ≫ j
      exact (Category.assoc _ _ _).trans ((congrArg ((boundary d).ι ≫ ·) hj).trans
        (hp.trans ((congrArg SSet.const (stableCoset_stage_vertex F k).symm).trans
          (SSet.const_comp x j).symm))) }
  refine ⟨k, KanComplex.π.mk q, congrArg KanComplex.π.mk ?_⟩
  apply RelativeMorphism.ext
  exact hs

end Smoothability.TopologicalHomeomorphismFamily
