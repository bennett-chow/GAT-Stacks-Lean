import Continuation.KirbySiebenmannStableHomotopy.Pointed

/-! Stable equality of positive-degree based classes is detected after finitely many real axes. -/
noncomputable section
open CategoryTheory Limits SSet Opposite CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private def sendPointed {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : X ⟶ Y)
    (h : f.app _ x = y) {d : ℕ} (p : X.PtSimplex d x) : Y.PtSimplex d y :=
  p.comp (.ofSimplex₀ f x y h) (by simp)

/-- The original induced transition function on the pointed homotopy classes of two stages. -/
def cosetTowerPi {k l : ℕ} (u : k ⟶ l) (d : ℕ) :
    KanComplex.π d ((topPLCosetTower F).obj k) (topPLIdentityVertex (realAxisModel F k)) →
      KanComplex.π d ((topPLCosetTower F).obj l) (topPLIdentityVertex (realAxisModel F l)) :=
  KanComplex.π.map ((topPLCosetTower F).map u) (cosetTower_map_vertex F u)

private theorem towerPi_then_stable {k l : ℕ} (u : k ⟶ l) (d : ℕ)
    (a : KanComplex.π d ((topPLCosetTower F).obj k) (topPLIdentityVertex (realAxisModel F k))) :
    stableCosetStagePi F l d (cosetTowerPi F u d a) = stableCosetStagePi F k d a := by
  obtain ⟨p, rfl⟩ := KanComplex.π.mk_surjective a
  apply congrArg KanComplex.π.mk
  apply RelativeMorphism.ext
  change (p.map ≫ (topPLCosetTower F).map u) ≫ colimit.ι _ _ = p.map ≫ colimit.ι _ _
  rw [Category.assoc, colimit.w]

/-- Equality of homotopy classes at two original finite stages after stabilization
is equivalent to equality after passage to one common finite stage. The full
relative-boundary homotopy on the finite simplicial prism descends with its endpoints. -/
theorem stableCosetPi_eq_iff_common_stage (d k l : ℕ)
    (a : KanComplex.π (d + 1) ((topPLCosetTower F).obj k) (topPLIdentityVertex (realAxisModel F k)))
    (b : KanComplex.π (d + 1) ((topPLCosetTower F).obj l)
      (topPLIdentityVertex (realAxisModel F l))) :
    stableCosetStagePi F k (d + 1) a = stableCosetStagePi F l (d + 1) b ↔
      ∃ (m : ℕ) (u : k ⟶ m) (v : l ⟶ m),
        cosetTowerPi F u (d + 1) a = cosetTowerPi F v (d + 1) b := by
  constructor
  · obtain ⟨p, rfl⟩ := KanComplex.π.mk_surjective a
    obtain ⟨q, rfl⟩ := KanComplex.π.mk_surjective b
    let Q := topPLCosetTower F
    let P := sendPointed (colimit.ι Q k) (stableCoset_stage_vertex F k) p
    let T := sendPointed (colimit.ι Q l) (stableCoset_stage_vertex F l) q
    have : KanComplex (colimit Q) := stableTopPLCosetSSet_kanComplex F
    intro he
    change KanComplex.π.mk P = KanComplex.π.mk T at he
    obtain ⟨H⟩ := KanComplex.π.mk_eq_mk_iff_nonempty_homotopy.mp he
    obtain ⟨s, h, hh⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Q) H.h
    let m := max k (max l s)
    let u : k ⟶ m := homOfLE (le_max_left _ _)
    let v : l ⟶ m := homOfLE ((le_max_left _ _).trans (le_max_right _ _))
    let w : s ⟶ m := homOfLE ((le_max_right _ _).trans (le_max_right _ _))
    let j := colimit.ι Q m
    have : Mono j := stableCoset_stage_mono F m
    let h' := h ≫ Q.map w
    have hh' : h' ≫ j = H.h :=
      (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (colimit.w Q w)).trans hh)
    refine ⟨m, u, v, KanComplex.π.mk_eq_mk_of_homotopy
      (p := sendPointed (Q.map u) (cosetTower_map_vertex F u) p)
      (q := sendPointed (Q.map v) (cosetTower_map_vertex F v) q)
      { h := h', h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · apply (cancel_mono j).mp
      change (ι₀ ≫ h') ≫ j = (p.map ≫ Q.map u) ≫ colimit.ι Q m
      rw [Category.assoc, hh', H.h₀, Category.assoc, colimit.w]
      rfl
    · apply (cancel_mono j).mp
      change (ι₁ ≫ h') ≫ j = (q.map ≫ Q.map v) ≫ colimit.ι Q m
      rw [Category.assoc, hh', H.h₁, Category.assoc, colimit.w]
      rfl
    · rw [SSet.const_comp, SSet.comp_const]
      apply (cancel_mono j).mp
      rw [Category.assoc, hh', H.rel, SSet.const_comp, SSet.comp_const, SSet.const_comp]
      exact congrArg SSet.const (stableCoset_stage_vertex F m).symm
  · rintro ⟨m, u, v, h⟩
    rw [← towerPi_then_stable F u, ← towerPi_then_stable F v, h]

end Smoothability.TopologicalHomeomorphismFamily
