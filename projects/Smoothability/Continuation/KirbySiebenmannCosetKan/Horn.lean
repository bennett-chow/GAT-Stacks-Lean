import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! A simplicial contraction of a horn through the distinguished vertex using two cylinders. -/
noncomputable section
open CategoryTheory SSet MonoidalCategory Opposite Set
open scoped Simplicial
namespace Smoothability.HornTransport
universe u

private def move {n : ℕ} (i : Fin (n + 2)) (tip : Bool) (t : Fin 2) (x : Fin (n + 2)) :
    Fin (n + 2) := if t = 0 then min x i else if tip then i else x

private theorem move_mono {n : ℕ} (i : Fin (n + 2)) (tip : Bool)
    {s t : Fin 2} {x y : Fin (n + 2)} (hst : s ≤ t) (hxy : x ≤ y) :
    move i tip s x ≤ move i tip t y := by
  by_cases ht : t = 0
  · have hs : s = 0 := le_antisymm (ht ▸ hst) (Fin.zero_le _)
    simp only [move, ht, hs, ite_true, min_le_min_right i hxy]
  · by_cases hs : s = 0
    · cases tip <;> simp only [move, ht, hs, ite_false, ite_true, Bool.false_eq_true,
        min_le_right, (min_le_left x i).trans hxy]
    · cases tip <;> simp only [move, ht, hs, ite_false, ite_true, Bool.false_eq_true, le_refl, hxy]

private def movedSimplex {n : ℕ} (i : Fin (n + 2)) (tip : Bool) {d : SimplexCategoryᵒᵖ}
    (x : (horn.{u} (n + 1) i).obj d) (t : Δ[1].obj d) : (horn.{u} (n + 1) i).obj d := by
  let v := stdSimplex.asOrderHom x.val
  let s := stdSimplex.asOrderHom t
  let h : Fin (d.unop.len + 1) →o Fin (n + 2) :=
    ⟨fun j => move i tip (s j) (v j), fun _ _ hj => move_mono i tip (s.monotone hj) (v.monotone hj)⟩
  refine ⟨stdSimplex.objMk h, (mem_horn_iff_notMem_range _ _).mpr ?_⟩
  obtain ⟨k, hki, hk⟩ := (mem_horn_iff_notMem_range x.val i).mp x.property
  refine ⟨k, hki, ?_⟩
  rintro ⟨j, hj⟩
  change move i tip (s j) (v j) = k at hj
  have hdis : v j ≠ k := fun e => hk ⟨j, e⟩
  unfold move at hj
  split at hj
  · rcases min_choice (v j) i with e | e
    · exact hdis (e.symm.trans hj)
    · exact hki (e.symm.trans hj).symm
  · split at hj
    · exact hki hj.symm
    · exact hdis hj

private def slide {n : ℕ} (i : Fin (n + 2)) (tip : Bool) :
    (horn.{u} (n + 1) i : SSet) ⊗ Δ[1] ⟶ (horn (n + 1) i : SSet) where
  app d := ↾fun z => movedSimplex i tip (d := d) z.1 z.2
  naturality := by
    intro _ _ _
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    rfl

private def tipVertex {n : ℕ} (i : Fin (n + 2)) : (horn.{u} (n + 1) i : SSet) _⦋0⦌ := by
  refine ⟨stdSimplex.const (n + 1) i (op ⦋0⦌), (mem_horn_iff_notMem_range _ _).mpr ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, hj, fun ⟨_, h⟩ => hj h.symm⟩

/-- The ordinary simplicial horn has two actual cylinders with the same initial map,
one ending at the identity and the other at the constant distinguished vertex. Moving
vertices can only retain a previous label or replace it with i, so previously missing
labels distinct from i stay missing. -/
theorem horn_contraction_cylinders (n : ℕ) (i : Fin (n + 2)) :
    let A := (horn.{u} (n + 1) i : SSet)
    ∃ (v : A _⦋0⦌) (c d : A ⊗ Δ[1] ⟶ A), ι₀ ≫ c = ι₀ ≫ d ∧
      ι₁ ≫ c = 𝟙 A ∧ ι₁ ≫ d = SSet.const v := by
  refine ⟨tipVertex i, slide i false, slide i true, ?_, ?_, ?_⟩
  all_goals
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    first | rfl |
      (apply ULift.down_injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl)

end Smoothability.HornTransport
