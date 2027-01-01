import Continuation.KirbySiebenmannCosetKan.Endpoints
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-! A Kan fibration with a Kan source and surjective vertex map has a Kan target. -/
noncomputable section
open CategoryTheory MonoidalCategory SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
namespace Smoothability.HornTransport
universe u

/-- A filler for every horn map gives the ordinary Kan condition. -/
theorem kan_of_horn_extensions {B : SSet.{u}}
    (h : ∀ (n : ℕ) (i : Fin (n + 2)) (f : (horn (n + 1) i : SSet) ⟶ B),
      ∃ g : Δ[n + 1] ⟶ B, f = (horn (n + 1) i).ι ≫ g) : KanComplex B := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨g, hg⟩ := h n i hf.desc
  refine ⟨g, fun j hj => ?_⟩
  have he := congrArg (horn.ι i j hj ≫ ·) hg
  rw [hf.ι_desc, ← Category.assoc, horn.ι_ι] at he
  exact he.symm

/-- Every map of an ordinary horn lifts into the source of a vertex-surjective
fibration. Two interval lifts transport a chosen lift at the distinguished vertex
along the horn's contraction. -/
theorem lift_horn_of_surjective_vertices {E B : SSet.{u}} (p : E ⟶ B) (hp : Fibration p)
    (hs : Function.Surjective (p.app (.op ⦋0⦌))) {n : ℕ} {i : Fin (n + 2)}
    (h : (horn (n + 1) i : SSet) ⟶ B) :
    ∃ l : (horn (n + 1) i : SSet) ⟶ E, l ≫ p = h := by
  let A := (horn.{u} (n + 1) i : SSet)
  obtain ⟨v, c, d, hzero, hone, htip⟩ := horn_contraction_cylinders.{u} n i
  obtain ⟨u, hu⟩ := hs (h.app _ v)
  have sq : CommSq (SSet.const u) (ι₁ : A ⟶ A ⊗ Δ[1]) p (d ≫ h) := ⟨by
    rw [← Category.assoc, htip, SSet.const_comp, SSet.const_comp, hu]⟩
  have : sq.HasLift := (cylinder_endpoint_lifting p hp A).2.sq_hasLift sq
  have sq' : CommSq (ι₀ ≫ sq.lift) (ι₀ : A ⟶ A ⊗ Δ[1]) p (c ≫ h) := ⟨by
    rw [Category.assoc, sq.fac_right, ← Category.assoc, ← hzero, Category.assoc]⟩
  have : sq'.HasLift := (cylinder_endpoint_lifting p hp A).1.sq_hasLift sq'
  exact ⟨ι₁ ≫ sq'.lift, by
    rw [Category.assoc, sq'.fac_right, ← Category.assoc, hone, Category.id_comp]⟩

/-- The target of a Kan fibration is Kan if the source is Kan and the projection
is onto vertices. -/
theorem kan_target_of_fibration_surjective_vertices {E B : SSet.{u}} [KanComplex E]
    (p : E ⟶ B) (hp : Fibration p) (hs : Function.Surjective (p.app (.op ⦋0⦌))) :
    KanComplex B := by
  apply kan_of_horn_extensions
  intro n i h
  obtain ⟨l, hl⟩ := lift_horn_of_surjective_vertices p hp hs h
  obtain ⟨f, hf⟩ := KanComplex.hornFilling l
  exact ⟨f ≫ p, hl.symm.trans ((congrArg (· ≫ p) hf).trans (Category.assoc _ _ _))⟩

end Smoothability.HornTransport
