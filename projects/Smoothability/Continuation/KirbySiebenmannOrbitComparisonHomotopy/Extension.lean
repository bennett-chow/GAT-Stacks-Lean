import Continuation.KirbySiebenmannCosetKan.Endpoints
import Continuation.KirbySiebenmannHomogeneousBar.Homogeneous

/-! Extending into an explicitly contracted Kan simplicial set along any monomorphism. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
namespace Smoothability.HornTransport
universe u

/-- Every map into a Kan simplicial set with a specified contraction extends across
any simplicial monomorphism. The pushout of its cylinder with the initial endpoint
carries the given contraction on the prescribed subspace. -/
theorem extension_of_kan_contraction {E A D : SSet.{u}} [KanComplex E]
    (v : E _⦋0⦌) (H : SSet.Homotopy (SSet.const v) (𝟙 E))
    (i : A ⟶ D) [Mono i] (f : A ⟶ E) : ∃ g : D ⟶ E, f = i ≫ g := by
  let t := (horn.{u} 1 (0 : Fin 2)).ι
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i t
  let c := (f ▷ Δ[1]) ≫ H.h
  have hc : ((curriedTensor SSet).map i).app _ ≫ SSet.const v =
      ((curriedTensor SSet).obj A).map t ≫ c := by
    change (i ▷ _) ≫ SSet.const v = (A ◁ (horn 1 (0 : Fin 2)).ι) ≫ (f ▷ Δ[1]) ≫ H.h
    rw [whisker_zero_horn_endpoint, Category.assoc, ← Category.assoc (ι₀ : A ⟶ _) _ _,
      ι₀_comp, Category.assoc, H.h₀, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  let w := P.isPushout.desc (SSet.const v) c hc
  have ha : anodyneExtensions P.ι :=
    anodyneExtensions_pushoutObjObjι P (anodyneExtensions.horn_ι (n := 1) 0)
  have hs : CommSq w P.ι (terminal.from E) (terminal.from _) := ⟨by subsingleton⟩
  have : hs.HasLift := (ha _ (mem_fibrations (terminal.from E))).sq_hasLift hs
  have he : (i ▷ Δ[1]) ≫ hs.lift = c := by
    change ((curriedTensor SSet).map i).app _ ≫ hs.lift = c
    rw [← P.inr_ι, Category.assoc, hs.fac_left]
    exact P.isPushout.inr_desc _ _ _
  refine ⟨ι₁ ≫ hs.lift, Eq.symm ?_⟩
  rw [← Category.assoc, ← ι₁_comp, Category.assoc, he]
  change ι₁ ≫ (f ▷ Δ[1]) ≫ H.h = f
  rw [← Category.assoc, ι₁_comp, Category.assoc, H.h₁, Category.comp_id]

end Smoothability.HornTransport
