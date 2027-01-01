/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphSpan

/-! # Restricting a coordinate cover to the given closed model -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Pull back actual coordinates and section generation along a
closed immersion over the ground scheme. -/
def nativeDiscGraphImmersionContract (i : M ⟶ X) : Prop :=
  IsClosedImmersion i →
  ∀ {S : Scheme.{u}} (g : X ⟶ S) (q : M ⟶ S), q = i ≫ g →
    ∀ {ι : Type*} (V : ι → X.Opens) (z : ∀ k, ι → Γ(X, V k)),
      nativeDiscCoordinateCover V z →
      (∀ k, IsAffineOpen (V k) ∧
        letI := (g.appLE ⊤ (V k) (by simp)).hom.toAlgebra
        Algebra.adjoin Γ(S, ⊤) (Set.range (z k)) = ⊤) →
      let Y := fun k => i ⁻¹ᵁ V k
      let w := fun k j => i.app (V k) (z k j)
      nativeDiscCoordinateCover Y w ∧
        ∀ k, IsAffineOpen (Y k) ∧
          letI := (q.appLE ⊤ (Y k) (by simp)).hom.toAlgebra
          Algebra.adjoin Γ(S, ⊤) (Set.range (w k)) = ⊤

private lemma restrict_pull (i : M ⟶ X) {U V : X.Opens} (e : V ≤ U)
    (x : Γ(X, U)) :
    M.presheaf.map (homOfLE (show i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U from fun _ h => e h)).op (i.app U x) =
      i.app V (X.presheaf.map (homOfLE e).op x) := by
  exact congrArg (fun f : Γ(X, U) ⟶ Γ(M, i ⁻¹ᵁ V) => f x)
    (i.naturality (homOfLE e).op).symm

private lemma pulled_cover (i : M ⟶ X) {ι : Type*} (V : ι → X.Opens)
    (z : ∀ k, ι → Γ(X, V k)) (hc : nativeDiscCoordinateCover V z) :
    nativeDiscCoordinateCover (fun k => i ⁻¹ᵁ V k) (fun k j => i.app (V k) (z k j)) := by
  obtain ⟨h, h1, ho, ht⟩ := hc
  refine ⟨fun m => h (i m), fun k => ?_, fun k j => ?_, ?_⟩
  · exact (congrArg (i.app (V k)) (h1 k)).trans (map_one _)
  · rw [← Scheme.preimage_basicOpen, ho]
    rfl
  intro k l j
  let e : V k ⊓ V l ≤ V k := inf_le_left
  let e' : V k ⊓ V l ≤ V l := inf_le_right
  have he := congrArg (i.app (V k ⊓ V l)) (ht k l j)
  rw [map_mul, ← restrict_pull i e, ← restrict_pull i e, ← restrict_pull i e'] at he
  exact he

/-- The coordinate overlap formulas are preserved by naturality,
and affine sections map onto the sections of the closed model. -/
theorem native_disc_graph_immersion (i : M ⟶ X) : nativeDiscGraphImmersionContract i := by
  intro hi S g q hq ι V z hc hg Y w
  subst q
  refine ⟨pulled_cover i V z hc, ?_⟩
  intro k
  obtain ⟨hv, hgen⟩ := hg k
  refine ⟨hv.preimage i, ?_⟩
  let : Algebra Γ(S, ⊤) Γ(X, V k) := (g.appLE ⊤ (V k) (by simp)).hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(M, Y k) := ((i ≫ g).appLE ⊤ (Y k) (by simp)).hom.toAlgebra
  let R := Algebra.adjoin Γ(S, ⊤) (Set.range (w k))
  apply top_unique
  intro y htop
  clear htop
  obtain ⟨x, rfl⟩ := i.app_surjective (V k) hv y
  have hx : x ∈ Algebra.adjoin Γ(S, ⊤) (Set.range (z k)) := by
    rw [hgen]
    exact Algebra.mem_top
  change i.app (V k) x ∈ R
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    have he : g.appLE ⊤ (V k) (by simp) ≫ i.app (V k) =
        (i ≫ g).appLE ⊤ (Y k) (by simp) := by
      rw [i.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE i g ⊤ (V k) (Y k) (by simp) le_rfl
    change (g.appLE ⊤ (V k) (by simp) ≫ i.app (V k)) r ∈ R
    rw [he]
    exact R.algebraMap_mem r
  | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact R.mul_mem hx hy

end DifferentialGeometry.PDE.RicciFlow
end
