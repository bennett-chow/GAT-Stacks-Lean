/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphSpan
import OriginalDiscGraphCocycleSources

/-! # Generation on intersections from the original source coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Only generation on the original source charts is required.
The graph intersections and the base algebra are determined by p. -/
def nativeDiscGraphGenerationContract (p : M ⟶ X) : Prop :=
  ∀ {S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [IsSeparated f]
    {ι : Type*} (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)),
    (∀ i, Nonempty (V i) → IsAffineOpen (V i) ∧
      letI := ((p ≫ f).appLE ⊤ (V i) (by simp)).hom.toAlgebra
      Algebra.adjoin Γ(S, ⊤) (Set.range (z i)) = ⊤) →
    nativeDiscChartGeneration p V z

/-- Restrict the source coordinates and generate the whole graph
algebra over the target chart. Base scalars are already pullbacks. -/
theorem native_disc_graph_generation (p : M ⟶ X) : nativeDiscGraphGenerationContract p := by
  intro S _ f _ ι V z h U _ hU i hi
  obtain ⟨hv, hgen⟩ := h i hi
  obtain ⟨hy, hs⟩ := native_disc_graph_span p f U (V i) hU hv
  let Y := V i ⊓ p ⁻¹ᵁ U
  let a := M.presheaf.map (homOfLE (show Y ≤ V i from inf_le_left)).op
  let b := p.appLE U Y inf_le_right
  let : Algebra Γ(X, U) Γ(M, Y) := b.hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(M, V i) := ((p ≫ f).appLE ⊤ (V i) (by simp)).hom.toAlgebra
  let R := Algebra.adjoin Γ(X, U) (Set.range (fun j => a (z i j)))
  have hb (x : Γ(X, U)) : b x ∈ R := R.algebraMap_mem x
  have ha (x : Γ(M, V i)) : a x ∈ R := by
    have hx : x ∈ Algebra.adjoin Γ(S, ⊤) (Set.range (z i)) := by
      rw [hgen]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Algebra.subset_adjoin ⟨j, rfl⟩
    | algebraMap r =>
      have he : ((p ≫ f).appLE ⊤ (V i) (by simp)) ≫ a = f.appLE ⊤ U (by simp) ≫ b := by
        unfold a b
        exact ((p ≫ f).appLE_map (U := ⊤) (V := V i) (by simp)
          (homOfLE (show Y ≤ V i from inf_le_left)).op).trans
            (Scheme.Hom.appLE_comp_appLE p f ⊤ U Y (by simp) inf_le_right).symm
      have he' := hb (f.appLE ⊤ U (by simp) r)
      rw [← CommRingCat.comp_apply, ← he] at he'
      exact he'
    | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact R.mul_mem hx hy
  refine ⟨hy, top_unique ?_⟩
  exact fun x _ => hs R.toSubring ha hb x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_graph_generation))

end DifferentialGeometry.PDE.RicciFlow
end
