/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphCocycle
import OriginalDiscGraphFieldSources

/-! # A common inverse tuple over all affine base charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Affineness and section generation of the original chart intersections.
The same ambient coordinate sections are restricted to the intersections. -/
def nativeDiscChartGeneration (p : M ⟶ X) {ι : Type*}
    (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)) : Prop :=
  ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U → ∀ i, Nonempty (V i) →
    let Y := V i ⊓ p ⁻¹ᵁ U
    IsAffineOpen Y ∧
      letI := (p.appLE U Y inf_le_right).hom.toAlgebra
      Algebra.adjoin Γ(X, U)
        (Set.range (fun j => M.presheaf.map (homOfLE (show Y ≤ V i from inf_le_left)).op
          (z i j))) = ⊤

/-- All affine base charts use one normalized tuple in the actual
base function field, determined before the base chart is chosen. -/
def nativeDiscGraphPresentationContract [IsIntegral M] [IsIntegral X] (p : M ⟶ X) : Prop :=
  ∀ W : X.Opens, Nonempty W → IsIso (p ∣_ W) →
    ∀ {ι : Type*} (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)),
      nativeDiscCoordinateCover V z → nativeDiscChartGeneration p V z →
      ∃ x : ι → X.functionField, (∃ i, x i = 1) ∧ (∀ i, x i ≠ 0 ↔ Nonempty (V i)) ∧
        ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U → nativeDiscGraphCharts p U x

variable [IsIntegral M] [IsIntegral X]

private lemma chart_meets_preimage (p : M ⟶ X) (W : X.Opens) [Nonempty W]
    [IsIso (p ∣_ W)] (U : X.Opens) [Nonempty U] (V : M.Opens) [Nonempty V] :
    Nonempty (V ⊓ p ⁻¹ᵁ U : M.Opens) := by
  have h {S : Scheme} [IsIntegral S] (O : S.Opens) [hO : Nonempty O] :
      genericPoint S ∈ O :=
    ((genericPoint_spec S).mem_open_set_iff O.isOpen).mpr (by simpa using hO)
  obtain ⟨m, hm⟩ := (ConcreteCategory.bijective_of_isIso (p ∣_ W).base).surjective
    (⟨genericPoint X, h W⟩ : W)
  have he : p m.val = genericPoint X := (morphismRestrict_base_coe p W m).symm.trans
    (congrArg Subtype.val hm)
  have : Nonempty (p ⁻¹ᵁ U) := ⟨⟨m.val, show p m.val ∈ U by rw [he]; exact h U⟩⟩
  exact ⟨⟨genericPoint M, h V, h (p ⁻¹ᵁ U)⟩⟩

/-- Choose the tuple once for all base charts. On each graph
intersection transport the actual restriction of each coordinate. -/
theorem native_disc_graph_presentation (p : M ⟶ X) :
    nativeDiscGraphPresentationContract p := by
  intro W hw hi ι V z hc hgen
  obtain ⟨F, hF⟩ := native_disc_graph_injections p W hw hi
  obtain ⟨x, ⟨i, h1⟩, hn, hx⟩ := native_disc_graph_cocycle M V z hc
  have ht (k : ι) : F (x k) ≠ 0 ↔ Nonempty (V k) := by
    rw [← hn, ← map_zero F, ne_eq, F.injective.eq_iff]
  refine ⟨fun k => F (x k), ⟨i, (congrArg F h1).trans (map_one F)⟩, ht, ?_⟩
  intro U hU hu
  let Y (k : ι) := V k ⊓ p ⁻¹ᵁ U
  refine ⟨Y, ?_, ?_⟩
  · intro m hm
    obtain ⟨k, hk⟩ := hc.1 m
    exact ⟨k, (ht k).mpr ⟨⟨m, hk⟩⟩, hk, hm⟩
  intro k hk
  have hv := (ht k).mp hk
  have : Nonempty (Y k) := chart_meets_preimage p W U (V k)
  obtain ⟨ha, hg⟩ := hgen U hu k hv
  have e : Y k ≤ p ⁻¹ᵁ U := inf_le_right
  let : Algebra Γ(X, U) Γ(M, Y k) := (p.appLE U (Y k) e).hom.toAlgebra
  obtain ⟨f, hf, he⟩ := (hF U hu).2 (Y k) e
  let a := homOfLE (show Y k ≤ V k from inf_le_left)
  refine ⟨e, ha, fun j => M.presheaf.map a.op (z k j), f, hf, ?_, hg, ?_⟩
  · intro j
    rw [he, ← map_div₀, ← hx k j]
    unfold Scheme.germToFunctionField
    rw [M.presheaf.germ_res_apply]
  intro j
  rw [M.basicOpen_res, hc.2.2.1]
  unfold Y
  exact le_antisymm
    (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_graph_presentation))

end DifferentialGeometry.PDE.RicciFlow
end
