/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.Uniform
import DifferentialGeometry.Geometry.Metric.Sphere.FreeOrthogonalAction

/-! When both shell groups have equal order, the chosen normalization conjugates them exactly. -/
noncomputable section
open Set Manifold Metric Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

theorem IsAlignedShellTransition.exists_deck_equivalence
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M] {Q D : RoundSphereQuotient V 3}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    {e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞}
    {l r : ℝ} {K : Set V} {η ε : ℝ} {A : V ≃ₗᵢ[ℝ] V} {F : V → V}
    (H : IsAlignedShellTransition Q D e e' l r K η ε A F)
    (hc : Nat.card Q.Γ = Nat.card D.Γ) :
    ∃ f : Q.Γ ≃* D.Γ, ∀ γ x, A (Q.ρ γ x) = D.ρ (f γ) (A x) := by
  classical
  choose f hf using H.deck
  have hi : Injective f := by
    intro γ γ' h
    apply orth_rep_injective_of_free_sphere_action Q.ρ Q.action_free
    ext1 x
    apply A.injective
    rw [hf,hf,h]
  have hm (γ γ' : Q.Γ) : f (γ * γ') = f γ * f γ' := by
    apply orth_rep_injective_of_free_sphere_action D.ρ D.action_free
    ext1 y
    obtain ⟨x,rfl⟩ := A.surjective y
    rw [← hf,map_mul,map_mul]
    change A (Q.ρ γ (Q.ρ γ' x)) = D.ρ (f γ) (D.ρ (f γ') (A x))
    rw [hf,hf]
  have hsur : Surjective f := by
    let := Fintype.ofFinite Q.Γ
    let := Fintype.ofFinite D.Γ
    by_contra hnot
    simpa only [← Nat.card_eq_fintype_card,hc,lt_self_iff_false] using
      Fintype.card_lt_of_injective_not_surjective f hi hnot
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨hi,hsur⟩, map_mul' := hm },hf⟩

end DifferentialGeometry.FourManifold
