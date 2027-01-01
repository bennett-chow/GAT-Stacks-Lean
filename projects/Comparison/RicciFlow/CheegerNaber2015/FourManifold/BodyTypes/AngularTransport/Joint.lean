import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.Ambient

/-! Combine the disjoint supported angular corrections on all marked ends of one body. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold

theorem exists_joint_disjoint_diffeomorph {E M H ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [Finite ι] (K : ι → Set M)
    (hdis : Pairwise fun i j => Disjoint (K i) (K j)) (D : ι → M ≃ₘ⟮I, I⟯ M)
    (hfix : ∀ i x, x ∉ K i → D i x = x) :
    ∃ F : M ≃ₘ⟮I, I⟯ M, (∀ i x, x ∈ K i → F x = D i x) ∧
      ∀ x, (∀ i, x ∉ K i) → F x = x := by
  classical
  let := Fintype.ofFinite ι
  have hmem {i x} (hx : x ∈ K i) : D i x ∈ K i := by
    by_contra hn
    have he := (D i).injective (hfix i _ hn)
    exact hn (he.symm ▸ hx)
  have haux (s : Finset ι) : ∃ F : M ≃ₘ⟮I, I⟯ M, (∀ i ∈ s, ∀ x ∈ K i, F x = D i x) ∧
      ∀ x, (∀ i ∈ s, x ∉ K i) → F x = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl I _ ∞,by simp,fun _ _ => rfl⟩
    | insert i s his ih =>
      obtain ⟨F,hF,hout⟩ := ih
      refine ⟨F.trans (D i),?_,?_⟩
      · intro j hj x hx
        rw [Finset.mem_insert] at hj
        change D i (F x) = D j x
        rcases hj with rfl|hj
        · rw [hout x (fun k hk => fun h => Set.disjoint_left.mp
            (hdis (show j ≠ k from fun he => his (he ▸ hk))) hx h)]
        · rw [hF j hj x hx]
          exact hfix _ _ fun h => Set.disjoint_left.mp
            (hdis (show i ≠ j from fun he => his (he ▸ hj))) h (hmem hx)
      · intro x hx
        change D i (F x) = x
        rw [hout x (fun k hk => hx k (Finset.mem_insert_of_mem hk)),hfix i x
          (hx i (Finset.mem_insert_self ..))]
  obtain ⟨F,hF,hout⟩ := haux Finset.univ
  exact ⟨F,fun i => hF i (Finset.mem_univ _),fun x hx => hout x fun i _ => hx i⟩

end DifferentialGeometry.FourManifold
