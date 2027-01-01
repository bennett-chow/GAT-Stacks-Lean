import Continuation.KirbySiebenmannKisterDeformation.Endpoint

/-! Simultaneous original transitions and continuous inverse coordinates at their endpoints. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson
open scoped unitInterval

example {M : Type*} [TopologicalSpace M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ i j,
          ∃ F : C(W × I, C(Model4, Model4)), ∃ Z : C(W × Model4, Model4),
            (∀ y, F (y, 0) = A i j y) ∧
            (∀ y v, Z (y, F (y, 1) v) = v) ∧ (∀ y v, F (y, 1) (Z (y, v)) = v) := by
  obtain ⟨W, hb, r, hr, A, hA, h⟩ := exists_local_diagonal_transition_homeomorphism_endpoints c b
  refine ⟨W, hb, r, hr, A, hA, fun i j => ?_⟩
  obtain ⟨F, G, hs, _, he, _⟩ := h i j
  let Z : C(W × Model4, Model4) := ⟨fun z => (G.homeomorph.symm z).2,
    G.continuous_inverse_evaluation⟩
  refine ⟨F, Z, hs, ?_, ?_⟩
  · intro y v
    change (G.homeomorph.symm (y, F (y, 1) v)).2 = v
    rw [← he y v, G.homeomorph.symm_apply_apply]
  · intro y v
    have hp : (y, Z (y, v)) = G.homeomorph.symm (y, v) :=
      Prod.ext (G.inverse_projection (y, v)).symm rfl
    have h := he y (Z (y, v))
    rw [hp, G.homeomorph.apply_symm_apply] at h
    exact (congrArg Prod.snd h).symm
