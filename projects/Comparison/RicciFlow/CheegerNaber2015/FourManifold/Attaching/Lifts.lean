import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.GroupOrder
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Topology.Covering.SmoothLift.Regularity

/-! Genuine equivariant lifts of smooth maps on round spherical space forms. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : SimplyConnectedSpace S :=
  RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 3) (by decide)

/-- Every diffeomorphism of genuine spherical quotients lifts to a smooth diffeomorphism
of the universal covering sphere, with arbitrary compatible marked lifts. -/
theorem exists_round_diffeomorph_lift (D Q : RoundSphereQuotient V 3)
    (f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (a b : S) (hab : Q.proj b = f (D.proj a)) :
    ∃ L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S, L a = b ∧ ∀ x, Q.proj (L x) = f (D.proj x) := by
  obtain ⟨F,hFa,hF,hFs⟩ := DifferentialGeometry.Topology.exists_contMDiff_lift_of_simplyConnected
    Q.isCoveringMap_proj (round_quotient_local_diffeomorph Q) (f ∘ D.proj)
    (f.contMDiff.comp D.proj_smooth) a b hab
  obtain ⟨G,hGb,hG,hGs⟩ := DifferentialGeometry.Topology.exists_contMDiff_lift_of_simplyConnected
    D.isCoveringMap_proj (round_quotient_local_diffeomorph D) (f.symm ∘ Q.proj)
    (f.symm.contMDiff.comp Q.proj_smooth) b a (by simp [hab])
  have hGF : (G ∘ F : S → S) = id := by
    refine D.isCoveringMap_proj.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ a ?_
    · funext x
      change D.proj (G (F x)) = D.proj x
      simp only [hG,Function.comp_apply,hF,f.symm_apply_apply]
    · change G (F a) = a
      rw [hFa,hGb]
  have hFG : (F ∘ G : S → S) = id := by
    refine Q.isCoveringMap_proj.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ b ?_
    · funext x
      change Q.proj (F (G x)) = Q.proj x
      simp only [hF,Function.comp_apply,hG,f.apply_symm_apply]
    · change F (G b) = b
      rw [hGb,hFa]
  exact ⟨⟨⟨F,G,fun x => congrFun hGF x,fun x => congrFun hFG x⟩,hFs,hGs⟩,hFa,hF⟩

/-- A single deck action intertwines each source translate on the whole connected sphere. -/
theorem round_lift_deck_action (D Q : RoundSphereQuotient V 3)
    {f : D.Q → Q.Q} {L : S → S} (hL : Continuous L) (hp : ∀ x, Q.proj (L x) = f (D.proj x))
    (γ : D.Γ) : ∃ δ : Q.Γ, ∀ x, L (sphereDiffeo (n := 3) (D.ρ γ) x) =
      sphereDiffeo (n := 3) (Q.ρ δ) (L x) := by
  let a : S := Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ (r := (1:ℝ)) zero_le_one)
  have hh (x : S) : Q.proj (L x) = Q.proj (L (sphereDiffeo (n := 3) (D.ρ γ) x)) := by
    rw [hp,hp,D.proj_smul]
  obtain ⟨δ,hδ⟩ := Q.proj_eq_imp _ _ (hh a)
  let A := sphereDiffeo (n := 3) (D.ρ γ)
  let B := sphereDiffeo (n := 3) (Q.ρ δ)
  have he : L ∘ A = B ∘ L := by
    apply Q.isCoveringMap_proj.eq_of_comp_eq (hL.comp A.continuous) (B.continuous.comp hL)
      _ a hδ.symm
    funext x
    change Q.proj (L (A x)) = Q.proj (B (L x))
    rw [show Q.proj (B (L x)) = Q.proj (L x) from Q.proj_smul δ _]
    exact (hh x).symm
  exact ⟨δ,congrFun he⟩

end DifferentialGeometry.FourManifold
