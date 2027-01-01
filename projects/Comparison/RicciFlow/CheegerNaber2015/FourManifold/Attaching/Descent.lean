import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Isotopy
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent

/-! Jointly smooth descent of equivariant attaching isotopies along the genuine sphere covering. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private theorem exists_round_quotient_map (D : RoundSphereQuotient V 3) (P : S → S)
    (he : ∀ γ x, P (sphereDiffeo (n := 3) (D.ρ γ) x) = sphereDiffeo (n := 3) (D.ρ γ) (P x)) :
    ∃ f : D.Q → D.Q, ∀ x, f (D.proj x) = D.proj (P x) := by
  let lift (x : D.Q) := (D.proj_surjective x).choose
  have hl (x : D.Q) : D.proj (lift x) = x := (D.proj_surjective x).choose_spec
  refine ⟨fun x => D.proj (P (lift x)),fun x => ?_⟩
  obtain ⟨γ,hγ⟩ := D.proj_eq_imp x (lift (D.proj x)) (hl _).symm
  change D.proj (P (lift (D.proj x))) = D.proj (P x)
  rw [← hγ,he,D.proj_smul]

private theorem smooth_round_quotient_family (D : RoundSphereQuotient V 3)
    (F : ℝ → D.Q → D.Q) (P : ℝ → S → S) (hp : ∀ t z, F t (D.proj z) = D.proj (P t z))
    (hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S => P p.1 p.2)) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × D.Q => F p.1 p.2) := by
  let B (p : D.Q × ℝ) := F p.2 p.1
  have h : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞ B := by
    refine contMDiff_of_comp_surjective_localDiffeomorph _
      (isLocalDiffeomorph_prod_real _ (round_quotient_local_diffeomorph D)) ?_ B ?_
    · rintro ⟨x,t⟩
      obtain ⟨z,rfl⟩ := D.proj_surjective x
      exact ⟨(z,t),rfl⟩
    · have he : B ∘ (fun q : S × ℝ => (D.proj q.1,q.2)) =
          (fun q : S × ℝ => D.proj (P q.2 q.1)) := funext (fun q => hp _ _)
      rw [he]
      exact D.proj_smooth.comp (hs.comp (contMDiff_snd.prodMk contMDiff_fst))
  exact h.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- Any deck-centralizing smooth family of sphere diffeomorphisms descends to a smooth
family of quotient diffeomorphisms, including the inverse family. -/
theorem smoothlyIsotopic_of_round_family (D : RoundSphereQuotient V 3)
    (f g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q) (P : ℝ → S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)
    (he : ∀ t γ x, P t (sphereDiffeo (n := 3) (D.ρ γ) x) =
      sphereDiffeo (n := 3) (D.ρ γ) (P t x))
    (h₀ : ∀ x, f (D.proj x) = D.proj (P 0 x)) (h₁ : ∀ x, g (D.proj x) = D.proj (P 1 x))
    (hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S => P p.1 p.2)) :
    SmoothlyIsotopic f g := by
  have hi : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S => (P p.1).symm p.2) := by
    apply contMDiffOn_univ.mp
    simpa only [Set.univ_prod_univ] using
      DifferentialGeometry.Topology.Manifold.contMDiffOn_diffeomorph_family_symm P isOpen_univ
        (by simpa only [Set.univ_prod_univ] using hs.contMDiffOn)
  have hei (t : ℝ) (γ : D.Γ) (x : S) :
      (P t).symm (sphereDiffeo (n := 3) (D.ρ γ) x) =
        sphereDiffeo (n := 3) (D.ρ γ) ((P t).symm x) := by
    apply (P t).injective
    change P t ((P t).symm _) = P t (sphereDiffeo (n := 3) (D.ρ γ) ((P t).symm x))
    rw [(P t).apply_symm_apply,he,(P t).apply_symm_apply]
  choose F hF using fun t => exists_round_quotient_map D (P t) (he t)
  choose G hG using fun t => exists_round_quotient_map D (P t).symm (hei t)
  have hFs := smooth_round_quotient_family D F (fun t => P t) hF hs
  have hGs := smooth_round_quotient_family D G (fun t => (P t).symm) hG hi
  let H (t : ℝ) : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q := {
    toFun := F t
    invFun := G t
    left_inv := by
      intro x
      obtain ⟨z,rfl⟩ := D.proj_surjective x
      rw [hF,hG,(P t).symm_apply_apply]
    right_inv := by
      intro x
      obtain ⟨z,rfl⟩ := D.proj_surjective x
      rw [hG,hF,(P t).apply_symm_apply]
    contMDiff_toFun := hFs.comp (contMDiff_const.prodMk contMDiff_id)
    contMDiff_invFun := hGs.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨H,?_,?_,hFs,hGs⟩
  · ext x
    obtain ⟨z,rfl⟩ := D.proj_surjective x
    exact (hF 0 z).trans (h₀ z).symm
  · ext x
    obtain ⟨z,rfl⟩ := D.proj_surjective x
    exact (hF 1 z).trans (h₁ z).symm

end DifferentialGeometry.FourManifold
