import RicciFlow.CheegerNaber2015.FourManifold.Attaching.IsometryClasses
import RicciFlow.CheegerNaber2015.FourManifold.Attaching.DeckStability
import RicciFlow.CheegerNaber2015.FourManifold.Attaching.FirstDerivative

/-! Smooth stability and finite attaching classes on actual round spherical quotients. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.Manifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- First-jet closeness of two attaching diffeomorphisms after using the second one to
identify the target. A compatible lift is compared to the identity on the compact unit sphere. -/
def RoundAttachingFirstJetBound {D Q : RoundSphereQuotient V 3}
    (f g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (c : ℝ) : Prop :=
  ∃ L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S, (∀ z : S, f (D.proj z) = g (D.proj (L z))) ∧
    RoundLiftFirstJetBound L c

/-- The quantitative bound on the first jet is sufficient to isotope the original attaching
maps, without a prescribed deck-group automorphism or an isotopy hypothesis. -/
theorem smoothlyIsotopic_of_attaching_firstJet {D Q : RoundSphereQuotient V 3}
    (f g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) {c : ℝ≥0} (hc : c < 1)
    (hΓ : 2 * (Nat.card D.Γ : ℝ) * c < 1) (h : RoundAttachingFirstJetBound f g c) :
    SmoothlyIsotopic g f := by
  obtain ⟨L,hp,hb⟩ := h
  have hL (z : S) : (f.trans g.symm) (D.proj z) = D.proj (L z) := by
    change g.symm (f (D.proj z)) = _
    rw [hp,g.symm_apply_apply]
  exact smoothlyIsotopic_of_relative f g
    (smoothlyIsotopic_of_small_centralizing_lift D _ L hL
      (round_lift_centralizes_of_small D _ L hL c hΓ (fun z => (hb z).1)) hc hb.lipschitz)

/-- The attaching-map finiteness input in §8.4. A whole fixed first-jet neighborhood of
all round isometries has only finitely many smooth isotopy classes, represented by isometries. -/
theorem exists_finite_round_attaching_isotopy_classes (D Q : RoundSphereQuotient V 3) :
    ∃ c : ℝ, 0 < c ∧ ∃ F : Finset (D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q),
      (∀ b ∈ F, Diffeomorph.pullbackMetricCross Q.gQuot b = D.gQuot) ∧
      ∀ f g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q, Diffeomorph.pullbackMetricCross Q.gQuot g = D.gQuot →
        RoundAttachingFirstJetBound f g c → ∃ b ∈ F, SmoothlyIsotopic b f := by
  have hN : 1 ≤ (Nat.card D.Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := D.Γ)
  let c : ℝ≥0 := ⟨(4 * (Nat.card D.Γ : ℝ))⁻¹,by positivity⟩
  have hc : (c : ℝ) = (4 * (Nat.card D.Γ : ℝ))⁻¹ := rfl
  have hsmall : c < 1 := by
    change (c : ℝ) < 1
    rw [hc,inv_lt_one₀ (by positivity)]
    linarith
  have hm : 2 * (Nat.card D.Γ : ℝ) * (c : ℝ) < 1 := by
    rw [hc,← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  obtain ⟨F,hF,hcover⟩ := exists_finite_round_isometry_isotopy_classes D Q
  refine ⟨c,by rw [hc]; positivity,F,hF,fun f g hg hfg => ?_⟩
  obtain ⟨b,hb,hg'⟩ := hcover g hg
  exact ⟨b,hb,hg'.trans (smoothlyIsotopic_of_attaching_firstJet f g hsmall hm hfg)⟩

end DifferentialGeometry.FourManifold
