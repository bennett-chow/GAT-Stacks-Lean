import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Catalogue
import RicciFlow.CheegerNaber2015.FourManifold.Attaching.SmallLift

/-! Finitely many smooth isotopy classes of genuine spherical space form isometries. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.Manifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem smoothlyIsotopic_of_relative {D Q : RoundSphereQuotient V 3}
    (f g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q)
    (H : SmoothlyIsotopic (Diffeomorph.refl (𝓡 3) D.Q ∞) (f.trans g.symm)) :
    SmoothlyIsotopic g f := by
  obtain ⟨P,h₀,h₁,hs,hi⟩ := H
  refine ⟨fun t => (P t).trans g,?_,?_,g.contMDiff.comp hs,
    hi.comp (contMDiff_fst.prodMk (g.symm.contMDiff.comp contMDiff_snd))⟩
  · ext x
    change g (P 0 x) = g x
    rw [h₀]
    rfl
  · ext x
    change g (P 1 x) = f x
    rw [h₁]
    exact g.apply_symm_apply _

private theorem radial_orthogonal (U : V ≃ₗᵢ[ℝ] V) (x : V) :
    sphereRadialExtension (sphereDiffeo (n := 3) U) x = U x := by
  by_cases hx : x = 0
  · simp [hx,sphereRadialExtension]
  rw [sphereRadialExtension_of_ne_zero _ hx]
  change ‖x‖ • U (‖x‖⁻¹ • x) = _
  simp [map_smul,smul_smul,norm_ne_zero_iff.mpr hx]

theorem RoundIsometryLift.isotopic_of_close {D Q : RoundSphereQuotient V 3} {σ : D.Γ → Q.Γ}
    (P B : RoundIsometryLift D Q σ)
    (hd : ‖P.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap -
      B.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap‖ < 1) :
    SmoothlyIsotopic B.map P.map := by
  let U := P.orthogonal.trans B.orthogonal.symm
  let L := sphereDiffeo (n := 3) U
  let A := P.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap -
    B.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap
  apply smoothlyIsotopic_of_relative
  apply smoothlyIsotopic_of_small_centralizing_lift D _ L (c := ‖A‖₊)
  · intro z
    apply B.map.injective
    change B.map (B.map.symm (P.map (D.proj z))) = B.map (D.proj (L z))
    rw [B.map.apply_symm_apply,P.projection,B.projection]
    apply congrArg Q.proj
    exact Subtype.ext (B.orthogonal.apply_symm_apply _).symm
  · intro γ z
    apply Subtype.ext
    apply B.orthogonal.injective
    change B.orthogonal (B.orthogonal.symm (P.orthogonal (D.ρ γ z))) =
      B.orthogonal (D.ρ γ (B.orthogonal.symm (P.orthogonal z)))
    rw [B.orthogonal.apply_symm_apply,P.deck,B.deck,B.orthogonal.apply_symm_apply]
  · exact_mod_cast hd
  · have he (x : V) : sphereRadialExtension L x - x = B.orthogonal.symm (A x) := by
      rw [show sphereRadialExtension L x = U x from radial_orthogonal U x]
      change B.orthogonal.symm (P.orthogonal x) - x =
        B.orthogonal.symm (P.orthogonal x - B.orthogonal x)
      rw [map_sub,B.orthogonal.symm_apply_apply]
    simp_rw [he]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [B.orthogonal.symm.dist_map,dist_eq_norm,← map_sub,dist_eq_norm]
    exact A.le_opNorm _

/-- All isometries between two actual round spherical three-manifolds are smoothly isotopic
to members of one finite family of genuine isometries. -/
theorem exists_finite_round_isometry_isotopy_classes (D Q : RoundSphereQuotient V 3) :
    ∃ F : Finset (D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q),
      (∀ f ∈ F, Diffeomorph.pullbackMetricCross Q.gQuot f = D.gQuot) ∧
      ∀ f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q, Diffeomorph.pullbackMetricCross Q.gQuot f = D.gQuot →
        ∃ b ∈ F, SmoothlyIsotopic b f := by
  obtain ⟨F,hF,hcov⟩ := exists_finite_round_isometry_net D Q 1 zero_lt_one
  refine ⟨F,hF,fun f hf => ?_⟩
  obtain ⟨σ,P,B,rfl,hB,hd⟩ := hcov f hf
  exact ⟨B.map,hB,P.isotopic_of_close B hd⟩

end DifferentialGeometry.FourManifold
