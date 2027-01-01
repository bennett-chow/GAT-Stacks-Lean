import RicciFlow.CheegerNaber2015.FourManifold.IsometryComponents.Cayley
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.QuotientIsometry
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent

/-! A finite catalogue up to smooth paths entirely within the genuine quotient isometries. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- A smooth path of genuine metric-preserving quotient diffeomorphisms. -/
def HasRoundIsometryPath {D Q : RoundSphereQuotient V 3} (f g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) : Prop :=
  ∃ H : ℝ → D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q, H 0 = f ∧ H 1 = g ∧
    (∀ t, Diffeomorph.pullbackMetricCross Q.gQuot (H t) = D.gQuot) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × D.Q => H q.1 q.2)

private theorem smooth_operator_quotient_path (D : RoundSphereQuotient V 3)
    (C : ℝ → V ≃ₗᵢ[ℝ] V) (F : ℝ → D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q)
    (hc : ContDiff ℝ ∞ (fun t => (C t).toContinuousLinearEquiv.toContinuousLinearMap))
    (hf : ∀ t z, F t (D.proj z) = D.proj (sphereDiffeo (n := 3) (C t) z)) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × D.Q => F q.1 q.2) := by
  have hl : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun q : S × ℝ => sphereDiffeo (n := 3) (C q.2) q.1) := by
    apply ContMDiff.codRestrict_sphere
    exact (hc.contMDiff.comp contMDiff_snd).clm_apply (contMDiff_coe_sphere.comp contMDiff_fst)
  have h : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞ (fun q : D.Q × ℝ => F q.2 q.1) := by
    refine contMDiff_of_comp_surjective_localDiffeomorph _
      (isLocalDiffeomorph_prod_real _ (round_quotient_local_diffeomorph D)) ?_ _ ?_
    · rintro ⟨x,t⟩
      obtain ⟨z,rfl⟩ := D.proj_surjective x
      exact ⟨(z,t),rfl⟩
    · change ContMDiff _ _ ∞ (fun q : S × ℝ => F q.2 (D.proj q.1))
      simp_rw [hf]
      exact D.proj_smooth.comp hl
  exact h.comp (contMDiff_snd.prodMk contMDiff_fst)

theorem RoundIsometryLift.path_of_close {D Q : RoundSphereQuotient V 3} {σ : D.Γ → Q.Γ}
    (P B : RoundIsometryLift D Q σ) (hd :
      ‖P.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap -
      B.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap‖ < 1) :
    HasRoundIsometryPath B.map P.map := by
  let U := P.orthogonal.trans B.orthogonal.symm
  let A := P.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap -
    B.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ‖U.toContinuousLinearEquiv.toContinuousLinearMap - 1‖ < 1 := by
    refine lt_of_le_of_lt ((U.toContinuousLinearEquiv.toContinuousLinearMap - 1).opNorm_le_bound
      (norm_nonneg A) (fun x => ?_)) hd
    change ‖B.orthogonal.symm (P.orthogonal x) - x‖ ≤ _
    rw [← B.orthogonal.norm_map,map_sub,B.orthogonal.apply_symm_apply]
    exact A.le_opNorm _
  obtain ⟨C,hC₀,hC₁,hCs,hCB⟩ := exists_orthogonal_centralizer_path U hU
  have hUγ (γ : D.Γ) (x : V) : U (D.ρ γ x) = D.ρ γ (U x) := by
    apply B.orthogonal.injective
    change B.orthogonal (B.orthogonal.symm (P.orthogonal (D.ρ γ x))) =
      B.orthogonal (D.ρ γ (B.orthogonal.symm (P.orthogonal x)))
    rw [B.orthogonal.apply_symm_apply,P.deck,B.deck,B.orthogonal.apply_symm_apply]
  have hCg (t : ℝ) : D.ρ.range.map (MulAut.conj (C t)).toMonoidHom = D.ρ.range := by
    have he (γ : D.Γ) : MulAut.conj (C t) (D.ρ γ) = D.ρ γ := by
      apply LinearIsometryEquiv.ext
      intro x
      change C t (D.ρ γ ((C t).symm x)) = D.ρ γ x
      rw [hCB _ (hUγ γ),(C t).apply_symm_apply]
    ext a
    constructor
    · rintro ⟨_,⟨γ,rfl⟩,rfl⟩
      exact ⟨γ,(he γ).symm⟩
    · rintro ⟨γ,rfl⟩
      exact ⟨_,⟨γ,rfl⟩,he γ⟩
  choose F hF hproj using fun t => exists_round_isometry_of_conjugate D D (C t) (hCg t)
  refine ⟨fun t => (F t).trans B.map,?_,?_,?_,
    B.map.contMDiff.comp (smooth_operator_quotient_path D C F hCs hproj)⟩
  · ext x
    obtain ⟨z,rfl⟩ := D.proj_surjective x
    change B.map (F 0 (D.proj z)) = B.map (D.proj z)
    rw [hproj,show sphereDiffeo (n := 3) (C 0) z = z from Subtype.ext (hC₀ _)]
  · ext x
    obtain ⟨z,rfl⟩ := D.proj_surjective x
    change B.map (F 1 (D.proj z)) = P.map (D.proj z)
    rw [hproj,B.projection,P.projection]
    apply congrArg Q.proj
    apply Subtype.ext
    change B.orthogonal (C 1 z) = P.orthogonal z
    rw [hC₁]
    exact B.orthogonal.apply_symm_apply _
  · intro t
    change Diffeomorph.pullbackMetricCross Q.gQuot ((F t).trans B.map) = D.gQuot
    rw [← Diffeomorph.pullbackMetricCross_trans,B.metric,hF]

/-- In particular the isometry group of a spherical three-manifold has finitely many
path components. The stronger result also covers isometries between distinct quotient objects. -/
theorem exists_finite_round_isometry_path_classes (D Q : RoundSphereQuotient V 3) :
    ∃ F : Finset (D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q),
      (∀ b ∈ F, Diffeomorph.pullbackMetricCross Q.gQuot b = D.gQuot) ∧
      ∀ f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q, Diffeomorph.pullbackMetricCross Q.gQuot f = D.gQuot →
        ∃ b ∈ F, HasRoundIsometryPath b f := by
  obtain ⟨F,hF,hcover⟩ := exists_finite_round_isometry_net D Q 1 zero_lt_one
  refine ⟨F,hF,fun f hf => ?_⟩
  obtain ⟨σ,P,B,rfl,hB,hd⟩ := hcover f hf
  exact ⟨B.map,hB,P.path_of_close B hd⟩

end DifferentialGeometry.FourManifold
