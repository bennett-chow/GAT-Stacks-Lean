import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Stability

/-! An explicit comparison of a nonlinear lift with an orthogonal lift. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.Manifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Honest evaluation and derivative estimates on an original lifted attaching map imply the
relative first-jet bound. All comparisons are on the compact unit sphere. -/
theorem attaching_firstJet_of_lift_comparison {D Q : RoundSphereQuotient V 3}
    (f g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S) (U : V ≃ₗᵢ[ℝ] V)
    (hf : ∀ z, f (D.proj z) = Q.proj (L z))
    (hg : ∀ z, g (D.proj z) = Q.proj (sphereDiffeo (n := 3) U z)) (c : ℝ)
    (h₀ : ∀ z : S, ‖(L z : V) - U z‖ ≤ c)
    (h₁ : ∀ z : S, ‖fderiv ℝ (sphereRadialExtension L) (z : V) -
      U.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ c) :
    RoundAttachingFirstJetBound f g c := by
  let R := L.trans (sphereDiffeo (n := 3) U.symm)
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  let B := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let F := sphereRadialExtension L
  have he (x : V) : sphereRadialExtension R x - x = B (F x - A x) := by
    by_cases hx : x = 0
    · simp [hx,F,sphereRadialExtension]
    rw [map_sub,show B (A x) = x from U.symm_apply_apply x]
    congr 1
    simp only [F,sphereRadialExtension_of_ne_zero _ hx,map_smul]
    rfl
  refine ⟨R,?_,fun z => ⟨?_,?_⟩⟩
  · intro z
    rw [hf,hg]
    exact congrArg Q.proj (Subtype.ext (U.apply_symm_apply _).symm)
  · change ‖U.symm (L z) - z‖ ≤ c
    rw [← U.norm_map, map_sub, U.apply_symm_apply]
    exact h₀ z
  · change ‖fderiv ℝ (fun x => sphereRadialExtension R x - x) (z : V)‖ ≤ c
    rw [funext he]
    have hF := (contDiffOn_sphereRadialExtension L L.contMDiff).contDiffAt
      (isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere z))
    have hd : HasFDerivAt (fun x => B (F x - A x))
        (B.comp (fderiv ℝ F (z : V) - A)) (z : V) :=
      B.hasFDerivAt.comp (z : V) ((hF.differentiableAt (by simp)).hasFDerivAt.sub A.hasFDerivAt)
    rw [hd.fderiv]
    calc
      _ ≤ ‖B‖ * ‖fderiv ℝ F (z : V) - A‖ := B.opNorm_comp_le _
      _ ≤ 1 * ‖fderiv ℝ F (z : V) - A‖ :=
        mul_le_mul_of_nonneg_right U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _)
      _ ≤ c := by simpa using h₁ z

/-- The actual isometries themselves lie in every nonnegative first-jet neighborhood. -/
theorem roundAttachingFirstJetBound_refl {D Q : RoundSphereQuotient V 3}
    (g : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (c : ℝ) (hc : 0 ≤ c) : RoundAttachingFirstJetBound g g c := by
  refine ⟨Diffeomorph.refl (𝓡 3) S ∞,fun _ => rfl,fun z => ⟨?_,?_⟩⟩
  · simpa using hc
  · change ‖fderiv ℝ (fun y : V => sphereRadialExtension id y - y) (z : V)‖ ≤ c
    simp [sphereRadialExtension_id,hc]

end DifferentialGeometry.FourManifold
