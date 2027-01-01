import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Lifts
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.Representation

/-! Isometries of spherical space forms come from actual orthogonal deck intertwiners. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem round_localPullMetric_lift (D Q : RoundSphereQuotient V 3)
    (f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)
    (hf : Diffeomorph.pullbackMetricCross Q.gQuot f = D.gQuot)
    (hL : ∀ z, Q.proj (L z) = f (D.proj z)) :
    localPullMetric (roundMetric (n := 3) (E := V)) L L.isLocalDiffeomorph = roundMetric := by
  have hcomp : Q.proj ∘ L = f ∘ D.proj := funext hL
  have hh (x : S) :
      (mfderiv (𝓡 3) (𝓡 3) Q.proj (L x)).comp (mfderiv (𝓡 3) (𝓡 3) L x) =
      (mfderiv (𝓡 3) (𝓡 3) f (D.proj x)).comp (mfderiv (𝓡 3) (𝓡 3) D.proj x) := by
    rw [← mfderiv_comp x (Q.proj_smooth.mdifferentiableAt (by simp))
      (L.contMDiff.mdifferentiableAt (by simp)),hcomp,mfderiv_comp x
      (f.contMDiff.mdifferentiableAt (by simp)) (D.proj_smooth.mdifferentiableAt (by simp))]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hv (a : TangentSpace (𝓡 3) x) := DFunLike.congr_fun (hh x) a
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [localPullMetric_inner,← Q.gQuot_inner_proj,hv v,hv w,hL]
  change Q.gQuot.inner (f (D.proj x)) (mfderiv (𝓡 3) (𝓡 3) f _ (mfderiv (𝓡 3) (𝓡 3) D.proj x v))
    (mfderiv (𝓡 3) (𝓡 3) f _ (mfderiv (𝓡 3) (𝓡 3) D.proj x w)) = _
  rw [← Diffeomorph.pullbackMetricCross_inner,hf,D.gQuot_inner_proj]

theorem exists_orthogonal_lift_of_round_isometry (D Q : RoundSphereQuotient V 3)
    (f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (hf : Diffeomorph.pullbackMetricCross Q.gQuot f = D.gQuot) :
    ∃ U : V ≃ₗᵢ[ℝ] V, (∀ x : S, f (D.proj x) = Q.proj (sphereDiffeo (n := 3) U x)) ∧
      ∃ σ : D.Γ → Q.Γ, ∀ γ x, U (D.ρ γ x) = Q.ρ (σ γ) (U x) := by
  classical
  let a : S := Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ (r := (1:ℝ)) zero_le_one)
  obtain ⟨b,hb⟩ := Q.proj_surjective (f (D.proj a))
  obtain ⟨L,_,hL⟩ := exists_round_diffeomorph_lift D Q f a b hb
  obtain ⟨U,hU⟩ := exists_linearIsometryEquiv_of_localPullMetric_roundMetric_eq (by decide : 0 < 3)
    L.isLocalDiffeomorph (round_localPullMetric_lift D Q f L hf hL)
  have hproj (z : S) : Q.proj (sphereDiffeo (n := 3) U z) = f (D.proj z) :=
    (congrArg Q.proj (congrFun hU z)).trans (hL z)
  refine ⟨U,fun z => (hproj z).symm,?_⟩
  choose σ hσ using round_lift_deck_action D Q (sphereDiffeo (n := 3) U).continuous hproj
  refine ⟨σ,fun γ x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let z : S := ⟨‖x‖⁻¹ • x,by rw [mem_sphere_zero_iff_norm,norm_smul]; simp [hx]⟩
  have he := congrArg Subtype.val (hσ γ z)
  change U (D.ρ γ (‖x‖⁻¹ • x)) = Q.ρ (σ γ) (U (‖x‖⁻¹ • x)) at he
  simp only [map_smul] at he
  exact (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr hx))) he

end DifferentialGeometry.FourManifold
