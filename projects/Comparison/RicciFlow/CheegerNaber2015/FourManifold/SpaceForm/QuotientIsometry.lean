/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.GroupOrder
import DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-! # The descended conjugacy preserves the original round quotient metrics -/

noncomputable section
open Set Function Manifold Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]
local notation "S" => sphere (0:E) 1

/-- The diffeomorphism coming from orthogonal conjugation is an isometry for the two
actual quotient metrics. The covering diagram commutes exactly. -/
theorem exists_round_isometry_of_conjugate (D F : RoundSphereQuotient E n)
    (U : E ≃ₗᵢ[ℝ] E) (hc : D.ρ.range.map (MulAut.conj U).toMonoidHom = F.ρ.range) :
    ∃ f : D.Q ≃ₘ⟮𝓡 n, 𝓡 n⟯ F.Q, Diffeomorph.pullbackMetricCross F.gQuot f = D.gQuot ∧
      ∀ z : S, f (D.proj z) = F.proj (sphereDiffeo (n := n) U z) := by
  obtain ⟨f,hf⟩ := exists_quotient_diffeomorph_of_conjugate D F U hc
  refine ⟨f,?_,hf⟩
  have hf' : f ∘ D.proj = F.proj ∘ sphereDiffeo (n := n) U := funext hf
  have hDiff (z : S) : (mfderiv (𝓡 n) (𝓡 n) f (D.proj z)).comp
      (mfderiv (𝓡 n) (𝓡 n) D.proj z) =
      (mfderiv (𝓡 n) (𝓡 n) F.proj (sphereDiffeo (n := n) U z)).comp
        (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) U) z) := by
    rw [← mfderiv_comp z (f.contMDiff.mdifferentiableAt (by simp))
      (D.proj_smooth.mdifferentiableAt (by simp)),hf',
      mfderiv_comp z (F.proj_smooth.mdifferentiableAt (by simp))
        ((sphereDiffeo (n := n) U).contMDiff.mdifferentiableAt (by simp))]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  obtain ⟨z,rfl⟩ := D.proj_surjective x
  have hsurj := ((round_quotient_local_diffeomorph D z).isInvertible_mfderiv (by simp)).surjective
  obtain ⟨v',rfl⟩ := hsurj v
  obtain ⟨w',rfl⟩ := hsurj w
  rw [Diffeomorph.pullbackMetricCross_inner,D.gQuot_inner_proj]
  have hd (t : TangentSpace (𝓡 n) z) := DFunLike.congr_fun (hDiff z) t
  simp only [ContinuousLinearMap.comp_apply] at hd
  rw [hd,hd,hf]
  exact (F.gQuot_inner_proj (sphereDiffeo (n := n) U z) _ _).trans
    (roundInner_sphereDiffeo U z v' w')

end DifferentialGeometry.FourManifold
