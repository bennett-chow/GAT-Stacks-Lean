/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import AmbientAtlasNorm
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineLevi

/-! # Changing the ambient embedding of a strictly plurisubharmonic germ -/

noncomputable section
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff

namespace MMPCheck.Projective

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]

/-- The old potential plus the squared Euclidean error of the return map
is strictly plurisubharmonic in every new ambient direction. -/
theorem ambient_correction_strict (A : E ≃L[ℂ] H) {f : E → F} {g : F → E}
    {P : F → ℝ} {x : E} (hf : ContDiffAt ℂ ω f x) (hg : ContDiffAt ℂ ω g (f x))
    (hp : ContDiffAt ℝ ∞ P (f x)) (hpos : ∀ v, v ≠ 0 → 0 < nativeDiscLevi P (f x) v) :
    let R := A ∘ ((id : E → E) - (g ∘ f))
    let Q := fun z => P (f z) + ‖R z‖ ^ 2
    ContDiffAt ℝ ∞ Q x ∧ ∀ v, v ≠ 0 → 0 < nativeDiscLevi Q x v := by
  intro R Q
  let N := fun z : H => ‖z‖ ^ 2
  have hR : ContDiffAt ℂ ω R x :=
    A.contDiff.contDiffAt.comp x (contDiffAt_id.sub (hg.comp x hf))
  have hN : ContDiff ℝ ∞ N := contDiff_norm_sq ℂ
  have h₁ : ContDiffAt ℝ ∞ (P ∘ f) x :=
    hp.comp x ((hf.of_le le_top).restrict_scalars ℝ)
  have h₂ : ContDiffAt ℝ ∞ (N ∘ R) x :=
    hN.contDiffAt.comp x ((hR.of_le le_top).restrict_scalars ℝ)
  refine ⟨h₁.add h₂, ?_⟩
  intro v hv
  have he := (native_disc_affine_levi (P ∘ f) (N ∘ R) x 1 0
    (h₁.of_le (by simp)) (h₂.of_le (by simp))).2 v
  simp only [one_mul, add_zero] at he
  have h₃ := (native_disc_pullback f P x (hf.of_le le_top) (hp.of_le (by simp))).2 v
  have h₄ := (native_disc_pullback R N x (hR.of_le le_top)
    (hN.contDiffAt.of_le (by simp))).2 v
  have hn (z w : H) : nativeDiscLevi N z w = 2 * ‖w‖ ^ 2 := squared_norm_levi z w
  change 0 < nativeDiscLevi (fun z => (P ∘ f) z + (N ∘ R) z) x v
  rw [he, h₃, h₄, hn]
  by_cases h : fderiv ℂ f x v = 0
  · have hr : fderiv ℂ R x v = A v :=
      return_error_derivative A (hf.differentiableAt (by simp))
        (hg.differentiableAt (by simp)) h
    have ha : A v ≠ 0 := fun hz => hv (A.injective (hz.trans (map_zero A).symm))
    have hz : nativeDiscLevi P (f x) 0 = 0 := by simp [nativeDiscLevi]
    rw [h, hz, zero_add, hr]
    exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr ha) _)
  exact add_pos_of_pos_of_nonneg (hpos _ h) (mul_nonneg (by norm_num) (sq_nonneg _))

end MMPCheck.Projective
end
