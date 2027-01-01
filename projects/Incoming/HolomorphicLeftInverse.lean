/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Adapted from Peng Lu's Codex-assisted rank_inverse in
NativeDiscMarkingPointrank, with arbitrary target and complex smooth inverse.
-/
import RatioRank
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local left inverse of a complex immersion -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace MMPCheck.Projective

/-- Project onto the tangent image by a linear left inverse of the derivative.
The resulting map has identity derivative, so its local inverse has the same
complex differentiability as the original map. -/
theorem holomorphic_left_inverse {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (R : F → G) (x : F) (hs : ContDiffAt ℂ ∞ R x)
    (hr : Function.Injective (fderiv ℂ R x)) :
    ∃ H : G → F, ContDiffAt ℂ ∞ H (R x) ∧ H ∘ R =ᶠ[𝓝 x] id := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨L, hL⟩ := (fderiv ℂ R x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hr)
  let A := L.toContinuousLinearMap
  let H := A ∘ R
  have hH : ContDiffAt ℂ ∞ H x := A.contDiff.contDiffAt.comp x hs
  have hD : HasFDerivAt H ((ContinuousLinearEquiv.refl ℂ F) : F →L[ℂ] F) x := by
    have h := A.hasFDerivAt.comp x (hs.differentiableAt (by simp)).hasFDerivAt
    have hid : A.comp (fderiv ℂ R x) = (ContinuousLinearEquiv.refl ℂ F : F →L[ℂ] F) :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
    rw [hid] at h
    exact h
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hH.toOpenPartialHomeomorph H hD hn
  have he : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hD hn
  have hi : ContDiffAt ℂ ∞ e.symm (H x) := hH.to_localInverse hD hn
  refine ⟨e.symm ∘ A, hi.comp (R x) A.contDiff.contDiffAt, ?_⟩
  exact (e.open_source.eventually_mem he).mono fun _ hy => e.left_inv hy

end MMPCheck.Projective
end
