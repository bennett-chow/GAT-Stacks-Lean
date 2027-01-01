/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLogJets

/-! # Uniform admissible increments and quadratic logarithmic error -/

noncomputable section
open scoped Matrix.Norms.Elementwise Topology ContDiff
open Filter Set Matrix DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

open private jet_constant from OriginalMatrixStepSources
open private jet_zero jet_prod jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Apply the compact matrix range with the reference equal to the
current matrix. Its projection retains the two determinant signs. -/
theorem spatial_log_step : SpatialLogStep := by
  intro E _ _ m k L a ha Mat
  obtain ⟨c,d,K,hc,hd,hd',hk,hp,hm⟩ := native_matrix_step m L a ha
  let N := max L 1
  have hn : 0 ≤ N := zero_le_one.trans (le_max_right _ _)
  obtain ⟨b,_,h⟩ := spatial_log_jets E m k (Prod.snd '' K) N (hk.image continuous_snd)
    (by rintro _ ⟨x,hx,rfl⟩; exact (hp x hx).2) hn
  refine ⟨max c b,d,le_max_of_le_left hc,hd,?_⟩
  intro U hu A B hA hB hdet
  have hi (x : E) (hx : x ∈ U) := hm (A x) (A x) (B x)
    ((jet_zero hA).2.1 x hx) ((jet_zero hA).2.1 x hx) ((jet_zero hB).2.1 x hx)
    (hdet x hx).1 (hdet x hx).1 (hdet x hx).2
  constructor
  · intro x hx v
    have hv : 0 ≤ v ⬝ᵥ (A x *ᵥ v) := by
      simpa only [star_trivial] using (hdet x hx).2.posSemidef.dotProduct_mulVec_nonneg v
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) hv).trans ((hi x hx).1 v)
  · intro s hs
    have hj : ‖s‖ ≤ N := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (hs.2.trans hd').trans (le_max_right _ _)
    have hl : L ≤ N := le_max_left _ _
    refine jet_mono (h U hu A B s (fun ⦃x⦄ hx => ⟨_,(hi x hx).2 s hs,rfl⟩) ?_)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    exact jet_prod hu (jet_prod hu (jet_mono hA hl) (jet_mono hB hl))
      (jet_constant hu hn k s hj)


end MMPCheck.Projective
end
