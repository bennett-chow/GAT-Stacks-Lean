/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.SecondOrder
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.NormalizedJet
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Deck
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Descent

/-! Second-order control for the actual neck correction, needed for Cartesian metric derivatives. -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "Id" => ContinuousLinearMap.id ℝ E
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- The correction equals the actual overlap transition in the aligned gauge on the middle band,
is the identity off the outer band, and descends smoothly to the original quotient cylinder.
The derivative loss is independent of the pair of charts. -/
theorem exists_second_order_shell_transition {a b c d : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) : ∃ C ≥ (1 : ℝ),
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] (Q D : RoundSphereQuotient.{0,0} E 3)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞)
      (l r η ε : ℝ) (K : Set E) (A : E ≃ₗᵢ[ℝ] E) (F : E → E),
      IsAlignedShellTransition Q D e e' l r K η ε A F → 0 ≤ η → 0 ≤ ε → η < a → C*η < 1 →
      l < a → d < r → (∀ x : E, ‖x‖ ∈ Icc a d → x ∈ K) → 4*η*Nat.card D.Γ ≤ a →
      ∃ (G : E ≃ₘ⟮𝓡 4,𝓡 4⟯ E) (j : (positiveRadius × Q.Q) ≃ₘ⟮J,J⟯ (positiveRadius × Q.Q)),
        (∀ x : E, ‖x‖ ∈ Icc b c → G x = A.symm (F x)) ∧
        (∀ x : E, ‖x‖ ∉ Icc a d → G x = x) ∧
        (∀ x : E, x ≠ 0 → j (roundShellCover Q x) = roundShellCover Q (G x)) ∧
        (∀ x, ‖G x - x‖ ≤ η) ∧ (∀ x, ‖fderiv ℝ G x - Id‖ ≤ C*η) ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C*η + 54*ε := by
  obtain ⟨C,hC,hcorr⟩ := exists_second_order_neck_correction ha.le hab hbc hcd
  refine ⟨C,hC,?_⟩
  intro M _ _ Q D e e' l r η ε K A F H hη hε hηa hsmall hl hr hK hsep
  let T (x : E) := A.symm (F x)
  let f (x : E) := T x - x
  let U := openCartesianAnnulus l r
  have hU (x : E) (hx : ‖x‖ ∈ Icc a d) : x ∈ U := ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
  have hf : ContDiffOn ℝ ∞ f U := (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    |>.comp_contDiffOn H.smooth).sub contDiffOn_id
  have hlin (x : E) (hx : ‖x‖ ∈ Icc a d) :
      ‖f x‖ ≤ η ∧ ‖fderiv ℝ f x‖ ≤ η ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 54*ε := by
    obtain ⟨hv,hd,h₂⟩ := normalized_displacement_jets A U.isOpen H.smooth (hU x hx)
    obtain ⟨h₁,h₂'⟩ := H.close x (hK x hx)
    exact ⟨hv.le.trans h₁.le,hd.le.trans h₂'.le,h₂.le.trans (H.hessian _ (hU x hx))⟩
  have hact (γ : Q.ρ.range) (x : E) (hx : ‖x‖ ∈ Icc a d) : T (γ.val x) = γ.val (T x) := by
    obtain ⟨g,hg⟩ := γ.property
    obtain ⟨δ,hδ⟩ := H.deck g
    apply A.injective
    change A (A.symm (F (γ.val x))) = A (γ.val (A.symm (F x)))
    rw [A.apply_symm_apply,← hg,hδ,A.apply_symm_apply]
    exact H.deck_on_closed_annulus hηa hη hl hr hK hsep g δ hδ x hx
  have heq (γ : Q.ρ.range) (x : E) (hx : ‖x‖ ∈ Icc a d) : f (γ.val x) = γ.val (f x) := by
    change T (γ.val x) - γ.val x = γ.val (T x-x)
    rw [hact γ x hx,map_sub]
  obtain ⟨G,hm,hout,hG,hv,hD,hD₂⟩ := hcorr Q.ρ.range f U η (54*ε) U.isOpen hU hf hη
    (by positivity) hsmall hlin heq
  have h₀ : G 0 = 0 := hout 0 (by simp [ha.not_ge])
  obtain ⟨j,hj⟩ := exists_punctured_quotient_diffeomorph Q G h₀ hG
  refine ⟨G,j,?_,hout,hj,hv,hD,hD₂⟩
  intro x hx
  rw [hm x hx]
  change x + (A.symm (F x) - x) = _
  abel

end DifferentialGeometry.FourManifold
