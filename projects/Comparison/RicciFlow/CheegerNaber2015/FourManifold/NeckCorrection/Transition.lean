/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Supported
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Deck
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Descent

/-! Realize each normalized genuine shell transition on a buffered overlap by a quotient gauge. -/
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
theorem exists_supported_shell_transition {a b c d : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) : ∃ C ≥ (1 : ℝ),
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] (Q D : RoundSphereQuotient.{0,0} E 3)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞)
      (l r η ε : ℝ) (K : Set E) (A : E ≃ₗᵢ[ℝ] E) (F : E → E),
      IsAlignedShellTransition Q D e e' l r K η ε A F → 0 ≤ η → η < a → C*η < 1 →
      l < a → d < r → (∀ x : E, ‖x‖ ∈ Icc a d → x ∈ K) → 4*η*Nat.card D.Γ ≤ a →
      ∃ (G : E ≃ₘ⟮𝓡 4,𝓡 4⟯ E) (j : (positiveRadius × Q.Q) ≃ₘ⟮J,J⟯ (positiveRadius × Q.Q)),
        (∀ x : E, ‖x‖ ∈ Icc b c → G x = A.symm (F x)) ∧
        (∀ x : E, ‖x‖ ∉ Icc a d → G x = x) ∧
        (∀ x : E, x ≠ 0 → j (roundShellCover Q x) = roundShellCover Q (G x)) ∧
        (∀ x, ‖G x - x‖ ≤ η) ∧ ∀ x, ‖fderiv ℝ G x - Id‖ ≤ C*η := by
  obtain ⟨C,hC,hcorr⟩ := exists_equivariant_neck_correction ha.le hab hbc hcd
  refine ⟨C,hC,?_⟩
  intro M _ _ Q D e e' l r η ε K A F H hη hηa hsmall hl hr hK hsep
  let T (x : E) := A.symm (F x)
  let B := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B' := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hlin (x : E) (hx : ‖x‖ ∈ Icc a d) : ContDiffAt ℝ ∞ T x ∧
      ‖T x - x‖ ≤ η ∧ ‖fderiv ℝ T x - Id‖ ≤ η := by
    have hu : x ∈ openCartesianAnnulus l r := ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
    have hf := H.smooth.contDiffAt ((openCartesianAnnulus l r).isOpen.mem_nhds hu)
    obtain ⟨h₁,h₂⟩ := H.close x (hK x hx)
    refine ⟨B.contDiff.contDiffAt.comp x hf,?_,?_⟩
    · rw [← dist_eq_norm]
      change dist (A.symm (F x)) x ≤ η
      rw [← A.dist_map,A.apply_symm_apply,dist_eq_norm]
      exact h₁.le
    · have hcomp : fderiv ℝ T x = B.comp (fderiv ℝ F x) :=
          (B.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hid : B.comp B' = Id := ContinuousLinearMap.ext fun y => A.symm_apply_apply y
      rw [hcomp,← hid,← ContinuousLinearMap.comp_sub]
      exact (A.symm.toLinearIsometry.norm_toContinuousLinearMap_comp).le.trans h₂.le
  have hact (γ : Q.ρ.range) (x : E) (hx : ‖x‖ ∈ Icc a d) : T (γ.val x) = γ.val (T x) := by
    obtain ⟨g,hg⟩ := γ.property
    obtain ⟨δ,hδ⟩ := H.deck g
    apply A.injective
    change A (A.symm (F (γ.val x))) = A (γ.val (A.symm (F x)))
    rw [A.apply_symm_apply,← hg,hδ,A.apply_symm_apply]
    exact H.deck_on_closed_annulus hηa hη hl hr hK hsep g δ hδ x hx
  obtain ⟨G,hm,hout,hG,hv,hD⟩ := hcorr Q.ρ.range T η hη hsmall hlin hact
  have h₀ : G 0 = 0 := hout 0 (by simp [ha.not_ge])
  obtain ⟨j,hj⟩ := exists_punctured_quotient_diffeomorph Q G h₀ hG
  exact ⟨G,j,hm,hout,hj,hv,hD⟩

end DifferentialGeometry.FourManifold
