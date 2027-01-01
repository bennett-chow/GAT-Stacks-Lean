import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeGluing.Radial
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Dilation

/-! A smooth diffeomorphism between matching necks, equal to their marks throughout both collars. -/
noncomputable section
open Set Metric Manifold Function TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

private def restrictPositiveRadius (F : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hm : StrictMono F)
    (h₀ : F 0 = 0) : positiveRadius ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ positiveRadius where
  toFun x := ⟨F x.val,by change 0 < F x.val; rw [← h₀]; exact hm x.property⟩
  invFun y := ⟨F.symm y.val,hm.lt_iff_lt.mp (by rw [h₀,F.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (F.symm_apply_apply _)
  right_inv y := Subtype.ext (F.apply_symm_apply _)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff positiveRadius _).mp
    (F.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff positiveRadius _).mp
    (F.symm.contMDiff.comp contMDiff_subtype_val)

/-- Reparameterizing the intervening product cylinder preserves every original angular
parameter and the normalized radial coordinate throughout each marked attachment collar. -/
theorem exists_matching_quotient_cylinder (Q : RoundSphereQuotient.{0, 0} V 3)
    {a b c d : ℝ} (ha : 0 < a) (hab : 2 * a < b) (hc : 0 < c) (hcd : 2 * c < d) :
    ∃ E : (positiveRadius × Q.Q) ≃ₘ⟮J, J⟯ (positiveRadius × Q.Q),
      (∀ z, (E z).2 = z.2) ∧
      (∀ z w, (E z).1.val < (E w).1.val ↔ z.1.val < w.1.val) ∧
      (∀ t : positiveRadius, t.val ≤ 2 → ∀ q,
        E (roundShellDilation Q a ha (t,q)) = roundShellDilation Q c hc (t,q)) ∧
      ∀ t : positiveRadius, 1 ≤ t.val → ∀ q,
        (E (roundShellDilation Q b (by linarith) (t,q))) =
          roundShellDilation Q d (by linarith) (t,q) := by
  obtain ⟨F,hm,h₁,h₂⟩ := exists_matching_neck_dilations ha hab hc hcd
  have h₀ : F 0 = 0 := by simpa using h₁ 0 (by norm_num)
  let E := (restrictPositiveRadius F hm h₀).prodCongr (Diffeomorph.refl (𝓡 3) Q.Q ∞)
  refine ⟨E,fun _ => rfl,fun _ _ => hm.lt_iff_lt,?_,?_⟩
  · intro t ht q
    exact Prod.ext (Subtype.ext (h₁ t.val ht)) rfl
  · intro t ht q
    exact Prod.ext (Subtype.ext (h₂ t.val ht)) rfl

end DifferentialGeometry.FourManifold
