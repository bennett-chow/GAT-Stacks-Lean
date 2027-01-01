/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjNorm

/-! # Local weight of restricted homogeneous sections -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Restrict the homogeneous coordinates to an arbitrary
smaller open before evaluating. Retain a continuous multiplier
even when all homogeneous numerators vanish. -/
def nativeDiscInverseWeightContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β L ι : Type*}
    [Fintype β] [Fintype L] [Fintype ι] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {N : ℕ} (g : L → ι → A) (hg : ∀ r j, g r j ∈ 𝒜 N)
    {Y : Type*} [TopologicalSpace Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (q : Y → ℝ) (C : ℝ), 0 < C →
    ∀ (b : β) (U : M.Opens) (h : U ≤ i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b))
      (E : Y → Γ(M, U) →+* ℂ) (y : Y), (∀ a, ContinuousAt (fun x => E x a) y) →
      (∀ x (hx : m x ∈ U) a, E x a = ε x (M.presheaf.germ U (m x) hx a)) →
      (∀ x (hx : i (m x) ∈ Proj.basicOpen 𝒜 (v b)),
        let F := fun r j => nativeDiscProjValue 𝒜 i (m x) (ε x) (hv b) hx (hg r j)
        let z := fun k => nativeDiscProjValue 𝒜 i (m x) (ε x) (hv b) hx (hv k)
        0 < ∑ k, ‖z k‖ ^ 2 ∧ q x = (∑ r, ∑ j, ‖F r j‖ ^ 2) / (C * (∑ k, ‖z k‖ ^ 2) ^ N)) →
      let t := fun a : L × ι => i.appLE (Proj.basicOpen 𝒜 (v b)) U h
        (Proj.awayToSection 𝒜 (v b) (Away.isLocalizationElem (hv b) (hg a.1 a.2)))
      ∃ W : Y → ℝ, ContinuousAt W y ∧ ∀ x, m x ∈ U →
        (∑ a, ‖E x (t a)‖ ^ 2) = W x * q x

/-- The missing factor is the normalized base lift to the
common degree. The formula uses only restriction of germs. -/
theorem native_disc_inverse_weight : nativeDiscInverseWeightContract 𝒜 := by
  intro M i β L ι _ _ _ v hv N g hg Y _ m ε q C hC b U h E y he hr hq t
  let a := fun k => i.appLE (Proj.basicOpen 𝒜 (v b)) U h
    (Proj.awayToSection 𝒜 (v b) (Away.isLocalizationElem (hv b) (hv k)))
  let T := fun x => ∑ k, ‖E x (a k)‖ ^ 2
  have ht : ContinuousAt T y :=
    tendsto_finsetSum _ fun k _ => ((he (a k)).norm.pow 2).tendsto
  refine ⟨fun x => C * T x ^ N, continuousAt_const.mul (ht.pow N), ?_⟩
  intro x hx
  have hh {D : ℕ} {f : A} (hf : f ∈ 𝒜 D) :
      E x (i.appLE (Proj.basicOpen 𝒜 (v b)) U h
        (Proj.awayToSection 𝒜 (v b) (Away.isLocalizationElem (hv b) hf))) =
      nativeDiscProjValue 𝒜 i (m x) (ε x) (hv b) (h hx) hf := by
    rw [hr x hx]
    simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, M.presheaf.germ_res_apply,
      nativeDiscProjValue]
  obtain ⟨hp, hq'⟩ := hq x (h hx)
  simp only [Fintype.sum_prod_type, t, T, a, hh]
  rw [hq', mul_div_cancel₀ _ (mul_pos hC (pow_pos hp N)).ne']

end DifferentialGeometry.PDE.RicciFlow
end
