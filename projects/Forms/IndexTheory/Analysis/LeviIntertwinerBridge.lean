import IndexTheory.Analysis.LeviMcKeanSinger

/-!
# Intertwiners from bounded intertwining operators

If bounded operators `A : H₁ → H₂`, `A' : H₂ → H₁` intertwine `T₁` and `T₂` (`T₂ A = A T₁`,
`T₁ A' = A' T₂`), they map eigenspaces to eigenspaces. If they are injective on the eigenspaces for
eigenvalues `μ ∉ {0, 1}` (for heat operators: `A = D P⁺_{τ/2}`, injective by the energy identity
`‖A φ‖² = e(μ) ‖φ‖²`, `e(μ) > 0`), they give `Intertwiners T₁ T₂`.
-/

noncomputable section

open Module.End
open scoped InnerProductSpace

namespace IndexTheory

namespace LeviMcKeanSinger

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {T₁ : H₁ →L[ℝ] H₁} {T₂ : H₂ →L[ℝ] H₂}

/-- An intertwining operator restricted to an eigenspace. -/
def eigenRestrict (A : H₁ →L[ℝ] H₂) (hA : T₂.comp A = A.comp T₁) (μ : ℝ) :
    eigenspace T₁.toLinearMap μ →ₗ[ℝ] eigenspace T₂.toLinearMap μ where
  toFun φ := ⟨A φ, by
    rw [mem_eigenspace_iff]
    have h := congrArg (fun F : H₁ →L[ℝ] H₂ => F φ) hA
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [ContinuousLinearMap.coe_coe, h, ← ContinuousLinearMap.coe_coe T₁,
      mem_eigenspace_iff.mp φ.2, map_smul]⟩
  map_add' φ ψ := Subtype.ext (map_add A (φ : H₁) (ψ : H₁))
  map_smul' c φ := Subtype.ext (map_smul A c (φ : H₁))

theorem eigenRestrict_apply (A : H₁ →L[ℝ] H₂) (hA : T₂.comp A = A.comp T₁) (μ : ℝ)
    (φ : eigenspace T₁.toLinearMap μ) : (eigenRestrict A hA μ φ : H₂) = A φ := rfl

/-- **Intertwiners from bounded intertwining operators injective on the eigenspaces.** -/
theorem intertwiners_of_bounded (A : H₁ →L[ℝ] H₂) (A' : H₂ →L[ℝ] H₁)
    (hA : T₂.comp A = A.comp T₁) (hA' : T₁.comp A' = A'.comp T₂)
    (hinj : ∀ μ : ℝ, μ ≠ 0 → μ ≠ 1 → ∀ φ ∈ eigenspace T₁.toLinearMap μ, A φ = 0 → φ = 0)
    (hinj' : ∀ μ : ℝ, μ ≠ 0 → μ ≠ 1 → ∀ φ ∈ eigenspace T₂.toLinearMap μ, A' φ = 0 → φ = 0) :
    Intertwiners T₁ T₂ where
  fwd μ h0 h1 := ⟨eigenRestrict A hA μ, (injective_iff_map_eq_zero _).mpr fun φ hφ =>
    Subtype.ext (hinj μ h0 h1 φ φ.2 (congrArg Subtype.val hφ))⟩
  bwd μ h0 h1 := ⟨eigenRestrict A' hA' μ, (injective_iff_map_eq_zero _).mpr fun φ hφ =>
    Subtype.ext (hinj' μ h0 h1 φ φ.2 (congrArg Subtype.val hφ))⟩

/-- The energy identity `‖A φ‖² = e ‖φ‖²` with `e > 0` gives injectivity. -/
theorem eq_zero_of_energy (A : H₁ →L[ℝ] H₂) {e : ℝ} (he : 0 < e) {φ : H₁}
    (hφ : ‖A φ‖ ^ 2 = e * ‖φ‖ ^ 2) (h0 : A φ = 0) : φ = 0 := by
  rw [h0, norm_zero] at hφ
  have h' : e * ‖φ‖ ^ 2 = 0 := by rw [← hφ]; ring
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h').resolve_left he.ne'))

end LeviMcKeanSinger

end IndexTheory
