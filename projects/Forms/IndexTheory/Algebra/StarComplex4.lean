import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Abstract four-dimensional star complexes and the signature involution

A package of differentials `d₀..d₃` and stars `s₀..s₄` with `⋆⋆ = (-1)^k` and `δ_k = -⋆d⋆`; the
APS involution `τ` with `τ² = 1`, the operator `D = d + δ` with `Dτ = -τD`, the eigenspaces `Ω^±`
and `D : Ω⁺ → Ω⁻`.
-/
noncomputable section

namespace IndexTheory

/-! ### The signature involution and `d + d*` on a four-dimensional star complex

Abstract algebra of the APS signature operator in dimension four: a cochain sequence
`V₀ → V₁ → V₂ → V₃ → V₄` with stars `⋆ₖ : Vₖ → V₄₋ₖ` satisfying `⋆⋆ = (-1)^k`, codifferentials
`δ = -⋆d⋆`, the involution `τ = i^{k(k-1)+2} ⋆` (real here: `τ = -⋆, ⋆, ⋆, -⋆, -⋆` on degrees
`4, 3, 2, 1, 0` read from the input degree), and `D = d + δ`. -/

namespace StarComplex4

variable {V₀ V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup V₄] [Module ℝ V₄]

/-- The data of a four-dimensional star complex: exterior derivatives and Hodge stars. -/
structure Data (V₀ V₁ V₂ V₃ V₄ : Type*) [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁]
    [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃]
    [AddCommGroup V₄] [Module ℝ V₄] where
  d₀ : V₀ →ₗ[ℝ] V₁
  d₁ : V₁ →ₗ[ℝ] V₂
  d₂ : V₂ →ₗ[ℝ] V₃
  d₃ : V₃ →ₗ[ℝ] V₄
  s₀ : V₀ →ₗ[ℝ] V₄
  s₁ : V₁ →ₗ[ℝ] V₃
  s₂ : V₂ →ₗ[ℝ] V₂
  s₃ : V₃ →ₗ[ℝ] V₁
  s₄ : V₄ →ₗ[ℝ] V₀
  s₄₀ : ∀ x, s₄ (s₀ x) = x
  s₀₄ : ∀ x, s₀ (s₄ x) = x
  s₃₁ : ∀ x, s₃ (s₁ x) = -x
  s₁₃ : ∀ x, s₁ (s₃ x) = -x
  s₂₂ : ∀ x, s₂ (s₂ x) = x

/-- The total space `Ω⁰ × Ω¹ × Ω² × Ω³ × Ω⁴`. -/
abbrev Total (V₀ V₁ V₂ V₃ V₄ : Type*) := V₀ × V₁ × V₂ × V₃ × V₄

namespace Data

variable (C : Data V₀ V₁ V₂ V₃ V₄)

/-- Codifferential `δ₁ = -⋆d⋆ : V₁ → V₀`. -/
def δ₁ : V₁ →ₗ[ℝ] V₀ := -(C.s₄ ∘ₗ C.d₃ ∘ₗ C.s₁)
/-- Codifferential `δ₂ = -⋆d⋆ : V₂ → V₁`. -/
def δ₂ : V₂ →ₗ[ℝ] V₁ := -(C.s₃ ∘ₗ C.d₂ ∘ₗ C.s₂)
/-- Codifferential `δ₃ = -⋆d⋆ : V₃ → V₂`. -/
def δ₃ : V₃ →ₗ[ℝ] V₂ := -(C.s₂ ∘ₗ C.d₁ ∘ₗ C.s₃)
/-- Codifferential `δ₄ = -⋆d⋆ : V₄ → V₃`. -/
def δ₄ : V₄ →ₗ[ℝ] V₃ := -(C.s₁ ∘ₗ C.d₀ ∘ₗ C.s₄)

/-- The signature involution `τ`. -/
def tau : Total V₀ V₁ V₂ V₃ V₄ →ₗ[ℝ] Total V₀ V₁ V₂ V₃ V₄ where
  toFun φ := (-C.s₄ φ.2.2.2.2, C.s₃ φ.2.2.2.1, C.s₂ φ.2.2.1, -C.s₁ φ.2.1, -C.s₀ φ.1)
  map_add' φ ψ := by simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk]
  map_smul' c φ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_neg, RingHom.id_apply, Prod.smul_mk]

theorem tau_apply (φ : Total V₀ V₁ V₂ V₃ V₄) :
    C.tau φ = (-C.s₄ φ.2.2.2.2, C.s₃ φ.2.2.2.1, C.s₂ φ.2.2.1, -C.s₁ φ.2.1, -C.s₀ φ.1) := rfl

/-- The signature operator `D = d + δ`. -/
def dirac : Total V₀ V₁ V₂ V₃ V₄ →ₗ[ℝ] Total V₀ V₁ V₂ V₃ V₄ where
  toFun φ := (C.δ₁ φ.2.1, C.d₀ φ.1 + C.δ₂ φ.2.2.1, C.d₁ φ.2.1 + C.δ₃ φ.2.2.2.1,
    C.d₂ φ.2.2.1 + C.δ₄ φ.2.2.2.2, C.d₃ φ.2.2.2.1)
  map_add' φ ψ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    exact Prod.ext rfl (Prod.ext (add_add_add_comm _ _ _ _) (Prod.ext (add_add_add_comm _ _ _ _)
      (Prod.ext (add_add_add_comm _ _ _ _) rfl)))
  map_smul' c φ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply, Prod.smul_mk]

theorem dirac_apply (φ : Total V₀ V₁ V₂ V₃ V₄) :
    C.dirac φ = (C.δ₁ φ.2.1, C.d₀ φ.1 + C.δ₂ φ.2.2.1, C.d₁ φ.2.1 + C.δ₃ φ.2.2.2.1,
      C.d₂ φ.2.2.1 + C.δ₄ φ.2.2.2.2, C.d₃ φ.2.2.2.1) := rfl

/-- `τ² = 1`. -/
theorem tau_tau (φ : Total V₀ V₁ V₂ V₃ V₄) : C.tau (C.tau φ) = φ := by
  obtain ⟨a, b, c, e, f⟩ := φ
  simp only [tau_apply, map_neg, neg_neg, C.s₀₄, C.s₁₃, C.s₂₂, C.s₃₁, C.s₄₀]

/-- **`D` anticommutes with `τ`**, hence maps `Ω⁺` to `Ω⁻`. -/
theorem dirac_tau (φ : Total V₀ V₁ V₂ V₃ V₄) : C.dirac (C.tau φ) = -C.tau (C.dirac φ) := by
  obtain ⟨a, b, c, e, f⟩ := φ
  simp only [dirac_apply, tau_apply, δ₁, δ₂, δ₃, δ₄, LinearMap.neg_apply, LinearMap.comp_apply,
    map_neg, map_add, neg_neg, C.s₀₄, C.s₁₃, C.s₂₂, C.s₃₁, C.s₄₀, Prod.neg_mk, neg_add_rev]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> abel_nf

/-- The `±1` eigenspaces `Ω^±` of `τ`. -/
def plus : Submodule ℝ (Total V₀ V₁ V₂ V₃ V₄) := LinearMap.ker (C.tau - LinearMap.id)
/-- The `-1` eigenspace of `τ`. -/
def minus : Submodule ℝ (Total V₀ V₁ V₂ V₃ V₄) := LinearMap.ker (C.tau + LinearMap.id)

theorem mem_plus {φ : Total V₀ V₁ V₂ V₃ V₄} : φ ∈ C.plus ↔ C.tau φ = φ := by
  simp [plus, sub_eq_zero]

theorem mem_minus {φ : Total V₀ V₁ V₂ V₃ V₄} : φ ∈ C.minus ↔ C.tau φ = -φ := by
  simp [minus, add_eq_zero_iff_eq_neg]

theorem dirac_mem_minus {φ : Total V₀ V₁ V₂ V₃ V₄} (h : φ ∈ C.plus) : C.dirac φ ∈ C.minus := by
  rw [mem_plus] at h
  rw [mem_minus]
  have := C.dirac_tau φ
  rw [h] at this
  calc C.tau (C.dirac φ) = - -C.tau (C.dirac φ) := (neg_neg _).symm
    _ = -C.dirac φ := by rw [← this]

/-- The signature operator `D : Ω⁺ → Ω⁻`. -/
def diracPlus : C.plus →ₗ[ℝ] C.minus :=
  (C.dirac.comp C.plus.subtype).codRestrict C.minus fun φ => C.dirac_mem_minus φ.2

end Data

end StarComplex4

end IndexTheory
