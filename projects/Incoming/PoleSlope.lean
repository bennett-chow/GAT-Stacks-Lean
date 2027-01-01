/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted interpolation for the determinant comparison.
-/
import PositivePoles

/-! # A single pole slope from one proper time

Choose a comparison potential L at a proper time b. For 0 < s < b
the potential (s/b)L keeps the class semipositive by convexity.
-/

noncomputable section
open Manifold ComplexManifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation Set
open scoped Manifold ContDiff
namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := N)

/-- There is no differentiability assumption on a family of poles. -/
theorem pole_slope {β χ : DifferentialForm II N 2} {b : ℝ} (hb : 0 < b)
    (hβ : ∀ x, SemiposAt β x) (L : C^∞⟮II, N; ℝ⟯)
    (hk : ∀ z : ℝ, IsCompact {x | z ≤ L x}) (hn : ∀ x, L x ≤ 0)
    (hp : ∀ x, ∀ v : TangentSpace II x, let e := ![v, JJ x v]
      0 ≤ β x e + b * χ x e + manifoldDdc JJ L L.contMDiff x e) :
    ∃ ℓ : C^∞⟮II, N; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) ∧ (∀ x, ℓ x ≤ 0) ∧
      ∀ s ∈ Ioo 0 b, ∀ x, SemiposAt
        (β - (2 * s) • ((-(1 / 2 : ℝ)) • χ) + s • manifoldDdc JJ ℓ ℓ.contMDiff) x := by
  let ℓ : C^∞⟮II, N; ℝ⟯ := b⁻¹ • L
  have hi := inv_pos.mpr hb
  refine ⟨ℓ, ?_, fun x => mul_nonpos_of_nonneg_of_nonpos hi.le (hn x), ?_⟩
  · intro z
    exact (hk (z / b⁻¹)).of_isClosed_subset
      (isClosed_le continuous_const ℓ.contMDiff.continuous)
      (fun _ hz => (div_le_iff₀' hi).mpr hz)
  have he : manifoldDdc JJ ℓ ℓ.contMDiff = b⁻¹ • manifoldDdc JJ L L.contMDiff :=
    manifoldDdc_smul JJ b⁻¹ L.contMDiff ℓ.contMDiff
  intro s hs x v
  rw [he, smul_smul, show (2 * s) * (-(1 / 2 : ℝ)) = -s by ring, neg_smul, sub_neg_eq_add,
    form_add_apply, form_smul_apply, form_smul_apply, form_add_apply, form_smul_apply]
  have h₁ := mul_nonneg (div_pos hs.1 hb).le (hp x v)
  have h₂ := mul_nonneg (sub_nonneg.mpr ((div_le_one hb).mpr hs.2.le)) (hβ x v)
  rw [mul_add, mul_add, ← mul_assoc, div_mul_cancel₀ _ hb.ne'] at h₁
  simp only [div_eq_mul_inv] at h₁ h₂
  linarith only [h₁, h₂]

end MMPCheck
end
