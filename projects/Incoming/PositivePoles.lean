/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted interpolation of the outgoing comparison pole.
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison poles from the proper endpoint

At time r use the fraction r/T of the pole at T, adding the same
fraction of the endpoint primitive. Subtract an upper bound for that
primitive before scaling, so the new superlevels remain compact.
-/

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

local notation "II" => 𝓘(ℝ, E)

section Open
variable {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S]
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := S)

/-- The corrected form is the convex combination of A and B + ddᶜℓ.
The last three inputs are the conclusions of open_comparison_pole. -/
theorem positive_poles {A χ B : DifferentialForm II S 2} {T C : ℝ}
    (hT : 0 < T) (hA : ∀ x, SemiposAt A x)
    (b : C^∞⟮II, S; ℝ⟯) (hb : ∀ x, b x ≤ C)
    (hend : B = A + T • χ + manifoldDdc JJ b b.contMDiff)
    (ℓ : C^∞⟮II, S; ℝ⟯) (hk : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x})
    (hn : ∀ x, ℓ x ≤ 0)
    (hB : ∀ x, SemiposAt (manifoldDdc JJ ℓ ℓ.contMDiff + (1 : ℝ) • B) x) :
    ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, S; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ v : TangentSpace II x, let e := ![v, JJ x v]
        0 ≤ A x e + r * χ x e + manifoldDdc JJ L L.contMDiff x e := by
  intro r hr
  let a := r / T
  have ha : 0 < a := div_pos hr.1 hT
  have ha' : a ≤ 1 := (div_le_one hT).mpr hr.2.le
  let q : C^∞⟮II, S; ℝ⟯ := ⟨_, contMDiff_affine ℓ.contMDiff b.contMDiff 1 (-C)⟩
  have hq (x : S) : q x ≤ ℓ x := by
    change ℓ x + 1 * b x + -C ≤ ℓ x
    linarith only [hb x]
  let L : C^∞⟮II, S; ℝ⟯ := a • q
  have hle (x : S) : L x ≤ a * ℓ x := mul_le_mul_of_nonneg_left (hq x) ha.le
  refine ⟨L, ?_, fun x => (hle x).trans (mul_nonpos_of_nonneg_of_nonpos ha.le (hn x)), ?_⟩
  · intro z
    refine (hk (z / a)).of_isClosed_subset
      (isClosed_le continuous_const L.contMDiff.continuous) ?_
    intro x hx
    exact (div_le_iff₀' ha).mpr (le_trans hx (hle x))
  intro x v e
  have h₁ := hB x v
  rw [one_smul, hend, form_add_apply, form_add_apply, form_add_apply, form_smul_apply] at h₁
  have hscale : manifoldDdc JJ L L.contMDiff = a • manifoldDdc JJ q q.contMDiff :=
    manifoldDdc_smul JJ a q.contMDiff L.contMDiff
  have hsum : manifoldDdc JJ q q.contMDiff =
      manifoldDdc JJ ℓ ℓ.contMDiff + (1 : ℝ) • manifoldDdc JJ b b.contMDiff :=
    manifoldDdc_affine ℓ.contMDiff b.contMDiff 1 (-C) q.contMDiff
  dsimp only [e]
  rw [hscale, hsum, one_smul, form_smul_apply, form_add_apply]
  have he : a * T = r := div_mul_cancel₀ _ hT.ne'
  have h₂ := congrArg (fun z : ℝ => z * χ x ![v, JJ x v]) he
  linarith only [mul_nonneg (sub_nonneg.mpr ha') (hA x v), mul_nonneg ha.le h₁, h₂]

end Open

section Resolution
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (Ω : TopologicalSpace.Opens M)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := Ω)

/-- The primitive provided by resolution_gauge is smooth on the whole
compact resolution, so its restriction has the required upper bound. -/
theorem positive_poles_of_resolution {A χ B : DifferentialForm II Ω 2} {T : ℝ}
    (hT : 0 < T) (hA : ∀ x, SemiposAt A x) (b₁ : C^∞⟮II, M; ℝ⟯)
    (hend : B = A - (2 * T) • ((-(1 / 2 : ℝ)) • χ) +
      manifoldDdc JJ (b₁ ∘ (Subtype.val : Ω → M)) (b₁.contMDiff.comp contMDiff_subtype_val))
    (ℓ : C^∞⟮II, Ω; ℝ⟯) (hk : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x})
    (hn : ∀ x, ℓ x ≤ 0)
    (hB : ∀ x, SemiposAt (manifoldDdc JJ ℓ ℓ.contMDiff + (1 : ℝ) • B) x) :
    ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, Ω; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ v : TangentSpace II x, let e := ![v, JJ x v]
        0 ≤ A x e + r * χ x e + manifoldDdc JJ L L.contMDiff x e := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image b₁.contMDiff.continuous.continuousOn
  let b : C^∞⟮II, Ω; ℝ⟯ := ⟨b₁ ∘ Subtype.val, b₁.contMDiff.comp contMDiff_subtype_val⟩
  have hb (x : Ω) : b x ≤ C := hC ⟨x.val, mem_univ _, rfl⟩
  rw [smul_smul, show (2 * T) * (-(1 / 2 : ℝ)) = -T by ring,
    neg_smul, sub_neg_eq_add] at hend
  exact positive_poles hT hA b hb hend ℓ hk hn hB

end Resolution
end MMPCheck
end
