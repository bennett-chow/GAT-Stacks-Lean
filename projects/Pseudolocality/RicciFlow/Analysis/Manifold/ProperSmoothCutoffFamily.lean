/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ProperSmoothCutoffs

/-! # A common smooth compact cutoff family at every real radius -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- One proper smooth function gives a common compact cutoff family for all real
radii, eventually identically one on each compact set. Profile conditions are
needed only at nonnegative arguments. -/
theorem proper_smooth_cutoff_family
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hproper : IsProperMap ρ)
    (hρ₁ : ∀ x, 1 ≤ ρ x) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη₀₁ : ∀ s, 0 ≤ s → η s ∈ Icc (0 : ℝ) 1)
    (hη₁ : ∀ s ∈ Icc (0 : ℝ) 1, η s = 1) (hη₀ : ∀ s, 2 ≤ s → η s = 0) :
    let χ := fun A : ℝ => fun x : M => η (ρ x / A)
    (∀ A, 1 ≤ A → ContMDiff I 𝓘(ℝ) ∞ (χ A) ∧ HasCompactSupport (χ A) ∧
      (∀ x, χ A x ∈ Icc (0 : ℝ) 1) ∧ tsupport (χ A) ⊆ ρ ⁻¹' Icc (1 : ℝ) (2 * A)) ∧
    (∀ K : Set M, IsCompact K → ∀ᶠ A in atTop, EqOn (χ A) (fun _ => 1) K) ∧
    (∀ x, Tendsto (fun A => χ A x) atTop (𝓝 1)) := by
  dsimp only
  have hpos (x : M) : 0 ≤ ρ x := zero_le_one.trans (hρ₁ x)
  have hevent : ∀ K : Set M, IsCompact K →
      ∀ᶠ A : ℝ in atTop, EqOn (fun x => η (ρ x / A)) (fun _ => 1) K := by
    intro K hK
    obtain ⟨B, hB⟩ := (hK.image hρ.continuous).bddAbove
    filter_upwards [eventually_ge_atTop (max 1 B)] with A hA x hx
    have hA₁ : 1 ≤ A := (le_max_left _ _).trans hA
    have hA₀ : 0 < A := zero_lt_one.trans_le hA₁
    exact hη₁ _ ⟨div_nonneg (hpos x) hA₀.le,
      (div_le_one hA₀).mpr ((hB ⟨x, hx, rfl⟩).trans ((le_max_right _ _).trans hA))⟩
  refine ⟨?_, hevent, ?_⟩
  · intro A hA
    have hA₀ : 0 < A := zero_lt_one.trans_le hA
    have hsmooth : ContMDiff I 𝓘(ℝ) ∞ (fun x => η (ρ x / A)) :=
      (hη.comp (contDiff_id.div_const A)).comp_contMDiff hρ
    have hclosed : IsClosed (ρ ⁻¹' Icc (1 : ℝ) (2 * A)) :=
      isClosed_Icc.preimage hρ.continuous
    have hsub : tsupport (fun x => η (ρ x / A)) ⊆ ρ ⁻¹' Icc (1 : ℝ) (2 * A) := by
      apply closure_minimal _ hclosed
      intro x hx
      refine ⟨hρ₁ x, ?_⟩
      by_contra hbad
      exact hx (hη₀ _ ((le_div_iff₀ hA₀).mpr (le_of_lt (lt_of_not_ge hbad))))
    exact ⟨hsmooth, (hproper.isCompact_preimage isCompact_Icc).of_isClosed_subset
      (isClosed_tsupport _) hsub, fun x => hη₀₁ _ (div_nonneg (hpos x) hA₀.le), hsub⟩
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent {x} isCompact_singleton] with A hA
    exact (hA (mem_singleton x)).symm

end RicciFlow.Analysis.Manifold
