/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Support

/-! # One smooth compact cutoff sequence from a supplied smooth proper function -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth proper function bounded below by one produces the same smooth
compact cutoff sequence on every compact set. This theorem supplies no
derivative bounds on the proper function. -/
theorem proper_smooth_cutoff_sequence
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hproper : IsProperMap ρ)
    (hρ1 : ∀ x, 1 ≤ ρ x) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ s, η s ∈ Icc (0 : ℝ) 1)
    (hη1 : ∀ s ≤ (1 : ℝ), η s = 1) (hη0 : ∀ s, 2 ≤ s → η s = 0) :
    let χ := fun n : ℕ => fun x : M => η (ρ x / (n + 1 : ℝ))
    (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      (∀ x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (χ n) ⊆ ρ ⁻¹' Icc (1 : ℝ) (2 * (n + 1))) ∧
    (∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, EqOn (χ n) (fun _ => 1) K) := by
  dsimp only
  constructor
  · intro n
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => η (ρ x / (n + 1 : ℝ))) :=
      (hη.comp (contDiff_id.div_const (n + 1 : ℝ))).comp_contMDiff hρ
    have hclosed : IsClosed (ρ ⁻¹' Icc (1 : ℝ) (2 * (n + 1))) :=
      isClosed_Icc.preimage hρ.continuous
    have hsub : tsupport (fun x => η (ρ x / (n + 1 : ℝ))) ⊆
        ρ ⁻¹' Icc (1 : ℝ) (2 * (n + 1)) := by
      apply closure_minimal _ hclosed
      intro x hx
      refine ⟨hρ1 x, ?_⟩
      by_contra hbad
      have hlarge : 2 ≤ ρ x / (n + 1 : ℝ) :=
        (le_div_iff₀ hpos).mpr (le_of_lt (lt_of_not_ge hbad))
      exact hx (hη0 _ hlarge)
    exact ⟨hsmooth, (hproper.isCompact_preimage isCompact_Icc).of_isClosed_subset
      (isClosed_tsupport _) hsub, fun x => hη01 _, hsub⟩
  · intro K hK
    obtain ⟨B, hB⟩ := (hK.image hρ.continuous).bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    apply hη1
    apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    have hxB : ρ x ≤ B := hB ⟨x, hx, rfl⟩
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith

end RicciFlow.Analysis.Manifold
