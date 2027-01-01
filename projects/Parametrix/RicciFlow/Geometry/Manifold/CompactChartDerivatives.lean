/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # All finite actual coordinate derivatives on compact cores -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace ChartedSpace
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every actual coordinate derivative through a prescribed finite order
is bounded on a compact core inside the original smooth domain. -/
theorem exists_compact_coordinate_derivative_bound
    {U : Set M} (hU : IsOpen U) {f : M → F}
    (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) (p : M)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hKU : MapsTo (extChartAt I p).symm K U) (m : ℕ) :
    ∃ C > 0, ∀ x ∈ K, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (f ∘ (extChartAt I p).symm) x‖ ≤ C := by
  let Ω := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U
  have hΩ : IsOpen Ω := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) hU
  have hsub : K ⊆ Ω := fun x hx => ⟨hKt hx, hKU hx⟩
  have hc : ContDiffOn ℝ ∞ (f ∘ (extChartAt I p).symm) Ω :=
    (hf.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left)
      (fun _ hx => hx.2)).contDiffOn
  have hb (k : Fin (m + 1)) : ∃ C : ℝ, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (f ∘ (extChartAt I p).symm) x‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hc hΩ (by simp)).mono hsub)
  choose C hC using hb
  let B := 1 + ∑ k : Fin (m + 1), max 0 (C k)
  have hn : 0 ≤ ∑ k : Fin (m + 1), max 0 (C k) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨B, by dsimp only [B]; linarith, ?_⟩
  intro x hx k hk
  let j : Fin (m + 1) := ⟨k, by omega⟩
  have hs := Finset.single_le_sum (f := fun i : Fin (m + 1) => max 0 (C i))
    (fun _ _ => le_max_left _ _) (Finset.mem_univ j)
  exact (hC j x hx).trans ((le_max_right 0 (C j)).trans (by dsimp only [B]; linarith))

variable {HN N : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- The same bound applies to every actual coordinate representative of a
manifold-valued map. Source and target charts are fixed before the compact core. -/
theorem exists_compact_map_coordinate_derivative_bound
    {U : Set M} (hU : IsOpen U) {f : M → N}
    (hf : ContMDiffOn I J ∞ f U) (p : M) (q : N)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hKU : MapsTo (extChartAt I p).symm K U)
    (hKq : MapsTo (f ∘ (extChartAt I p).symm) K (extChartAt J q).source) (m : ℕ) :
    ∃ C > 0, ∀ x ∈ K, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (extChartAt J q ∘ f ∘ (extChartAt I p).symm) x‖ ≤ C := by
  let V := U ∩ f ⁻¹' (extChartAt J q).source
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU
    (isOpen_extChartAt_source q)
  have hc : ContMDiffOn I 𝓘(ℝ, F) ∞ (extChartAt J q ∘ f) V :=
    (contMDiffOn_extChartAt (I := J) (x := q)).comp (hf.mono inter_subset_left)
      (fun _ hx => by simpa only [extChartAt_source] using hx.2)
  exact exists_compact_coordinate_derivative_bound hV hc p hK hKt
    (fun x hx => ⟨hKU hx, hKq hx⟩) m

end ChartedSpace
