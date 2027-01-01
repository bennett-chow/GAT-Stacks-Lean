/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.LocalCoarseHausdorffExtension
import CheegerColdingNaber.Topology.MetricSpace.RelativeErrorGluing

/-! Scale-dependent sampling with a distortion bound independent of the smallest patch. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- If patch separation is controlled relative to the sum of reference
radii, sampling at a fixed fraction of each radius gives a global distortion
independent of the smallest radius. The actual Hausdorff error is required to
be below every local sampling scale. -/
theorem LipschitzWith.exists_adaptive_coarse_patch_transplant
    {Z ι : Type*} [MetricSpace Z] {H : Z → ℝ} {A c ξ Rmax : ℝ≥0}
    (hH : LipschitzWith A H) (hc : 0 < c) (hξ : 0 < ξ)
    {S T : Set Z} (hS : IsCompact S) (hne : S.Nonempty)
    (hfin : hausdorffEDist T S ≠ ⊤)
    (z : ι → Z) (r R : ι → ℝ) (a K : ι → ℝ≥0)
    (ha : ∀ j, 0 < a j) (hamax : ∀ j, a j ≤ Rmax) (hKA : ∀ j, K j ≤ A)
    (hsmall : ∀ j, hausdorffDist T S ≤ (ξ : ℝ) * a j)
    (hmargin : ∀ j, r j + hausdorffDist T S ≤ R j)
    (hcoarse : ∀ j, ∀ x ∈ S ∩ closedBall (z j) (R j),
      ∀ y ∈ S ∩ closedBall (z j) (R j), (ξ : ℝ) * a j < dist x y →
        |H x - H y| ≤ (K j : ℝ) * dist x y)
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ T ∩ closedBall (z j) (r j),
      ∀ y ∈ T ∩ closedBall (z k) (r k),
        (c : ℝ) * ((a j : ℝ) + a k) ≤ dist x y) :
    ∃ (G : Z → ℝ) (F : ι → Z → ℝ),
      LipschitzWith (A + 4 * A * ξ / c) G ∧
      (∀ j, LipschitzWith (K j) (F j)) ∧
      (∀ j x, x ∈ T ∩ closedBall (z j) (r j) → G x = F j x) ∧
      ∀ x, |G x - H x| ≤ 4 * (A : ℝ) * ξ * Rmax := by
  classical
  choose F hF _ hnear using fun j =>
    hH.exists_local_coarse_hausdorff_extension (mul_pos hξ (ha j)) hS hne hfin
      (z j) (hmargin j) (fun x hx y hy hxy =>
        hcoarse j x hx y hy (by simpa only [NNReal.coe_mul] using hxy))
  let ε (j : ι) : ℝ≥0 := 4 * A * ξ * a j
  have hclose : ∀ j x, x ∈ T ∩ closedBall (z j) (r j) → |F j x - H x| ≤ ε j := by
    intro j x hx
    have hh := hnear j x hx
    simp only [NNReal.coe_mul] at hh
    have hK : (K j : ℝ) ≤ A := hKA j
    have hδ := hsmall j
    have hδnonneg : 0 ≤ hausdorffDist T S := hausdorffDist_nonneg
    change |F j x - H x| ≤ 4 * (A : ℝ) * ξ * a j
    nlinarith [A.coe_nonneg, (K j).coe_nonneg, (ξ * a j).coe_nonneg]
  have hB : ∀ j, ε j ≤ 4 * A * ξ * Rmax := by
    intro j
    exact mul_le_mul_of_nonneg_left (hamax j) (by positivity)
  have hrel : ∀ j k, j ≠ k → ∀ x ∈ T ∩ closedBall (z j) (r j),
      ∀ y ∈ T ∩ closedBall (z k) (r k),
        (ε j : ℝ) + ε k ≤ ((4 * A * ξ / c : ℝ≥0) : ℝ) * dist x y := by
    intro j k hjk x hx y hy
    have hh := hsep j k hjk x hx y hy
    have hcR : (0 : ℝ) < c := hc
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 4 * (A : ℝ) * ξ / c by positivity)
    simp only [ε, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
    have hid : (4 * (A : ℝ) * ξ / c) * ((c : ℝ) * ((a j : ℝ) + a k)) =
        4 * (A : ℝ) * ξ * a j + 4 * (A : ℝ) * ξ * a k := by
      field_simp
    rw [hid] at hh'
    exact hh'
  obtain ⟨G, hG, heq, hgclose⟩ := hH.exists_relative_error_gluing
    (fun j => T ∩ closedBall (z j) (r j)) F ε
    (fun j => ((hF j).weaken (hKA j)).lipschitzOnWith) hB hrel hclose
  refine ⟨G, F, hG, hF, heq, ?_⟩
  intro x
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hgclose x
