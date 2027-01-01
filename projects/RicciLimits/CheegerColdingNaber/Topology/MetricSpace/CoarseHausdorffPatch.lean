/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.LocalCoarseHausdorffExtension
import CheegerColdingNaber.Topology.MetricSpace.SeparatedLipschitzGluing

/-! Quantitative patch transplantation from finite-scale target slopes. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Coarse target slopes, with no restriction below the sampling scale,
construct a global function retaining the smaller local constants on separated
source regions. Both the uniform error and global distortion explicitly track
the sampling scale and the actual Hausdorff distance. -/
theorem LipschitzWith.exists_coarse_hausdorff_patch_transplant
    {Z ι : Type*} [MetricSpace Z] {H : Z → ℝ} {A d σ : ℝ≥0}
    (hH : LipschitzWith A H) (hd : 0 < d) (hσ : 0 < σ)
    {S T : Set Z} (hS : IsCompact S) (hne : S.Nonempty)
    (hfin : hausdorffEDist T S ≠ ⊤)
    (z : ι → Z) (r R : ι → ℝ) (K : ι → ℝ≥0) (hKA : ∀ j, K j ≤ A)
    (hmargin : ∀ j, r j + hausdorffDist T S ≤ R j)
    (hcoarse : ∀ j, ∀ x ∈ S ∩ closedBall (z j) (R j),
      ∀ y ∈ S ∩ closedBall (z j) (R j), (σ : ℝ) < dist x y →
        |H x - H y| ≤ (K j : ℝ) * dist x y)
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ T ∩ closedBall (z j) (r j),
      ∀ y ∈ T ∩ closedBall (z k) (r k), (d : ℝ) ≤ dist x y) :
    ∃ (G : Z → ℝ) (F : ι → Z → ℝ),
      LipschitzWith (A + 2 * (2 * A * (σ + (hausdorffDist T S).toNNReal)) / d) G ∧
      (∀ j, LipschitzWith (K j) (F j) ∧
        ∀ x ∈ S ∩ closedBall (z j) (R j), |F j x - H x| ≤ ((A : ℝ) + K j) * σ) ∧
      (∀ j x, x ∈ T ∩ closedBall (z j) (r j) → G x = F j x) ∧
      ∀ x, |G x - H x| ≤ 2 * (A : ℝ) * (σ + hausdorffDist T S) := by
  classical
  choose F hF heq hnear using fun j =>
    hH.exists_local_coarse_hausdorff_extension hσ hS hne hfin (z j) (hmargin j) (hcoarse j)
  let ε : ℝ≥0 := 2 * A * (σ + (hausdorffDist T S).toNNReal)
  have hε : (ε : ℝ) = 2 * (A : ℝ) * (σ + hausdorffDist T S) := by
    simp only [ε, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat,
      Real.coe_toNNReal _ hausdorffDist_nonneg]
  have hclose : ∀ j x, x ∈ T ∩ closedBall (z j) (r j) → |F j x - H x| ≤ ε := by
    intro j x hx
    rw [hε]
    exact (hnear j x hx).trans (by
      have hK : (K j : ℝ) ≤ A := hKA j
      have hδ : 0 ≤ hausdorffDist T S := hausdorffDist_nonneg
      nlinarith [σ.coe_nonneg])
  obtain ⟨G, hG, hGF, hGH⟩ := hH.exists_separated_gluing hd
    (fun j => T ∩ closedBall (z j) (r j)) F
    (fun j => ((hF j).weaken (hKA j)).lipschitzOnWith) hsep hclose
  exact ⟨G, F, hG, fun j => ⟨hF j, heq j⟩, hGF, fun x => by simpa only [hε] using hGH x⟩
