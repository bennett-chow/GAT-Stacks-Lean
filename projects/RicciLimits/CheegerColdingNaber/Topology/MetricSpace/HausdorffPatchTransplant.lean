/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.SeparatedLipschitzGluing
import CheegerColdingNaber.Topology.MetricSpace.LocalHausdorffExtension

/-! Actual gluing of buffered local target extensions on separated source regions. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Buffered target Lipschitz bounds produce actual local extensions and one
global source function. The latter agrees with each extension on its source
region, is uniformly close to the target ambient function everywhere, and has
an explicit Lipschitz loss tending to zero with Hausdorff distance. -/
theorem LipschitzWith.exists_hausdorff_patch_transplant
    {Z ι : Type*} [MetricSpace Z] {H : Z → ℝ} {A d : ℝ≥0}
    (hH : LipschitzWith A H) (hd : 0 < d)
    {S T : Set Z} (hS : IsCompact S) (hne : S.Nonempty)
    (hfin : hausdorffEDist T S ≠ ⊤)
    (z : ι → Z) (r R : ι → ℝ) (K : ι → ℝ≥0) (hKA : ∀ j, K j ≤ A)
    (hmargin : ∀ j, r j + hausdorffDist T S ≤ R j)
    (hlocal : ∀ j, LipschitzOnWith (K j) H (S ∩ closedBall (z j) (R j)))
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ T ∩ closedBall (z j) (r j),
      ∀ y ∈ T ∩ closedBall (z k) (r k), (d : ℝ) ≤ dist x y) :
    ∃ (G : Z → ℝ) (F : ι → Z → ℝ),
      LipschitzWith (A + 2 * (2 * A * (hausdorffDist T S).toNNReal) / d) G ∧
      (∀ j, LipschitzWith (K j) (F j) ∧ EqOn (F j) H (S ∩ closedBall (z j) (R j))) ∧
      (∀ j x, x ∈ T ∩ closedBall (z j) (r j) → G x = F j x) ∧
      ∀ x, |G x - H x| ≤ 2 * (A : ℝ) * hausdorffDist T S := by
  classical
  choose F hF heq hnear using fun j =>
    (hlocal j).exists_local_hausdorff_extension hH hS hne hfin (z j) (hmargin j)
  let ε : ℝ≥0 := 2 * A * (hausdorffDist T S).toNNReal
  have hε : (ε : ℝ) = 2 * (A : ℝ) * hausdorffDist T S := by
    simp only [ε, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ hausdorffDist_nonneg]
  have hclose : ∀ j x, x ∈ T ∩ closedBall (z j) (r j) → |F j x - H x| ≤ ε := by
    intro j x hx
    rw [hε]
    exact (hnear j x hx).trans (by
      have hK : (K j : ℝ) ≤ A := hKA j
      have hδ : 0 ≤ hausdorffDist T S := hausdorffDist_nonneg
      nlinarith)
  obtain ⟨G, hG, hGF, hGH⟩ := hH.exists_separated_gluing hd
    (fun j => T ∩ closedBall (z j) (r j)) F
    (fun j => ((hF j).weaken (hKA j)).lipschitzOnWith) hsep hclose
  exact ⟨G, F, hG, fun j => ⟨hF j, heq j⟩, hGF, fun x => by simpa only [hε] using hGH x⟩
