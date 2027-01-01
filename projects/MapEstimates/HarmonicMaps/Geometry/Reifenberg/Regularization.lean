/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Scale
import HarmonicMaps.Geometry.Reifenberg.ExtendedComparison

/-!
# Smooth scales and actual extended Reifenberg planes

This construction starts with the original subspace-family hypotheses. It
produces the positive smooth scales, then uses their admissible centers to
construct the extended planes with finite dimension, 2r intersections, and
uniform large-window coherence. No approximating submanifold is asserted.
-/
open Set Metric
open scoped NNReal ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual regularization of a Reifenberg subspace family. The gradient
constant is uniform over the family, stopping function, dimension k, error,
and stage. The extended planes are the explicit `Reifenberg.extendedPlane`. -/
theorem exists_smooth_extended_reifenberg_family :
    ∃ C : ℝ≥0, ∀ (k : ℕ) (δ : ℝ≥0) (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E),
      IsReifenbergSubspaceFamily k δ c L → (δ : ℝ) ≤ 1 / 8 →
      ∃ σ : ℕ → E → ℝ, ∀ α,
        ContDiff ℝ ∞ (σ α) ∧
        (∀ x, σ α x ∈ Icc (2 * (1 / 1000 : ℝ) ^ (α + 1)) 2000) ∧
        (∀ x, ‖fderiv ℝ (σ α) x‖ ≤ (C : ℝ)) ∧
        (∀ x ∈ ball (0 : E) 1, σ α x ∈ Icc
          ((1 / 1000 : ℝ) * max (c x) (2 * (1 / 1000 : ℝ) ^ α))
          (1000 * max (c x) (2 * (1 / 1000 : ℝ) ^ α))) ∧
        (∀ x, x ∉ ball (0 : E) (3 / 2) → σ α x = 2000) ∧
        (∀ x, σ α x < 2000 → ∃ y ∈ ball (0 : E) 1,
          c y ≤ σ α x ∧ dist x y ≤ σ α x / 250) ∧
        (∀ x ∈ ball (0 : E) 1, c x ≤ (26 / 25 : ℝ) * σ α x) ∧
        (∀ x ∈ ball (0 : E) 1, c x ≤ 2 * (1 / 1000 : ℝ) ^ (α + 1) →
          σ α x = 2 * (1 / 1000 : ℝ) ^ (α + 1)) ∧
        (∀ x ∈ ball (0 : E) 1, 2000 * (1 / 1000 : ℝ) ^ α ≤ c x →
          σ (α + 1) x = σ α x) ∧
        (∀ x r, σ α x ≤ r →
          FiniteDimensional ℝ (Reifenberg.extendedPlane c L (σ α) x r).direction ∧
          Module.finrank ℝ (Reifenberg.extendedPlane c L (σ α) x r).direction = k) ∧
        (∀ x ∈ ball (0 : E) 2, ∀ r, σ α x ≤ r →
          ((Reifenberg.extendedPlane c L (σ α) x r : Set E) ∩ ball x (2 * r)).Nonempty) ∧
        (∀ x ∈ ball (0 : E) 2, ∀ r, σ α x ≤ r → ∀ A, 10 ≤ A → A ≤ (10 : ℝ) ^ 10 →
          ∀ z₁ ∈ ball x (A * r), ∀ z₂ ∈ ball x (A * r), ∀ t₁ t₂,
          σ α z₁ ≤ t₁ → r / A < t₁ → t₁ < min (A * r) 2 →
          σ α z₂ ≤ t₂ → r / A < t₂ → t₂ < min (A * r) 2 →
          hausdorffEDist
            ((Reifenberg.extendedPlane c L (σ α) z₁ t₁ : Set E) ∩ ball x (A * r))
            ((Reifenberg.extendedPlane c L (σ α) z₂ t₂ : Set E) ∩ ball x (A * r)) ≤
            ENNReal.ofReal (8 * (δ : ℝ) * r)) ∧
        (∀ x, σ (α + 1) x ≤ σ α x) ∧
        ∀ β ≤ α + 1, ∀ x ∈ ball (0 : E) 1, c x ≤ 2 * (1 / 1000 : ℝ) ^ β →
          σ α x ≤ 2 * (1 / 1000 : ℝ) ^ β := by
  obtain ⟨C, h⟩ := exists_reifenberg_scale_regularizations (E := E)
  refine ⟨C, ?_⟩
  intro k δ c L hF hδ
  obtain ⟨σ, hσ⟩ := h c hF.cutoff_lipschitz (fun x hx => (hF.cutoff_bounds x hx).2)
  refine ⟨σ, ?_⟩
  intro α
  obtain ⟨hsmooth, hbounds, hgrad, hcompare, houter, _hdist, hcenter, hcore,
    hstable, hmono, hlevel⟩ := hσ α
  have hpos (x : E) : 0 < σ α x := lt_of_lt_of_le (by positivity) (hbounds x).1
  refine ⟨hsmooth, hbounds, hgrad, hcompare, houter, hcenter,
    (fun x hx => hF.cutoff_le_mul_of_admissible_centers hcenter hx), hcore, hstable,
    (fun x r hσr => hF.extendedPlane_dimension hpos hcenter hσr),
    (fun x hx r hσr => hF.extendedPlane_intersects hδ hcenter hx ((hpos x).trans_le hσr) hσr),
    ?_, hmono, hlevel⟩
  intro x hx r hσr A hA hAmax z₁ hz₁ z₂ hz₂ t₁ t₂ hσ₁ ht₁ ht₁' hσ₂ ht₂ ht₂'
  exact hF.extendedPlane_coherent (by linarith) hcenter hx ((hpos x).trans_le hσr) hσr
    hA hAmax hz₁ hz₂ hσ₁ ht₁ ht₁' hσ₂ ht₂ ht₂'
