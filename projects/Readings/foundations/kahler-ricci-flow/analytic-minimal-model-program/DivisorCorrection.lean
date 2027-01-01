/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SignedDiscrepancy

/-! # Computing the correction on a normal coordinate disk -/

open Filter InnerProductSpace Laplacian

namespace Real

variable {X ι : Type*} [Fintype ι] {a D : ι → ℝ} {f : ι → X → ℝ} {γ : ℂ → X}

/-- Include only the logarithms with positive discrepancy. -/
noncomputable def divisorCorrection (a : ι → ℝ) (f : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, max (a i) 0 * f i x

/-- Compute the second derivative using the same logarithms and
the same direction as in the Ricci formula. -/
theorem divisorCorrection_disk (a : ι → ℝ) (hf : ∀ i, ContDiffAt ℝ 2 (f i ∘ γ) 0) :
    ContDiffAt ℝ 2 (divisorCorrection a f ∘ γ) 0 ∧
    Δ (divisorCorrection a f ∘ γ) 0 = 4 * ∑ i, max (a i) 0 * (Δ (f i ∘ γ) 0 / 4) := by
  classical
  have calcSum (s : Finset ι) :
      ContDiffAt ℝ 2 (∑ i ∈ s, max (a i) 0 • (f i ∘ γ)) 0 ∧
      Δ (∑ i ∈ s, max (a i) 0 • (f i ∘ γ)) 0 =
        4 * ∑ i ∈ s, max (a i) 0 * (Δ (f i ∘ γ) 0 / 4) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mul_zero]
      refine ⟨contDiffAt_const, ?_⟩
      change Δ (fun _ : ℂ => (0 : ℝ)) 0 = 0
      rw [laplacian_const]; rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have smooth : ContDiffAt ℝ 2 (max (a i) 0 • (f i ∘ γ)) 0 := (hf i).const_smul (max (a i) 0)
      refine ⟨smooth.add ih.1, ?_⟩
      rw [smooth.laplacian_add ih.1, laplacian_smul _ (hf i), ih.2, smul_eq_mul]
      ring
  have eq : divisorCorrection a f ∘ γ = ∑ i, max (a i) 0 • (f i ∘ γ) := by
    funext z
    simp [divisorCorrection, Finset.sum_apply]
  rw [eq]
  exact calcSum _

/-- The same constant controls both the corrected term and the
Ricci lower bound. The smooth part is allowed a loss A. -/
theorem corrected_ricci (a : ι → ℝ) {δ A t L r : ℝ} (hd : 0 < δ)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (cost : ∀ i, 0 ≤ D i)
    (sections : ∀ i, IsSectionLog (f i ∘ γ) δ (D i) t) (smooth : -(A * t) ≤ r) :
    let C := A + ∑ i, |a i| * D i
    let p := Δ (divisorCorrection a f ∘ γ) 0 / 4
    0 ≤ C * t + p ∧ -L - (C * t + p) ≤ -L + r - ∑ i, a i * (Δ (f i ∘ γ) 0 / 4) := by
  have pos := fun i => mul_nonneg (cost i) ht
  have signs := signed_discrepancy a pos (fun i => (sections i).lower hd (pos i))
  dsimp only
  rw [(divisorCorrection_disk a (fun i => (sections i).1)).2, add_mul]
  obtain ⟨lo, hi⟩ := max_le_iff.mp signs
  constructor <;> linarith [mul_nonneg hA ht]

end Real
