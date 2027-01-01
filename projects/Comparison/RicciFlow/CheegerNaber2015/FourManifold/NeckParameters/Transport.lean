/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckAssembly.MarkedChain

/-! Dyadic normalization and exact collar matching with one supported correction per chart. -/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open VolumeScales
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : ℕ}
  {X : Fin (N + 1) → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  (T : ∀ j : Fin N, X j.castSucc ≃ₘ⟮I, I⟯ X j.succ)
  (D : X 0 ≃ₘ⟮I, I⟯ X 0)
  (J : ∀ j : Fin N, X j.castSucc ≃ₘ⟮I, I⟯ X j.castSucc)

/-- Uncorrected change from global model parameters to the local unit at scale i.
For two consecutive shells T is twice the radius-preserving orthogonal descent. -/
def dyadicShellParameter (i : Fin (N + 1)) : X 0 ≃ₘ⟮I, I⟯ X i :=
  Fin.induction (motive := fun k => X 0 ≃ₘ⟮I, I⟯ X k) D (fun j P => P.trans (T j)) i

/-- The new chart uses the prefix of exact similarities, followed by a single supported
correction in the preceding model, then the last similarity. -/
def correctedDyadicShellParameter (i : Fin (N + 1)) : X 0 ≃ₘ⟮I, I⟯ X i :=
  Fin.cases (motive := fun k => X 0 ≃ₘ⟮I, I⟯ X k) D
    (fun j => ((dyadicShellParameter T D j.castSucc).trans (J j)).trans (T j)) i

private theorem dyadicRadius_fin_succ (α : ℕ) (j : Fin N) :
    dyadicRadius (α + j.succ.val) = dyadicRadius (α + j.castSucc.val) / 2 := by
  change (1/2 : ℝ)^(α+(j.val+1)) = (1/2 : ℝ)^(α+j.val)/2
  rw [← Nat.add_assoc,pow_succ]; ring

variable (ρ : ∀ i, X i → ℝ) {α : ℕ}

theorem dyadicShellParameter_radius
    (hD : ∀ x, ρ 0 (D x) = ρ 0 x / dyadicRadius α)
    (hT : ∀ j x, ρ j.succ (T j x) = 2 * ρ j.castSucc x) (i : Fin (N + 1)) (x : X 0) :
    ρ i (dyadicShellParameter T D i x) = ρ 0 x / dyadicRadius (α + i) := by
  induction i using Fin.induction with
  | zero => simpa [dyadicShellParameter] using hD x
  | succ j ih =>
    simp only [dyadicShellParameter,Fin.induction_succ]
    change ρ j.succ (T j (dyadicShellParameter T D j.castSucc x)) = _
    rw [hT,ih,dyadicRadius_fin_succ]
    ring

/-- The corrected parameter radius differs from the exact dyadic normalization by at
most twice the individual displacement bound, irrespective of the length of the chain. -/
theorem correctedDyadicShellParameter_radius {η : ℝ} (hη : 0 ≤ η)
    (hD : ∀ x, ρ 0 (D x) = ρ 0 x / dyadicRadius α)
    (hT : ∀ j x, ρ j.succ (T j x) = 2 * ρ j.castSucc x)
    (hJ : ∀ j x, |ρ j.castSucc (J j x) - ρ j.castSucc x| ≤ η) (i : Fin (N + 1)) (x : X 0) :
    |ρ i (correctedDyadicShellParameter T D J i x) - ρ 0 x / dyadicRadius (α + i)| ≤ 2 * η := by
  rw [← dyadicShellParameter_radius T D ρ hD hT]
  induction i using Fin.cases with
  | zero => simpa [correctedDyadicShellParameter,dyadicShellParameter] using hη
  | succ j =>
    let z := dyadicShellParameter T D j.castSucc x
    change |ρ j.succ (T j (J j z)) - ρ j.succ (dyadicShellParameter T D j.succ x)| ≤ _
    rw [show dyadicShellParameter T D j.succ x = T j z by
      simp only [dyadicShellParameter,Fin.induction_succ]; rfl,hT,hT]
    rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact mul_le_mul_of_nonneg_left (hJ j z) (by norm_num)

/-- The correction in chart i comes from chart i−1, and hence vanishes on the collar
of chart i which will be joined to the next chart. -/
theorem correctedDyadicShellParameter_eq_on_lower_band
    (hD : ∀ x, ρ 0 (D x) = ρ 0 x / dyadicRadius α)
    (hT : ∀ j x, ρ j.succ (T j x) = 2 * ρ j.castSucc x)
    (hJ : ∀ j x, ρ j.castSucc x < 1 / 2 → J j x = x)
    (i : Fin (N + 1)) (x : X 0) (hx : ρ 0 x ≤ (3 / 4) * dyadicRadius (α + i)) :
    correctedDyadicShellParameter T D J i x = dyadicShellParameter T D i x := by
  induction i using Fin.cases with
  | zero => simp [correctedDyadicShellParameter,dyadicShellParameter]
  | succ j =>
    let z := dyadicShellParameter T D j.castSucc x
    have hz : ρ j.castSucc z < 1/2 := by
      rw [dyadicShellParameter_radius T D ρ hD hT,div_lt_iff₀ (dyadicRadius_pos _)]
      rw [dyadicRadius_fin_succ] at hx
      linarith [dyadicRadius_pos (α+j.castSucc.val)]
    change T j (J j z) = _
    rw [hJ j z hz]
    simp only [dyadicShellParameter,Fin.induction_succ]
    rfl

end DifferentialGeometry.FourManifold
