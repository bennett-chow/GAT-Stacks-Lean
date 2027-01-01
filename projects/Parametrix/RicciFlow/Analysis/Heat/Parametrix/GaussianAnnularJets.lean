/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianCausal
import RicciFlow.Analysis.Heat.Parametrix.GaussianDecay

/-!
# Quantitative annular bounds for all finite Gaussian jets

On a compact core, a positive phase lower bound absorbs every prescribed
real time power, with one constant for all derivatives through the selected
finite order. The inputs need exactly that finite regularity.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform quantitative decay of every actual Gaussian jet through q on a
positive-phase annulus. There is no finite-dimensional or completeness assumption. -/
theorem exists_gaussian_annular_jet_bound_on_compact
    {U K : Set (E × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {q : ℕ} {S A : E × ℝ → ℝ} (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    (hS0 : ∀ y ∈ U, 0 < y.2 → 0 ≤ S y) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ 1 → δ ≤ S x → ∀ n : ℕ, n ≤ q →
      ‖iteratedFDeriv ℝ n (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x‖ ≤
        C * x.2 ^ b := by
  classical
  obtain ⟨C, hC, hc⟩ := exists_gaussian_jet_bound_on_compact hU hK hKU hS hA hS0 a
  have he (n : Fin (q + 1)) := exists_rpow_mul_exp_neg_div_le
    (show 0 < δ / 2 by positivity) (a - n.val) b 1
  choose B hB hb using he
  let D := ∑ n : Fin (q + 1), B n
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hB i)
  have hBD (n : Fin (q + 1)) : B n ≤ D :=
    Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ n)
  refine ⟨C * D, mul_nonneg hC hD, fun x hx ht h1 hphase n hn => ?_⟩
  let i : Fin (q + 1) := ⟨n, by omega⟩
  have hexp : Real.exp (-(S x / x.2) / 2) ≤ Real.exp (-(δ / 2) / x.2) := by
    apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_right hphase ht.le
    have hid : -(δ / 2) / x.2 = -(δ / x.2) / 2 := by ring
    rw [hid]
    linarith
  calc
    _ ≤ C * x.2 ^ (a - n) * Real.exp (-(S x / x.2) / 2) := hc x hx ht h1 n hn
    _ ≤ C * x.2 ^ (a - n) * Real.exp (-(δ / 2) / x.2) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (Real.rpow_nonneg ht.le _))
    _ = C * (x.2 ^ (a - n) * Real.exp (-(δ / 2) / x.2)) := mul_assoc _ _ _
    _ ≤ C * (B i * x.2 ^ b) := mul_le_mul_of_nonneg_left (hb i x.2 ht h1) hC
    _ ≤ C * (D * x.2 ^ b) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hBD i) (Real.rpow_nonneg ht.le _)) hC
    _ = _ := (mul_assoc _ _ _).symm

end HeatParametrix
