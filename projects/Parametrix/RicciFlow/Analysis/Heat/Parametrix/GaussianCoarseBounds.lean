/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianAnnularJets

/-!
# Coarse Gaussian estimates with an arbitrary fixed positive width

The compact derivative bound doubles the width once. Its annular bound
absorbs every real time power, and the causal extension retains all zero jets.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full coarse Gaussian estimate, quantitative annular decay, and causal
finite regularity for actual Cq phase and amplitude on an open product domain.
The constant in each estimate is uniform through q and precedes every point. -/
theorem coarse_gaussian_jets {U : Set (E × ℝ)} (hU : IsOpen U)
    {q : ℕ} {S A : E × ℝ → ℝ} (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    (hS0 : ∀ y ∈ U, 0 < y.2 → 0 ≤ S y) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    let F := fun z : E × ℝ => z.2 ^ a * Real.exp (-S z / (c * z.2)) * A z
    (∀ K : Set (E × ℝ), IsCompact K → K ⊆ U →
      (∃ C ≥ 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ 1 → ∀ n : ℕ, n ≤ q →
        ‖iteratedFDeriv ℝ n F x‖ ≤ C * x.2 ^ (a - n) * Real.exp (-S x / ((2 * c) * x.2))) ∧
      ∀ δ > 0, ∀ b : ℝ, ∃ C ≥ 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ 1 → δ ≤ S x →
        ∀ n : ℕ, n ≤ q → ‖iteratedFDeriv ℝ n F x‖ ≤ C * x.2 ^ b) ∧
    ((q : ℝ) < a →
      ContDiffOn ℝ q ({z : E × ℝ | 0 < z.2}.indicator F) U ∧
      ∀ x ∈ U, x.2 ≤ 0 → ∀ n : ℕ, n ≤ q →
        iteratedFDeriv ℝ n ({z : E × ℝ | 0 < z.2}.indicator F) x = 0) := by
  let F := fun z : E × ℝ => z.2 ^ a * Real.exp (-S z / (c * z.2)) * A z
  have hSc := hS.div_const c
  have hSc0 : ∀ y ∈ U, 0 < y.2 → 0 ≤ S y / c :=
    fun y hy ht => div_nonneg (hS0 y hy ht) hc.le
  have hF : (fun z : E × ℝ => z.2 ^ a * Real.exp (-(S z / c) / z.2) * A z) = F := by
    funext z
    simp only [F, neg_div, div_div]
  constructor
  · intro K hK hKU
    constructor
    · obtain ⟨C, hC, hb⟩ := exists_gaussian_jet_bound_on_compact hU hK hKU hSc hA hSc0 a
      refine ⟨C, hC, fun x hx ht h1 n hn => ?_⟩
      have h := hb x hx ht h1 n hn
      have he : -((S x / c) / x.2) / 2 = -S x / ((2 * c) * x.2) := by ring
      simpa only [hF, he] using h
    · intro δ hδ b
      obtain ⟨C, hC, hb⟩ := exists_gaussian_annular_jet_bound_on_compact hU hK hKU
        hSc hA hSc0 a b (div_pos hδ hc)
      refine ⟨C, hC, fun x hx ht h1 hphase n hn => ?_⟩
      simpa only [hF] using hb x hx ht h1 (div_le_div_of_nonneg_right hphase hc.le) n hn
  · intro ha
    constructor
    · simpa only [hF] using contDiffOn_causal_gaussian hU hSc hA hSc0 ha
    · intro x hx ht n hn
      simpa only [hF] using iteratedFDeriv_causal_gaussian_eq_zero hU hSc hA hSc0 ha hx ht hn

end HeatParametrix
