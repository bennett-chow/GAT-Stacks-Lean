/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Nat.Choose.Sum

/-! # Actual finite jet bounds on open coordinate domains -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace FiniteJetBounds
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The sum of the norms of the actual Frechet jets through a finite order. -/
def jetSum (m : ℕ) (f : E → F) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j f x‖

/-- Every finite jet sum is nonnegative, without a differentiability premise. -/
theorem jetSum_nonneg (m : ℕ) (f : E → F) (x : E) : 0 ≤ jetSum m f x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- Each actual jet is bounded by the same finite jet sum. -/
theorem norm_jet_le_jetSum {m j : ℕ} (hj : j ≤ m) (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ jetSum m f x :=
  Finset.single_le_sum (fun k _ => norm_nonneg (iteratedFDeriv ℝ k f x))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Increasing the order only increases the actual nonnegative jet sum. -/
theorem jetSum_mono {j m : ℕ} (hjm : j ≤ m) (f : E → F) (x : E) :
    jetSum j f x ≤ jetSum m f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hjm 1))
    (fun _ _ _ => norm_nonneg _)

/-- On an open set, the finite product estimate uses actual ambient jets,
with only the stated finite regularity of both factors. -/
theorem norm_iteratedFDeriv_mul_le_on {U : Set E} (hU : IsOpen U)
    {f g : E → ℝ} {q k : ℕ} (hf : ContDiffOn ℝ q f U) (hg : ContDiffOn ℝ q g U)
    {x : E} (hx : x ∈ U) (hk : k ≤ q) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (k - j) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx
    (show (k : ℕ∞ω) ≤ q by exact_mod_cast hk)
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using h

/-- Finite product jets inherit common bounds at the same derivative order. -/
theorem norm_product_jet_le_of_bounds {U : Set E} (hU : IsOpen U)
    {f g : E → ℝ} {q k : ℕ} (hf : ContDiffOn ℝ q f U) (hg : ContDiffOn ℝ q g U)
    {x : E} (hx : x ∈ U) (hk : k ≤ q) {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hb : ∀ j ≤ q, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (hw : ∀ j ≤ q, ‖iteratedFDeriv ℝ j g x‖ ≤ W) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ q * B * W := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (k - j) g x‖ :=
      norm_iteratedFDeriv_mul_le_on hU hf hg hx hk
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B * W := by
      apply Finset.sum_le_sum
      intro j hj
      have hjq : j ≤ q := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j hjq) (Nat.cast_nonneg _))
        (hw (k - j) ((Nat.sub_le k j).trans hk)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hB)
    _ = (2 : ℝ) ^ k * B * W := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose k
    _ ≤ (2 : ℝ) ^ q * B * W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hB) hW

/-- The derivatives of a directional derivative are bounded by the next
actual derivative, with no surplus derivative in the input regularity. -/
theorem norm_iteratedFDeriv_directional_le {U : Set E} (hU : IsOpen U)
    {f : E → F} {q k : ℕ} (hf : ContDiffOn ℝ (q + 1 : ℕ) f U)
    {x : E} (hx : x ∈ U) (hk : k ≤ q) (v : E) :
    ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  have hd : ContDiffAt ℝ q (fderiv ℝ f) x :=
    (hf.fderiv_of_isOpen hU (by simp)).contDiffAt (hU.mem_nhds hx)
  simpa only [norm_iteratedFDeriv_fderiv] using
    norm_iteratedFDeriv_clm_apply_const (c := v) hd
      (show (k : ℕ∞ω) ≤ q by exact_mod_cast hk)

/-- An actual derivative of a finite sum obeys the common summand bound. -/
theorem norm_iteratedFDeriv_sum_le_of_bound [Fintype ι]
    {f : ι → E → F} {k : ℕ} {x : E} {C : ℝ}
    (hf : ∀ i, ContDiffAt ℝ k (f i) x)
    (hC : ∀ i, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun y => ∑ i, f i y) x‖ ≤ (Fintype.card ι : ℝ) * C := by
  classical
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => hf i)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hC i)).trans_eq (by simp))

variable [Finite ι]

/-- One nonnegative constant bounds a finite family of actual jets on a
compact set, including the highest stated finite derivative. -/
theorem exists_common_jet_bound {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) (f : ι → E → F)
    (hf : ∀ i, ContDiffOn ℝ q (f i) U) :
    ∃ C ≥ 0, ∀ i : ι, ∀ k ≤ q, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hb (i : ι) (k : Fin (q + 1)) : ∃ C ≥ 0, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (k : ℕ) (f i) x‖ ≤ C := by
    have hc := ContinuousOn.continuousOn_iteratedFDeriv (hf i) hU
      (show (k : ℕ∞ω) ≤ q by exact_mod_cast (Nat.le_of_lt_succ k.isLt))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  choose C hC hb using hb
  refine ⟨∑ i, ∑ k, C i k, Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun k _ => hC i k)), ?_⟩
  intro i k hk x hx
  let j : Fin (q + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  apply (hb i j x hx).trans
  exact (Finset.single_le_sum (fun a _ => hC i a) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hC a b))
      (Finset.mem_univ i))

end FiniteJetBounds
