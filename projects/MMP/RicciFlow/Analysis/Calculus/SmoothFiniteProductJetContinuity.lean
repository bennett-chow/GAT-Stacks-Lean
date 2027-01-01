/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothProductJetContinuity

/-!
# Joint continuity of the jets of finite scalar products

Every actual spatial derivative is retained, including the empty product.
-/

noncomputable section
open Set
open scoped ContDiff

variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P]

/-- Finite scalar products preserve all actual joint jets through the supplied order. -/
theorem continuous_iteratedFDerivWithin_finsetProd_of_le (N : ℕ∞) {s : Set E}
    (hs : IsOpen s) (u : Finset ι) {f : ι → P → E → ℝ}
    (hf : ∀ i ∈ u, ∀ p, ContDiffOn ℝ N (f i p) s)
    (hjet : ∀ i ∈ u, ∀ j : ℕ, (j : ℕ∞) ≤ N → Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f i q.1) s q.2)) (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (fun x => ∏ i ∈ u, f i q.1 x) s q.2) := by
  classical
  induction u using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty]
    have hc : ContDiffOn ℝ N (fun _ : E => (1 : ℝ)) s := contDiffOn_const
    exact (continuousOn_iff_continuous_domRestrict.mp
      (hc.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast hn) hs.uniqueDiffOn)).comp continuous_snd
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact continuous_iteratedFDerivWithin_mul_of_le N hs
      (hf i (Finset.mem_insert_self _ _))
      (fun p => contDiffOn_prod (fun k hk => hf k (Finset.mem_insert_of_mem hk) p))
      (hjet i (Finset.mem_insert_self _ _))
      (fun j hj => ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
        (fun k hk => hjet k (Finset.mem_insert_of_mem hk)) j hj) n hn

/-- Finite scalar products preserve joint continuity of every actual spatial derivative. -/
theorem continuous_iteratedFDerivWithin_finsetProd {s : Set E}
    (hs : IsOpen s) (u : Finset ι) {f : ι → P → E → ℝ}
    (hf : ∀ i ∈ u, ∀ p, ContDiffOn ℝ ∞ (f i p) s)
    (hjet : ∀ i ∈ u, ∀ j, Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f i q.1) s q.2)) (n : ℕ) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (fun x => ∏ i ∈ u, f i q.1 x) s q.2) := by
  exact continuous_iteratedFDerivWithin_finsetProd_of_le ⊤ hs u hf
    (fun i hi j _ => hjet i hi j) n le_top
