/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothCompositionContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parameter-continuous jets under smooth postcomposition and multiplication

Parameters are arbitrary topological spaces. All jets are the actual iterated
Fréchet derivatives on their displayed open domains.
-/

open Set
open scoped ContDiff

variable {E F G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P]

/-- Postcomposition preserves joint jets through the supplied order, including order zero. -/
theorem continuous_iteratedFDerivWithin_comp_left_of_le (N : ℕ∞) {s : Set E} {t : Set F}
    (hs : IsOpen s) (ht : IsOpen t) {φ : F → G}
    (hφ : ContDiffOn ℝ N φ t) {f : P → E → F}
    (hf : ∀ p, ContDiffOn ℝ N (f p) s) (hft : ∀ p, MapsTo (f p) s t)
    (hjet : ∀ j : ℕ, (j : ℕ∞) ≤ N → Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f q.1) s q.2)) (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (φ ∘ f q.1) s q.2) := by
  have hvalue : Continuous (fun q : P × s => f q.1 q.2) := by
    simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hjet 0 (by simp))
  let f' : P × s → t := fun q => ⟨f q.1 q.2, hft q.1 q.2.property⟩
  have hf' : Continuous f' := hvalue.subtype_mk _
  have hout (j : ℕ) (hj : (j : ℕ∞) ≤ N) : Continuous (fun q : P × s =>
      ftaylorSeriesWithin ℝ φ t (f q.1 q.2) j) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (hφ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) ht.uniqueDiffOn)).comp hf'
  refine (FormalMultilinearSeries.continuous_taylorComp_of_le
    (fun q : P × s => ftaylorSeriesWithin ℝ (f q.1) s q.2)
    (fun q : P × s => ftaylorSeriesWithin ℝ φ t (f q.1 q.2)) n
    (fun j hj => hjet j (le_trans (by exact_mod_cast hj) hn))
    (fun j hj => hout j (le_trans (by exact_mod_cast hj) hn))).congr ?_
  intro q
  exact (iteratedFDerivWithin_comp (hφ _ (hft q.1 q.2.property))
    (hf q.1 _ q.2.property) ht.uniqueDiffOn hs.uniqueDiffOn q.2.property
    (hft q.1) (by exact_mod_cast hn)).symm

/-- Joint continuity of every spatial jet survives fixed smooth postcomposition. -/
theorem continuous_iteratedFDerivWithin_comp_left {s : Set E} {t : Set F}
    (hs : IsOpen s) (ht : IsOpen t) {φ : F → G}
    (hφ : ContDiffOn ℝ ∞ φ t) {f : P → E → F}
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) s) (hft : ∀ p, MapsTo (f p) s t)
    (hjet : ∀ j, Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f q.1) s q.2)) (n : ℕ) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (φ ∘ f q.1) s q.2) := by
  exact continuous_iteratedFDerivWithin_comp_left_of_le ⊤ hs ht hφ hf hft
    (fun j _ => hjet j) n le_top

/-- Scalar products preserve the actual joint jets through the supplied finite order. -/
theorem continuous_iteratedFDerivWithin_mul_of_le (N : ℕ∞) {s : Set E} (hs : IsOpen s)
    {f g : P → E → ℝ} (hf : ∀ p, ContDiffOn ℝ N (f p) s)
    (hg : ∀ p, ContDiffOn ℝ N (g p) s)
    (hfj : ∀ j : ℕ, (j : ℕ∞) ≤ N → Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f q.1) s q.2))
    (hgj : ∀ j : ℕ, (j : ℕ∞) ≤ N → Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (g q.1) s q.2)) (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (fun x => f q.1 x * g q.1 x) s q.2) := by
  have hpair (j : ℕ) (hj : (j : ℕ∞) ≤ N) : Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (fun x => (f q.1 x, g q.1 x)) s q.2) := by
    have hc := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) ℝ ℝ).continuous.comp
      ((hfj j hj).prodMk (hgj j hj))
    refine hc.congr ?_
    intro q
    exact (iteratedFDerivWithin_prodMk (hf q.1 _ q.2.property)
      (hg q.1 _ q.2.property) hs.uniqueDiffOn q.2.property (by exact_mod_cast hj)).symm
  exact continuous_iteratedFDerivWithin_comp_left_of_le N hs isOpen_univ
    (contDiff_fst.mul contDiff_snd).contDiffOn
    (fun p => (hf p).prodMk (hg p)) (fun _ _ _ => mem_univ _) hpair n hn

/-- Products of scalar families retain joint continuity of every spatial derivative. -/
theorem continuous_iteratedFDerivWithin_mul {s : Set E} (hs : IsOpen s)
    {f g : P → E → ℝ} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) s)
    (hg : ∀ p, ContDiffOn ℝ ∞ (g p) s)
    (hfj : ∀ j, Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f q.1) s q.2))
    (hgj : ∀ j, Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (g q.1) s q.2)) (n : ℕ) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (fun x => f q.1 x * g q.1 x) s q.2) := by
  exact continuous_iteratedFDerivWithin_mul_of_le ⊤ hs hf hg
    (fun j _ => hfj j) (fun j _ => hgj j) n le_top

/-- Finite sums preserve the actual joint jets through the supplied finite order. -/
theorem continuous_iteratedFDerivWithin_finsetSum_of_le (N : ℕ∞) {ι : Type*} {s : Set E}
    (hs : IsOpen s) (u : Finset ι) {f : ι → P → E → F}
    (hf : ∀ i ∈ u, ∀ p, ContDiffOn ℝ N (f i p) s)
    (hjet : ∀ i ∈ u, ∀ j : ℕ, (j : ℕ∞) ≤ N → Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f i q.1) s q.2)) (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (fun x => ∑ i ∈ u, f i q.1 x) s q.2) := by
  refine (continuous_finsetSum u (fun i hi => hjet i hi n hn)).congr ?_
  intro q
  exact (iteratedFDerivWithin_fun_sum_apply hs.uniqueDiffOn q.2.property
    (fun i hi => ((hf i hi q.1).of_le (by exact_mod_cast hn)) _ q.2.property)).symm

/-- Finite sums of smooth families retain joint continuity of every spatial derivative. -/
theorem continuous_iteratedFDerivWithin_finsetSum {ι : Type*} {s : Set E}
    (hs : IsOpen s) (u : Finset ι) {f : ι → P → E → F}
    (hf : ∀ i ∈ u, ∀ p, ContDiffOn ℝ ∞ (f i p) s)
    (hjet : ∀ i ∈ u, ∀ j, Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ j (f i q.1) s q.2)) (n : ℕ) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (fun x => ∑ i ∈ u, f i q.1 x) s q.2) := by
  exact continuous_iteratedFDerivWithin_finsetSum_of_le ⊤ hs u hf
    (fun i hi j _ => hjet i hi j) n le_top
