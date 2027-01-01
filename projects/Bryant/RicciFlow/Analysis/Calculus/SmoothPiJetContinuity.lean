/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Packing genuine finite-order jets into finite dependent products -/

noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {P E ι : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- Coordinatewise joint continuity of genuine jets through order `N` gives
joint continuity of those jets for the actual finite Pi-valued function.
No derivative of order `N + 1`, target completeness, or parameter derivatives
are required. Empty finite coordinate types and order zero are included. -/
theorem continuousOn_iteratedFDeriv_pi_of_le (N : ℕ∞) {U : Set E} (hU : IsOpen U)
    {f : P → E → ∀ i, V i}
    (hf : ∀ p i, ContDiffOn ℝ N (fun x => f p x i) U)
    (hfj : ∀ i (n : ℕ), (n : ℕ∞) ≤ N → ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ n (fun x => f z.1 x i) z.2) (univ ×ˢ U)) (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    ContinuousOn (fun z : P × E => iteratedFDeriv ℝ n (f z.1) z.2) (univ ×ˢ U) := by
  have hfs (p : P) : ContDiffOn ℝ N (f p) U := contDiffOn_pi.mpr (hf p)
  have hc := (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin n => E)).continuous
    |>.comp_continuousOn (continuousOn_pi.mpr fun i => hfj i n hn)
  apply hc.congr
  intro z hz
  ext v i
  let L : (∀ i, V i) →L[ℝ] V i := ContinuousLinearMap.proj i
  have he := L.iteratedFDeriv_comp_left
    ((hfs z.1).contDiffAt (hU.mem_nhds hz.2)) (i := n) (by exact_mod_cast hn)
  exact (congrArg (fun L => L v) he).symm
