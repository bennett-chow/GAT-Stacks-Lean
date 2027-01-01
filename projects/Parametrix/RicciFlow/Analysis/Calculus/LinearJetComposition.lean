/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Exact tensor jets under a linear change of coordinates on an open domain -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An invertible linear change of coordinates transports every actual tensor
jet, with no regularity assumption or loss at zero jets. -/
theorem iteratedFDeriv_comp_equiv (T : F ≃L[ℝ] E) (f : E → G) (x : F) (n : ℕ) :
    iteratedFDeriv ℝ n (f ∘ T) x =
      (iteratedFDeriv ℝ n f (T x)).compContinuousLinearMap (fun _ => T) := by
  have hh := T.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (T x)) n
  simpa only [preimage_univ, iteratedFDerivWithin_univ] using hh

/-- Linear pullback gives the exact tensor composition on every open smooth domain. -/
theorem iteratedFDeriv_comp_clm_on (T : F →L[ℝ] E) {U : Set E} (hU : IsOpen U)
    {f : E → G} {q n : ℕ} (hf : ContDiffOn ℝ q f U) {x : F} (hx : T x ∈ U)
    (hn : n ≤ q) :
    iteratedFDeriv ℝ n (f ∘ T) x =
      (iteratedFDeriv ℝ n f (T x)).compContinuousLinearMap (fun _ => T) := by
  have hV : IsOpen (T ⁻¹' U) := hU.preimage T.continuous
  have hh := T.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hV.uniqueDiffOn hx
    (i := n) (by exact_mod_cast hn)
  simpa only [iteratedFDerivWithin_of_isOpen n hV hx,
    iteratedFDerivWithin_of_isOpen n hU hx] using hh

/-- A linear pullback costs its operator norm once for every tensor slot. -/
theorem norm_iteratedFDeriv_comp_clm_on (T : F →L[ℝ] E) {U : Set E} (hU : IsOpen U)
    {f : E → G} {q n : ℕ} (hf : ContDiffOn ℝ q f U) {x : F} (hx : T x ∈ U)
    (hn : n ≤ q) :
    ‖iteratedFDeriv ℝ n (f ∘ T) x‖ ≤ ‖iteratedFDeriv ℝ n f (T x)‖ * ‖T‖ ^ n := by
  rw [iteratedFDeriv_comp_clm_on T hU hf hx hn]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n f (T x)) (fun _ : Fin n => T)

end RicciFlow.Analysis.Calculus
