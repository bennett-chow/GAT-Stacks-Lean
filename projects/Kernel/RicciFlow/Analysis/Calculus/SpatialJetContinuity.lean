/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Families

/-!
# Actual spatial jets in a family with two other variables

Joint finite differentiability supplies the actual middle-variable derivatives
and their joint continuity. The parameter and integration variables retain their
original open domains. No independent derivative field is an input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
open scoped ContDiff
namespace DifferentialGeometry.Analysis
variable {P E V F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrict a genuine jointly Cm function to its spatial variable, leaving the
parameter and integration point fixed in their original domains. -/
theorem contDiffOn_middle_slice {A : Set P} {U : Set E} {W : Set V}
    {f : P × (E × V) → F} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m f (A ×ˢ (U ×ˢ W)))
    {p : P} (hp : p ∈ A) {v : V} (hv : v ∈ W) :
    ContDiffOn ℝ m (fun x => f (p, x, v)) U :=
  hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
    (fun _ hx => ⟨hp, hx, hv⟩)

/-- Actual spatial derivatives through the available finite order are jointly
continuous on the original open parameter, spatial and integration domains. -/
theorem continuousOn_iteratedFDeriv_middle {A : Set P} {U : Set E} {W : Set V}
    (hA : IsOpen A) (hU : IsOpen U) (hW : IsOpen W)
    {f : P × (E × V) → F} {m : ℕ}
    (hf : ContDiffOn ℝ m f (A ×ˢ (U ×ˢ W))) {q : ℕ} (hq : q ≤ m) :
    ContinuousOn
      (fun z : (P × V) × E => iteratedFDeriv ℝ q (fun x => f (z.1.1, x, z.1.2)) z.2)
      ((A ×ˢ W) ×ˢ U) := by
  have hswap : ContDiffOn ℝ m (fun z : (P × V) × E => f (z.1.1, z.2, z.1.2))
      ((A ×ˢ W) ×ˢ U) :=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
      (fun _ hz => ⟨hz.1.1, hz.2, hz.1.2⟩)
  have h := continuousOn_iteratedFDerivWithin_prod_slice (hA.prod hW) hU.uniqueDiffOn
    hswap q (by exact_mod_cast hq)
  apply h.congr
  intro z hz
  exact (iteratedFDerivWithin_of_isOpen q hU hz.2).symm

end DifferentialGeometry.Analysis
