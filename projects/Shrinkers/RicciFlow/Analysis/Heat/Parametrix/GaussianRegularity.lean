/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianProduct

/-! # Joint smoothness of the normalized Gaussian phase at positive time gap -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped ContDiff
namespace HeatParametrix

/-- The normalized Gaussian phase is smooth jointly in its positive gap and
its real phase variable. No regular value at zero gap is asserted. -/
theorem contDiffAt_gaussianPhase (d : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => gaussianPhase d q.1 q.2) p := by
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 4 * Real.pi * q.1) p :=
    contDiffAt_const.mul contDiffAt_fst
  have hb0 : 4 * Real.pi * p.1 ≠ 0 := by positivity
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => -q.2 / (4 * q.1)) p :=
    contDiffAt_snd.neg.div (contDiffAt_const.mul contDiffAt_fst) (by positivity)
  exact (hb.rpow_const_of_ne hb0).mul he.exp

end HeatParametrix
