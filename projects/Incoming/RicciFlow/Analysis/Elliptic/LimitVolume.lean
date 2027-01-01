/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChartDensityMix
import Mathlib.Topology.Instances.Matrix

/-! # Pointwise limits of normalized volume equations

On the regular locus all defining sections are nonzero. There the
adapted log density has a finite limit. This gives a strictly positive
limit determinant, while closedness of the positive cone controls the
sign of every eigenvalue.
-/

open Filter
open scoped Topology ComplexOrder

namespace Real

/-- The log density in a fixed chart converges away from the
divisors, even with discrepancies of either sign. -/
theorem log_density_tendsto {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (pos : ∀ i, 0 < s i) (a : ι → ℝ) {δ b : ℕ → ℝ} {B : ℝ}
    (smooth : Tendsto b atTop (𝓝 B)) (small : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => b j + ∑ i, a i * log (s i + δ j))
      atTop (𝓝 (B + ∑ i, a i * log (s i))) := by
  refine smooth.add (tendsto_finsetSum _ fun i _ => ?_)
  have h : Tendsto (fun j => s i + δ j) atTop (𝓝 (s i)) := by
    simpa using (tendsto_const_nhds (x := s i)).add small
  exact tendsto_const_nhds.mul (h.log (pos i).ne')

end Real

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}

/-- Full continuity includes the coefficient arising from the
top exterior power. -/
theorem continuous_topCoefficient :
    Continuous (topCoefficient (ι := ι)) := by
  unfold topCoefficient
  exact continuous_const.mul (Complex.continuous_re.comp continuous_id.matrix_det)

/-- Both signs and volume are needed. A positive determinant
alone would allow a pair of negative eigenvalues. -/
theorem posDef_of_volume_limit (metric : Tendsto G atTop (𝓝 A))
    (pos : ∀ᶠ j in atTop, (G j).PosSemidef)
    {e : ℕ → ℝ} {r : ℝ} (lim : Tendsto e atTop (𝓝 r))
    (eq : ∀ᶠ j in atTop, (G j).topCoefficient = Real.exp (e j)) :
    A.PosDef ∧ A.topCoefficient = Real.exp r := by
  have nonneg : A.PosSemidef := posSemidef_is_closed.mem_of_tendsto metric pos
  have vol : A.topCoefficient = Real.exp r :=
    tendsto_nhds_unique ((continuous_topCoefficient.tendsto A).comp metric)
      (((Real.continuous_exp.tendsto r).comp lim).congr' (Filter.EventuallyEq.symm eq))
  refine ⟨nonneg.posDef_iff_det_ne_zero.mpr ?_, vol⟩
  intro zero
  have strict := Real.exp_pos r
  rw [← vol, topCoefficient, zero, Complex.zero_re, mul_zero] at strict
  exact lt_irrefl _ strict

end Matrix
